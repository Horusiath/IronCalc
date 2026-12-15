use std::io::{Read, Write};

use flate2::bufread::DeflateDecoder;
use flate2::write::DeflateEncoder;
use flate2::Compression;

use crate::collab::log::Commit;
use crate::collab::DynError;

/// Header: the bitcode follows as is.
pub const RAW: u8 = 0;
/// Header: the bitcode follows as a raw deflate stream.
pub const DEFLATE: u8 = 1;
/// Bitcode shorter than this is sent raw.
pub const COMPRESS_THRESHOLD: usize = 1024;
/// Largest decompressed batch accepted, against decompression bombs.
pub const MAX_BATCH: u64 = 512 << 20;
const LEVEL: u32 = 1;

/// Encodes a batch for transport, deflated if it is at least [`COMPRESS_THRESHOLD`] bytes and shrinks.
pub fn encode_batch(commits: &[Commit]) -> Vec<u8> {
    if commits.is_empty() {
        return Vec::new();
    }
    frame(bitcode::encode(commits))
}

/// Prefixes `raw` with its header byte, deflating it if that pays off.
fn frame(mut raw: Vec<u8>) -> Vec<u8> {
    if raw.len() >= COMPRESS_THRESHOLD {
        if let Some(packed) = deflate(&raw) {
            return packed;
        }
    }
    raw.insert(0, RAW);
    raw
}

/// Reads back what [`encode_batch`] wrote; 0 bytes are an empty batch.
pub fn decode_batch(bytes: &[u8]) -> Result<Vec<Commit>, DynError> {
    if bytes.is_empty() {
        return Ok(Vec::new());
    }
    decode_capped(bytes, MAX_BATCH)
}

/// The header byte and the deflate stream, if smaller than the raw form.
fn deflate(raw: &[u8]) -> Option<Vec<u8>> {
    let mut encoder = DeflateEncoder::new(vec![DEFLATE], Compression::new(LEVEL));
    encoder.write_all(raw).ok()?;
    let packed = encoder.finish().ok()?;
    (packed.len() <= raw.len()).then_some(packed)
}

fn decode_capped(bytes: &[u8], limit: u64) -> Result<Vec<Commit>, DynError> {
    let (&header, payload) = bytes.split_first().ok_or("empty batch")?;
    match header {
        RAW => Ok(bitcode::decode(payload)?),
        DEFLATE => {
            let mut raw = Vec::new();
            DeflateDecoder::new(payload)
                .take(limit + 1)
                .read_to_end(&mut raw)?;
            if raw.len() as u64 > limit {
                return Err(format!("batch inflates past {limit} bytes").into());
            }
            Ok(bitcode::decode(&raw)?)
        }
        _ => Err(format!("unknown batch encoding: {header}").into()),
    }
}
