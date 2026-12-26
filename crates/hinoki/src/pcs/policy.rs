//! Select an opening from the compiled key, never from a proof.
use super::{
    beep::{self, polynomial::PolynomialPolicy},
    commitment::Code,
};
use alloc::vec::Vec;

#[derive(Clone, Copy, Debug)]
pub(crate) enum Policy {
    Scalar(beep::Policy),
    Polynomial(PolynomialPolicy),
}

// Preserve the existing device key encoding. Only the host can opt in
// to the experimental profiles.
#[cfg(any(feature = "device-key", feature = "device-prover"))]
impl serde::Serialize for Policy {
    fn serialize<S: serde::Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        match self {
            Self::Scalar(p) => p.serialize(serializer),
            Self::Polynomial(_) => Err(serde::ser::Error::custom(
                "polynomial device key unsupported",
            )),
        }
    }
}

#[cfg(any(feature = "device-key", feature = "device-prover"))]
impl<'de> serde::Deserialize<'de> for Policy {
    fn deserialize<D: serde::Deserializer<'de>>(d: D) -> Result<Self, D::Error> {
        beep::Policy::deserialize(d).map(Self::Scalar)
    }
}

impl Policy {
    pub(crate) fn packed_words(&self) -> usize {
        match self {
            Self::Scalar(p) => p.packed_words(),
            Self::Polynomial(p) => p.packed_words(),
        }
    }

    pub(crate) fn final_log(&self) -> usize {
        match self {
            Self::Scalar(p) => p.final_log(),
            Self::Polynomial(p) => p.final_log(),
        }
    }

    pub(crate) fn binding_bytes(&self) -> usize {
        match self {
            Self::Scalar(_) => beep::BINDING_BYTES,
            Self::Polynomial(p) => p.binding_bytes(),
        }
    }

    pub(crate) fn accepts_proof_len(&self, len: usize) -> bool {
        match self {
            Self::Scalar(p) => p.accepts_proof_len(len),
            Self::Polynomial(p) => p.accepts_proof_len(len),
        }
    }

    pub(super) fn initial_params(&self) -> Code {
        match self {
            Self::Scalar(p) => p.initial_params(),
            Self::Polynomial(p) => p.initial_params(),
        }
    }

    pub(crate) fn frame(&self) -> Vec<u8> {
        match self {
            Self::Scalar(p) => p.frame().to_vec(),
            Self::Polynomial(p) => p.frame(),
        }
    }

    pub(crate) fn update_key_digest(&self, h: &mut blake2s_simd::State) {
        match self {
            Self::Scalar(p) => p.update_key_digest(h),
            Self::Polynomial(p) => {
                h.update(&p.frame());
            }
        }
    }
}
