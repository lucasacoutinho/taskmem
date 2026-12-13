#![forbid(unsafe_code)]
// Verus specs reason directly over integer division rather than `u32::div_ceil`.
#![allow(clippy::manual_div_ceil)]

pub mod arena;
pub mod coordination;
pub mod demand;
pub mod dyadic;
pub mod evidence;
pub mod folded;
pub mod pair_codec;
pub mod profile;
pub mod shift;

mod indexed;
