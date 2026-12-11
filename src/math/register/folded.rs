//! Dense encoding of TaskMemManuscript.FoldedSampler. Payloads 0 and 1
//! represent constant words. Other words retain their countdown in the residue.
use super::*;

pub(super) struct Sampler {
    config: Config,
    horizon: u32,
    stride: u32,
    mask: BigUint,
    count: BigUint,
    width: u64,
}

impl Sampler {
    pub(super) fn parse(spec: &Value) -> StoreResult<Self> {
        // Share the phase sampler's bounds on width and rational exponentiation.
        let config = Config::parameters(spec, Family::Phase)?;
        let (horizon, plan) = config.plan()?;
        let stride = small(&config.stride);
        let Plan::Sampled {
            feasible: true,
            samples,
            ..
        } = plan
        else {
            return Err(invalid(
                "folded sampler requires 1-(1-rho)*rho^(stride-1) <= 2*epsilon < 1",
            ));
        };
        if horizon == 0 {
            return Err(invalid("folded sampler requires a positive horizon"));
        }
        let mask = (BigUint::one() << samples) - 1u32;
        let count = (&mask - 1u32) * stride + 2u32;
        let width = (&count - 1u32).bits();
        Ok(Self {
            config,
            horizon,
            stride,
            mask,
            count,
            width,
        })
    }

    fn plan(&self) -> StoreResult<Value> {
        // delay_lower applies below half error. In the separated band,
        // accurate_stride_lower requires two states beyond the sample words.
        let mut lower = BigUint::from(2 * (self.horizon + 1));
        if self.stride >= 2
            && q_int(2) * &self.config.epsilon
                < Q::one() - q_int(2) * power(&self.config.rho, self.stride)
        {
            // The integer cover search in manuscript/scripts/check_pair_covers.py
            // matches the folded construction at exactly these pair horizons.
            lower = if self.stride == 2 && matches!(self.horizon, 2 | 4 | 6 | 8) {
                self.count.clone()
            } else {
                lower.max(&self.mask + 3u32)
            };
        }
        let exact_bits = (&lower - 1u32).bits() == self.width;
        Ok(json!({
            "family": "folded", "constructible": true, "width_bits": self.width,
            "state_count": uj(self.count.clone()),
            "minimum_states": (lower == self.count).then(|| uj(self.count.clone())),
            "state_lower_bound": uj(lower),
            "minimum_bits": exact_bits.then_some(self.width),
            "capacity_basis": if exact_bits { "exact" } else { "upper_bound_only" },
            "error_bound": fraction(&self.config.epsilon)?,
            "resources": resources(self.width as u32, 0, false)
        }))
    }

    fn state(&self, payload: BigUint) -> Value {
        json!({"version":1, "family":"folded", "rho":frac_str(&self.config.rho),
            "epsilon":frac_str(&self.config.epsilon), "horizon":self.horizon,
            "stride":self.stride, "width":self.width, "payload":uj(payload)})
    }

    fn unpack(&self, payload: &BigUint) -> StoreResult<(BigUint, u32)> {
        if payload >= &self.count {
            return Err(invalid("payload outside folded state alphabet"));
        }
        if payload.is_zero() {
            return Ok((BigUint::zero(), 0));
        }
        if payload.is_one() {
            return Ok((self.mask.clone(), 0));
        }
        let offset = payload - 2u32;
        let wait = (&offset % self.stride)
            .to_u32()
            .expect("residue below stride");
        Ok((offset / self.stride + 1u32, wait))
    }

    pub(super) fn advance<'a>(
        &self,
        payload: &BigUint,
        events: impl Iterator<Item = Option<&'a Value>>,
    ) -> StoreResult<BigUint> {
        let (mut word, mut wait) = self.unpack(payload)?;
        for event in events {
            let bit = event_bit(event)?;
            if wait == 0 {
                word = ((word << 1u32) & &self.mask) + u32::from(bit);
                if !word.is_zero() && word != self.mask {
                    wait = self.stride - 1;
                }
            } else {
                wait -= 1;
            }
        }
        Ok(if word.is_zero() {
            BigUint::zero()
        } else if word == self.mask {
            BigUint::one()
        } else {
            (word - 1u32) * self.stride + wait + 2u32
        })
    }
}

pub(super) fn operate(operation: &str, args: &Value, spec: &Value) -> StoreResult<Value> {
    let m = Sampler::parse(spec)?;
    match operation {
        "plan" => return m.plan(),
        "start" => return Ok(json!({"plan":m.plan()?, "state":m.state(BigUint::zero())})),
        _ => {}
    }
    if spec["version"].as_u64() != Some(1) || spec["width"].as_u64() != Some(m.width) {
        return Err(invalid("invalid folded register state"));
    }
    let payload = int_at_least(get(spec, "payload"), "payload", 0)?
        .into_parts()
        .1;
    let time = get(args, "time")
        .map(|v| int_at_least(Some(v), "time", u32::from(operation == "step")))
        .transpose()?;
    if operation == "step" {
        let next = m.advance(&payload, std::iter::once(get(args, "event")))?;
        return Ok(json!({"state":m.state(next), "backend":BACKEND}));
    }
    let (word, wait) = m.unpack(&payload)?;
    let age = int_at_least(get(args, "age"), "age", 0)?;
    if age > BigInt::from(m.horizon) || time.is_some_and(|t| age > t) {
        return Err(invalid("age exceeds elapsed time or horizon"));
    }
    let index = (small(&age) + wait) / m.stride;
    let epsilon = &m.config.epsilon;
    let value = if word.bit(u64::from(index)) {
        Q::one() - epsilon
    } else {
        epsilon.clone()
    };
    Ok(
        json!({"value":fraction(&value)?, "error_bound":fraction(epsilon)?, "age":ij(&age), "backend":BACKEND}),
    )
}
