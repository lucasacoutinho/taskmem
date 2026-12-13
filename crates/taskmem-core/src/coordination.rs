//! Pure decisions for live coordination: keyed-fact preconditions and fenced leases.
//!
//! The storage layer reads the current row inside its single writer transaction, maps it to
//! these plain values, and applies whatever the decision function returns. Keeping the decisions
//! here lets Verus check the fencing-epoch and precondition contracts without SQLite.
use vstd::prelude::*;

verus! {

/// The version of the current keyed fact: its event sequence and value revision.
///
/// `revision` equals `seq` until an in-place revision changes the stored value; every revision
/// then raises it, so the pair identifies one stored value of the key.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct FactVersion {
    pub seq: u64,
    pub revision: u64,
}

/// A caller's condition on the current keyed fact.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum FactPrecondition {
    /// The key has no current fact.
    Absent,
    /// The current fact has this sequence and, when given, this value revision.
    Current { seq: u64, revision: Option<u64> },
}

impl FactPrecondition {
    pub open spec fn holds_spec(self, current: Option<FactVersion>) -> bool {
        match self {
            Self::Absent => current is None,
            Self::Current { seq, revision } => match current {
                Some(v) => v.seq == seq && match revision {
                    Some(r) => v.revision == r,
                    None => true,
                },
                None => false,
            },
        }
    }

    /// Decides whether a conditional write may be admitted over `current`.
    pub fn holds(self, current: Option<FactVersion>) -> (ok: bool)
        ensures ok == self.holds_spec(current)
    {
        match self {
            Self::Absent => current.is_none(),
            Self::Current { seq, revision } => match current {
                Some(v) => v.seq == seq && match revision {
                    Some(r) => v.revision == r,
                    None => true,
                },
                None => false,
            },
        }
    }
}

/// The stored state of one lease scope, relative to the caller and the current time.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum LeaseSlot {
    /// No lease was ever granted for the scope.
    Vacant,
    /// The scope was last granted at `epoch` and has been released.
    Released { epoch: u64 },
    /// The scope was granted at `epoch` to a holder until `expires_at_ms`.
    Held { epoch: u64, by_caller: bool, expires_at_ms: u64 },
}

impl LeaseSlot {
    /// The last fencing epoch granted for the scope, or zero when none was.
    pub open spec fn epoch_spec(self) -> u64 {
        match self {
            Self::Vacant => 0,
            Self::Released { epoch } => epoch,
            Self::Held { epoch, .. } => epoch,
        }
    }

    /// A holder owns the scope at `now_ms`.
    pub open spec fn active_spec(self, now_ms: u64) -> bool {
        match self {
            Self::Held { expires_at_ms, .. } => now_ms < expires_at_ms,
            _ => false,
        }
    }

    pub open spec fn by_caller_spec(self) -> bool {
        match self {
            Self::Held { by_caller, .. } => by_caller,
            _ => false,
        }
    }

    pub fn epoch(self) -> (e: u64)
        ensures e == self.epoch_spec()
    {
        match self {
            Self::Vacant => 0,
            Self::Released { epoch } => epoch,
            Self::Held { epoch, .. } => epoch,
        }
    }

    pub fn active(self, now_ms: u64) -> (a: bool)
        ensures a == self.active_spec(now_ms)
    {
        match self {
            Self::Held { expires_at_ms, .. } => now_ms < expires_at_ms,
            _ => false,
        }
    }
}

/// The outcome of an acquire request.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum AcquireDecision {
    /// A new grant with a fencing epoch above every earlier grant for the scope.
    Granted { epoch: u64 },
    /// The caller already holds the scope; the epoch stays and the expiry moves.
    Extended { epoch: u64 },
    /// Another holder owns the scope until its lease expires.
    Busy { epoch: u64 },
    /// The scope has used every fencing epoch.
    Exhausted,
}

/// Decides an acquire over `slot` at `now_ms`. An expired lease is reclaimed by the next grant.
pub fn decide_acquire(slot: LeaseSlot, now_ms: u64) -> (d: AcquireDecision)
    ensures
        match d {
            AcquireDecision::Granted { epoch } =>
                !slot.active_spec(now_ms) && epoch == slot.epoch_spec() + 1
                    && epoch > slot.epoch_spec(),
            AcquireDecision::Extended { epoch } =>
                slot.active_spec(now_ms) && slot.by_caller_spec() && epoch == slot.epoch_spec(),
            AcquireDecision::Busy { epoch } =>
                slot.active_spec(now_ms) && !slot.by_caller_spec() && epoch == slot.epoch_spec(),
            AcquireDecision::Exhausted =>
                !slot.active_spec(now_ms) && slot.epoch_spec() == u64::MAX,
        },
{
    let epoch = slot.epoch();
    if slot.active(now_ms) {
        let by_caller = match slot {
            LeaseSlot::Held { by_caller, .. } => by_caller,
            _ => false,
        };
        if by_caller {
            AcquireDecision::Extended { epoch }
        } else {
            AcquireDecision::Busy { epoch }
        }
    } else if epoch == u64::MAX {
        AcquireDecision::Exhausted
    } else {
        AcquireDecision::Granted { epoch: epoch + 1 }
    }
}

/// The outcome of a fenced renew or release.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum FenceDecision {
    /// The caller holds the scope at the presented epoch.
    Accepted,
    /// The scope is not held by the caller at the presented epoch.
    Fenced { epoch: u64 },
    /// The caller's lease at the presented epoch has expired.
    Expired { epoch: u64 },
}

pub open spec fn holds_epoch(slot: LeaseSlot, epoch: u64) -> bool {
    match slot {
        LeaseSlot::Held { epoch: e, by_caller, .. } => by_caller && e == epoch,
        _ => false,
    }
}

fn caller_epoch(slot: LeaseSlot, presented: u64) -> (held: bool)
    ensures held == holds_epoch(slot, presented)
{
    match slot {
        LeaseSlot::Held { epoch, by_caller, .. } => by_caller && epoch == presented,
        _ => false,
    }
}

/// Decides a renew: only the live holder at the presented epoch may extend its lease.
pub fn decide_renew(slot: LeaseSlot, presented: u64, now_ms: u64) -> (d: FenceDecision)
    ensures
        (d is Accepted) <==> (holds_epoch(slot, presented) && slot.active_spec(now_ms)),
        (d is Expired) <==> (holds_epoch(slot, presented) && !slot.active_spec(now_ms)),
        match d {
            FenceDecision::Fenced { epoch } => epoch == slot.epoch_spec(),
            FenceDecision::Expired { epoch } => epoch == presented,
            FenceDecision::Accepted => true,
        },
{
    if !caller_epoch(slot, presented) {
        FenceDecision::Fenced { epoch: slot.epoch() }
    } else if slot.active(now_ms) {
        FenceDecision::Accepted
    } else {
        FenceDecision::Expired { epoch: presented }
    }
}

/// Decides a release: the holder at the presented epoch may release even after expiry, because
/// no later grant can exist while the stored epoch still matches.
pub fn decide_release(slot: LeaseSlot, presented: u64) -> (d: FenceDecision)
    ensures
        (d is Accepted) <==> holds_epoch(slot, presented),
        !(d is Expired),
        match d {
            FenceDecision::Fenced { epoch } => epoch == slot.epoch_spec(),
            _ => true,
        },
{
    if caller_epoch(slot, presented) {
        FenceDecision::Accepted
    } else {
        FenceDecision::Fenced { epoch: slot.epoch() }
    }
}

/// The slot an accepted decision leaves behind. Releases keep the epoch so a later grant still
/// moves past it.
pub open spec fn released(slot: LeaseSlot) -> LeaseSlot {
    LeaseSlot::Released { epoch: slot.epoch_spec() }
}

/// Every grant over any reachable slot issues an epoch above all earlier grants for the scope:
/// releases and expiries never lower the stored epoch.
pub proof fn lemma_release_then_grant_moves_forward(slot: LeaseSlot, now_ms: u64)
    requires slot.epoch_spec() < u64::MAX
    ensures
        released(slot).epoch_spec() == slot.epoch_spec(),
        !released(slot).active_spec(now_ms),
{
}

/// The lease deadline `now_ms + ttl_ms`, or `None` on overflow.
pub fn deadline(now_ms: u64, ttl_ms: u64) -> (d: Option<u64>)
    ensures
        match d {
            Some(t) => t == now_ms + ttl_ms,
            None => now_ms + ttl_ms > u64::MAX,
        },
{
    now_ms.checked_add(ttl_ms)
}

} // verus!

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn grants_move_past_released_and_expired_epochs() {
        assert_eq!(
            decide_acquire(LeaseSlot::Vacant, 5),
            AcquireDecision::Granted { epoch: 1 }
        );
        assert_eq!(
            decide_acquire(LeaseSlot::Released { epoch: 7 }, 5),
            AcquireDecision::Granted { epoch: 8 }
        );
        let expired = LeaseSlot::Held {
            epoch: 3,
            by_caller: false,
            expires_at_ms: 5,
        };
        assert_eq!(
            decide_acquire(expired, 5),
            AcquireDecision::Granted { epoch: 4 }
        );
        assert_eq!(
            decide_acquire(LeaseSlot::Released { epoch: u64::MAX }, 0),
            AcquireDecision::Exhausted
        );
    }

    #[test]
    fn live_leases_are_busy_or_extended() {
        let held = |by_caller| LeaseSlot::Held {
            epoch: 2,
            by_caller,
            expires_at_ms: 10,
        };
        assert_eq!(
            decide_acquire(held(false), 9),
            AcquireDecision::Busy { epoch: 2 }
        );
        assert_eq!(
            decide_acquire(held(true), 9),
            AcquireDecision::Extended { epoch: 2 }
        );
    }

    #[test]
    fn fenced_operations_require_the_presented_epoch() {
        let held = LeaseSlot::Held {
            epoch: 4,
            by_caller: true,
            expires_at_ms: 10,
        };
        assert_eq!(decide_renew(held, 4, 9), FenceDecision::Accepted);
        assert_eq!(
            decide_renew(held, 4, 10),
            FenceDecision::Expired { epoch: 4 }
        );
        assert_eq!(decide_renew(held, 3, 9), FenceDecision::Fenced { epoch: 4 });
        assert_eq!(decide_release(held, 4), FenceDecision::Accepted);
        assert_eq!(
            decide_release(LeaseSlot::Released { epoch: 4 }, 4),
            FenceDecision::Fenced { epoch: 4 }
        );
        let other = LeaseSlot::Held {
            epoch: 4,
            by_caller: false,
            expires_at_ms: 10,
        };
        assert_eq!(decide_release(other, 4), FenceDecision::Fenced { epoch: 4 });
    }

    #[test]
    fn preconditions_compare_sequence_and_revision() {
        let v = FactVersion {
            seq: 3,
            revision: 5,
        };
        assert!(FactPrecondition::Absent.holds(None));
        assert!(!FactPrecondition::Absent.holds(Some(v)));
        assert!(FactPrecondition::Current {
            seq: 3,
            revision: None
        }
        .holds(Some(v)));
        assert!(FactPrecondition::Current {
            seq: 3,
            revision: Some(5)
        }
        .holds(Some(v)));
        assert!(!FactPrecondition::Current {
            seq: 3,
            revision: Some(3)
        }
        .holds(Some(v)));
        assert!(!FactPrecondition::Current {
            seq: 3,
            revision: None
        }
        .holds(None));
    }
}
