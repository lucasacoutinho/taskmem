use vstd::prelude::*;

verus! {

pub(crate) fn contains(values: &[usize], value: usize) -> (found: bool)
    ensures found == values@.contains(value)
{
    let mut i = 0;
    while i < values.len()
        invariant
            i <= values@.len(),
            !values@.take(i as int).contains(value),
        decreases values.len() - i,
    {
        if values[i] == value {
            assert(values@[i as int] == value);
            return true;
        }
        i += 1;
    }
    assert(values@.take(i as int) =~= values@);
    false
}

pub(crate) proof fn push_unique<T>(before: Seq<T>, value: T)
    requires before.no_duplicates(), !before.contains(value)
    ensures before.push(value).no_duplicates()
{
    assert forall |i: int, j: int| 0 <= i < j < before.push(value).len()
        implies before.push(value)[i] != before.push(value)[j] by {
        if j == before.len() {
            assert(before[i] != value);
        } else {
            assert(before[i] != before[j]);
        }
    }
}

} // verus!

/// Assigns dense IDs in first-seen order.
#[derive(Default)]
pub(crate) struct Interner<'a> {
    indices: std::collections::HashMap<&'a str, usize>,
    pub(crate) names: Vec<&'a str>,
}

impl<'a> Interner<'a> {
    pub(crate) fn id(&mut self, name: &'a str) -> usize {
        *self.indices.entry(name).or_insert_with(|| {
            let id = self.names.len();
            self.names.push(name);
            id
        })
    }
}
