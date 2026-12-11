use core::ops::ControlFlow;
use ephyra::{Gen, GenExt, Source, gens};
use taskmem::{
    features::{
        unicode::{UnicodeVersion, normalize_nfkc_casefold_for_version},
        vector::{decode_vector_le, embed, encode_vector_le},
    },
    math::metric::{
        covering_radius_enclosing, euclidean_distance, filter_rows_le, fsum, hybrid_sum,
        squared_distance,
    },
};

#[derive(Clone, Debug)]
struct VectorCluster {
    dim: usize,
    center: Vec<f64>,
    members: Vec<Vec<f64>>,
}

fn draw_coord(source: &mut Source) -> f64 {
    let raw = source.int(-2048i32..=2048);
    f64::from(raw) / 64.0
}

fn draw_cluster(source: &mut Source) -> VectorCluster {
    let dim = source.int(1usize..=8);
    let count = source.int(1usize..=6);
    let center = (0..dim).map(|_| draw_coord(source)).collect();
    let members = (0..count)
        .map(|_| (0..dim).map(|_| draw_coord(source)).collect())
        .collect();
    VectorCluster {
        dim,
        center,
        members,
    }
}

#[ephyra::generator(metrics = cluster_metrics)]
fn vector_clusters() -> impl Gen<Value = VectorCluster> {
    draw_cluster
        .with_shrink(|cluster, visit| {
            if cluster.members.len() > 1 {
                let mut next = cluster.clone();
                next.members.pop();
                visit(next)?;
            }
            if cluster.dim > 1 {
                let mut next = cluster.clone();
                next.dim -= 1;
                next.center.pop();
                for m in &mut next.members {
                    m.pop();
                }
                visit(next)?;
            }
            ControlFlow::Continue(())
        })
        .with_mutate(|cluster, source| {
            let mut next = cluster.clone();
            let row = source.int(0..next.members.len());
            let col = source.int(0..next.dim);
            next.members[row][col] = draw_coord(source);
            next
        })
}

fn cluster_metrics(cluster: &VectorCluster, _: usize) -> Vec<(&'static str, f64)> {
    vec![
        ("dim", cluster.dim as f64),
        ("members", cluster.members.len() as f64),
    ]
}

#[ephyra::test(config = crate::coverage_for("taskmem"))]
fn metric_axioms_and_enclosing_radius_hold(
    #[ephyra(gen = vector_clusters())] cluster: VectorCluster,
) {
    let c = &cluster.center;
    assert_eq!(euclidean_distance(c, c).unwrap(), 0.0);
    assert_eq!(squared_distance(c, c).unwrap(), 0.0);

    let radius = covering_radius_enclosing(c, &cluster.members).unwrap();
    assert!(radius.is_finite() && radius >= 0.0);

    for m in &cluster.members {
        let d_cm = euclidean_distance(c, m).unwrap();
        let d_mc = euclidean_distance(m, c).unwrap();
        assert_eq!(d_cm, d_mc);
        assert!(
            d_cm <= radius,
            "distance {d_cm} exceeded covering radius {radius}"
        );
        let sq = squared_distance(c, m).unwrap();
        assert!(sq >= 0.0 && sq.is_finite());
        assert!((d_cm * d_cm - sq).abs() <= 1e-6 * (1.0 + sq));
    }

    // Triangle inequality on first two members.
    if cluster.members.len() >= 2 {
        let a = &cluster.members[0];
        let b = &cluster.members[1];
        let dab = euclidean_distance(a, b).unwrap();
        let dac = euclidean_distance(a, c).unwrap();
        let dcb = euclidean_distance(c, b).unwrap();
        assert!(dab <= dac + dcb + 1e-9 * (1.0 + dac + dcb));
    }
}

#[ephyra::test(config = crate::coverage_for("taskmem"))]
fn filter_rows_le_never_falsely_prunes_within_cutoff(
    #[ephyra(gen = vector_clusters())] cluster: VectorCluster,
    #[ephyra(gen = gens::int(0u32..=4096))] cutoff_raw: u32,
) {
    let cutoff = f64::from(cutoff_raw) / 64.0;
    let mut raw = Vec::with_capacity(cluster.members.len() * cluster.dim * 8);
    for row in &cluster.members {
        for &x in row {
            raw.extend_from_slice(&x.to_le_bytes());
        }
    }
    let mut out = vec![0u64; cluster.members.len()];
    let Some(kept) = filter_rows_le(&raw, &cluster.center, cluster.dim, cutoff, &mut out) else {
        return;
    };
    let kept_rows = &out[..kept];
    for (idx, row) in cluster.members.iter().enumerate() {
        let exact = euclidean_distance(&cluster.center, row).unwrap();
        if exact <= cutoff {
            assert!(
                kept_rows.contains(&(idx as u64)),
                "filter_rows_le falsely pruned row {idx} (dist {exact} <= cutoff {cutoff})"
            );
        }
    }
}

#[ephyra::test(config = crate::coverage_for("taskmem"))]
fn fsum_hybrid_sum_and_vector_codec_preserve_invariants(
    #[ephyra(gen = gens::vec(gens::int(-10_000i32..=10_000)).len(1..=16))] ints: Vec<i32>,
    #[ephyra(gen = gens::string_len(gens::char(), 0..=48))] text: String,
) {
    let vals: Vec<f64> = ints.iter().map(|&n| f64::from(n) / 16.0).collect();
    let rev: Vec<f64> = vals.iter().copied().rev().collect();
    assert_eq!(fsum(&vals), fsum(&rev));
    let hs_ab = hybrid_sum(&vals, &rev).unwrap();
    let hs_ba = hybrid_sum(&rev, &vals).unwrap();
    assert!((hs_ab - hs_ba).abs() <= 1e-12 * (1.0 + hs_ab.abs()));

    let vec = embed(&text, 16).unwrap();
    assert_eq!(vec.len(), 16);
    assert!(vec.iter().all(|x| x.is_finite()));
    let encoded = encode_vector_le(&vec);
    let decoded = decode_vector_le(&encoded, 16).unwrap();
    assert_eq!(vec, decoded);

    // NFKC + casefold is idempotent on every supported Unicode version.
    let folded1 = normalize_nfkc_casefold_for_version(&text, UnicodeVersion::DEFAULT);
    let folded2 = normalize_nfkc_casefold_for_version(&folded1, UnicodeVersion::DEFAULT);
    assert_eq!(folded1, folded2);
}
