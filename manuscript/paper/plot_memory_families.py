"""Analytical kernel illustration, not an agent-memory experiment."""
from pathlib import Path
import json
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

ROOT = Path(__file__).resolve().parent
OUT = ROOT / "figures"
OUT.mkdir(exist_ok=True)

mode_count = 16
raw_nodes, raw_weights = np.polynomial.legendre.leggauss(mode_count)
rho = (raw_nodes + 1.0) / 2.0
weights = raw_weights / 2.0
age = np.arange(0, 2049)
target = 1.0 / (age + 1.0)
approximation = np.sum(weights[:, None] * rho[:, None] ** age[None, :], axis=0)
relative_error = np.abs(approximation - target) / target

plt.rcParams.update({"font.size": 10, "axes.spines.top": False,
                     "axes.spines.right": False, "pdf.fonttype": 42,
                     "savefig.facecolor": "white"})
fig, axes = plt.subplots(1, 2, figsize=(10.1, 3.6), layout="constrained")
left, right = axes
left.plot(age[:129], np.ones(129), color="#777777", label="Cumulative: 1")
left.step(age[:129], (age[:129] < 16).astype(float), where="post",
          color="#ba5a32", label="Window: 16 steps")
left.plot(age[:129], .85 ** age[:129], color="#32966d", label="Exponential: 0.85^age")
left.plot(age[:129], target[:129], color="#274d90", linewidth=2,
          label="Inverse age: 1 / (age + 1)")
left.plot(age[:129], approximation[:129], color="#b47eb5", linestyle="--",
          linewidth=1.5, label="16 exponential modes")
left.set(xlabel="Event age (steps)", ylabel="Unnormalized retention weight",
         title="Different temporal memory families", xlim=(0, 128), ylim=(.001, 1.2))
left.set_yscale("log")
left.legend(fontsize=8, loc="upper right")
left.grid(alpha=.18, which="major")

right.loglog(age[1:], np.maximum(relative_error[1:], 1e-16), color="#274d90")
right.set(xlabel="Event age (steps)", ylabel="Relative kernel error",
          title="A finite bank approximates a finite range", xlim=(1, 2048),
          ylim=(1e-16, 1.1))
right.grid(alpha=.18, which="major")
right.annotate("Numerical precision floor", xy=(5, 2e-16), xytext=(3, 2e-12),
               arrowprops={"arrowstyle": "->", "color": "#777777"}, fontsize=8)

fig.savefig(OUT / "memory_families.pdf", bbox_inches="tight")
fig.savefig(OUT / "memory_families.png", dpi=190, bbox_inches="tight")
manifest = {
    "kind": "analytical illustration, no empirical agent benchmark",
    "target_kernel": "k(age) = 1/(age+1) = integral_0^1 rho^age d_rho",
    "approximation": "16-node Gauss-Legendre quadrature on [0,1]",
    "modes": mode_count,
    "rho": rho.tolist(), "weights": weights.tolist(),
    "relative_error_at_selected_ages": {str(a): float(relative_error[a])
                                        for a in [16, 32, 64, 128, 256, 512, 1024, 2048]},
    "scope": "Exact arithmetic quadrature integrates degree <=31. Floating-point discrepancies remain. No universal finite-horizon optimality is claimed."
}
(OUT / "memory_families.json").write_text(json.dumps(manifest, indent=2) + "\n")
print(json.dumps({"modes": mode_count, "relative_error_at_selected_ages":
                  manifest["relative_error_at_selected_ages"]}))
