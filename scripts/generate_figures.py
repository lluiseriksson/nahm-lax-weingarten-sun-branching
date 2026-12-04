#!/usr/bin/env python3
"""
Generate 3 publication-quality 300-DPI figures for nahm-lax-weingarten-sun-branching.
"""

from __future__ import annotations

from fractions import Fraction
import json
from pathlib import Path

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np

ROOT = Path(__file__).resolve().parent.parent
CERT_DIR = ROOT / "certificates"
FIG_DIR = ROOT / "figures"
FIG_DIR.mkdir(parents=True, exist_ok=True)

plt.rcParams.update({
    "font.family": "DejaVu Sans",
    "font.size": 9.5,
    "axes.titlesize": 11,
    "axes.titleweight": "bold",
    "axes.labelsize": 10,
    "xtick.labelsize": 9,
    "ytick.labelsize": 9,
    "legend.fontsize": 8.5,
    "figure.dpi": 300,
})


def make_fig1() -> None:
    """Figure 1: Nahm Pole Casimir Quantization & Exact Toda/Lax Isospectral Trajectory."""
    c03 = json.loads((CERT_DIR / "C03_chevalley_casimir_quantization.json").read_text(encoding="utf-8"))
    ns = np.array([r["dim_n"] for r in c03["dimensions"]])
    cas4 = np.array([int(r["casimir_integer_4C2"]) for r in c03["dimensions"]])
    c2_mag = cas4 / 4.0

    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11.2, 4.35), gridspec_kw={"width_ratios": [1.05, 1.05]})
    fig.subplots_adjust(wspace=0.28, left=0.075, right=0.97, top=0.85, bottom=0.15)

    # Panel A: Nahm pole Casimir -C_2 = (n^2 - 1)/4 vs spin j = (n-1)/2
    ax1.bar(ns, c2_mag, width=0.55, color="#4575b4", edgecolor="#222", lw=0.8, zorder=3, label="Exact Casimir $|C_2| = (n^2-1)/4$")
    for n_v, val in zip(ns, c2_mag):
        ax1.text(n_v, val + 0.35, f"{int(n_v*n_v-1)}/4\n($j={Fraction(int(n_v)-1,2)}$)",
                 ha="center", va="bottom", fontsize=7.6, fontweight="bold", color="#1a365d")
    ax1.set_xticks(ns)
    ax1.set_ylim(0, 14.5)
    ax1.set_xlabel("Nahm Irrep Dimension $n = 2j + 1$")
    ax1.set_ylabel("Quadratic Casimir Magnitude $|C_2|$")
    ax1.set_title("(A) Nahm Pole-Residue Casimir Quantization")
    ax1.grid(axis="y", linestyle=":", alpha=0.5, zorder=0)
    ax1.legend(loc="upper left", frameon=True, facecolor="white", framealpha=0.92)

    # Panel B: Degree-2 polynomial X(y) matrix entries varying strongly with y while eigenvalues remain pinned!
    # Plot Frobenius variation of X_01(y) and X_02(y) vs CONSTANT CharPoly eigenvalues / traces from C01 & C13!
    ys = np.linspace(0.2, 4.0, 200)
    # Using our explicit C01 nilpotent conjugate: X0[1,0]=3, X0[2,1]=4 => X_{02}(y) grows quadratically in y!
    # Compute exact diagonal & off-diagonal entries of X(y) = (I + y N) X0 (I - y N + y^2 N^2)
    N = np.array([[0.0, 1.0, 1.0], [0.0, 0.0, 2.0], [0.0, 0.0, 0.0]])
    X0 = np.array([[2.0, 1.0, -1.0], [3.0, -1.0, 2.0], [0.0, 4.0, 5.0]])
    x00_t, x02_t, tr1_t, tr2_t = [], [], [], []
    for y in ys:
        g = np.eye(3) + y * N
        gi = np.eye(3) - y * N + (y ** 2) * (N @ N)
        Xy = g @ X0 @ gi
        x00_t.append(Xy[0, 0])
        x02_t.append(Xy[0, 2])
        tr1_t.append(np.trace(Xy))
        tr2_t.append(np.trace(Xy @ Xy))

    ax2.plot(ys, x02_t, "-", color="#d73027", lw=2.0, label="Varying entry $\\mathcal{X}_{02}(y)$ (degree 3)")
    ax2.plot(ys, x00_t, "--", color="#fc8d59", lw=1.7, label="Varying diagonal $\\mathcal{X}_{00}(y)$")
    ax2.plot(ys, tr1_t, "-", color="#1b7837", lw=2.0, label="Conserved invariant $\\mathrm{Tr}(\\mathcal{X}(y)) = 6$")
    ax2.plot(ys, np.array(tr2_t) / 10.0, "-.", color="#4575b4", lw=1.8, label="Conserved $\\frac{1}{10}\\mathrm{Tr}(\\mathcal{X}(y)^2) = 5.2$")
    ax2.set_xlabel("Nahm Flow Coordinate $y > 0$")
    ax2.set_ylabel("Matrix Entry / Spectral Invariant Value")
    ax2.set_title("(B) Holomorphic Lax Flow $\\mathcal{X}'=[\\mathcal{A},\\mathcal{X}]$")
    ax2.grid(True, linestyle=":", alpha=0.5)
    ax2.legend(loc="upper left", frameon=True, facecolor="white", framealpha=0.92, fontsize=7.8)

    fig.suptitle("Nahm Pole-Residue Quantization and Holomorphic Lax Characteristic-Polynomial Invariance", fontsize=11.8, fontweight="bold", y=0.96)
    fig.savefig(FIG_DIR / "fig1_nahm_lax_isospectral.png", dpi=300)
    plt.close(fig)


def make_fig2() -> None:
    """Figure 2: Exact O(N) vs SO(N) Weingarten Moment Divergence & Yang-Mills Casimir Ratios."""
    c05 = json.loads((CERT_DIR / "C05_hyperoctahedral_weingarten_N234.json").read_text(encoding="utf-8"))
    c09 = json.loads((CERT_DIR / "C09_yang_mills_casimir_ratios.json").read_text(encoding="utf-8"))

    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11.2, 4.35), gridspec_kw={"width_ratios": [1.05, 1.05]})
    fig.subplots_adjust(wspace=0.28, left=0.075, right=0.97, top=0.85, bottom=0.15)

    # Panel A: Determinant-sensitive moments E_{O(N)} = 0 vs E_{SO(N)} = 1/N! for N=2,3,4
    labels = ["$N=2$\n$u_{00}u_{11}$", "$N=3$\n$u_{00}u_{11}u_{22}$", "$N=4$\n$u_{00}u_{11}u_{22}u_{33}$"]
    e_o = [0.0, 0.0, 0.0]
    e_so = [0.5, 1.0 / 6.0, 1.0 / 24.0]
    e_det = [0.5, 1.0 / 6.0, 1.0 / 24.0]
    x = np.arange(3)
    w = 0.28
    ax1.bar(x - w, e_o, width=w, color="#bdbdbd", edgecolor="#222", lw=0.8, label="$\\mathbb{E}_{O(N)}[f] = 0$ (annihilated)", zorder=3)
    ax1.bar(x, e_so, width=w, color="#d73027", edgecolor="#222", lw=0.8, label="$\\mathbb{E}_{SO(N)}[f] = 1/N!$", zorder=3)
    ax1.bar(x + w, e_det, width=w, color="#4575b4", edgecolor="#222", lw=0.8, label="$\\mathbb{E}_{O(N)}[\\det(U)\\,f] = 1/N!$", zorder=3)

    for idx, val in enumerate(e_so):
        frac_lbl = ["1/2", "1/6", "1/24"][idx]
        ax1.text(x[idx], val + 0.015, frac_lbl, ha="center", va="bottom", fontsize=8.5, fontweight="bold", color="#b2182b")
        ax1.text(x[idx] + w, val + 0.015, frac_lbl, ha="center", va="bottom", fontsize=8.5, fontweight="bold", color="#2c5282")
        ax1.text(x[idx] - w, 0.015, "0", ha="center", va="bottom", fontsize=8.5, fontweight="bold", color="#555555")

    ax1.set_xticks(x)
    ax1.set_xticklabels(labels)
    ax1.set_ylim(0, 0.62)
    ax1.set_ylabel("Exact Rational Group Average")
    ax1.set_title("(A) Exact $\\mathrm{SO}(N)$ vs. $\\mathrm{O}(N)$ Determinant-Coset Gap")
    ax1.grid(axis="y", linestyle=":", alpha=0.5, zorder=0)
    ax1.legend(loc="upper right", frameon=True, facecolor="white", framealpha=0.92, fontsize=8.0)

    # Panel B: Yang-Mills SU(N) Casimir ratios C2(A)/C2(F) = 2N^2/(N^2-1) -> 2 (planar limit)
    Ns = np.array([r["N"] for r in c09["groups"]], dtype=float)
    ratios = np.array([float(Fraction(r["casimir_ratio"])) for r in c09["groups"]])
    c2_f = np.array([float(Fraction(r["C2_fund"])) for r in c09["groups"]])
    ax2.plot(Ns, ratios, "o-", color="#1b7837", lw=2.0, ms=6.5, label="Casimir ratio $C_2(\\mathrm{adj})/C_2(\\mathrm{fund}) = \\frac{2N^2}{N^2-1}$")
    ax2.plot(Ns, c2_f, "s--", color="#4575b4", lw=1.7, ms=5.5, label="Fundamental Casimir $C_2(F) = \\frac{N^2-1}{2N}$")
    ax2.axhline(2.0, color="#d73027", linestyle=":", lw=1.4, label="'t Hooft planar $N\\to\\infty$ limit (= 2)")
    for n_v, rt in zip(Ns, ratios):
        ax2.text(n_v, rt + 0.08, f"{Fraction(2*int(n_v)**2, int(n_v)**2 - 1)}", ha="center", va="bottom", fontsize=8.2, fontweight="bold", color="#1b7837")

    ax2.set_xticks(Ns)
    ax2.set_ylim(0, 3.25)
    ax2.set_xlabel("Gauge Rank $N$ in $\\mathrm{SU}(N)$")
    ax2.set_ylabel("Casimir Invariant / Ratio")
    ax2.set_title("(B) Yang–Mills $\\mathrm{SU}(N)$ Casimir Ratios & Planar Limit")
    ax2.grid(True, linestyle=":", alpha=0.5)
    ax2.legend(loc="lower right", frameon=True, facecolor="white", framealpha=0.92, fontsize=8.0)

    fig.suptitle("Special-Orthogonal Weingarten Coset Moments and SU(N) Gauge Casimir Bridge", fontsize=12.0, fontweight="bold", y=0.96)
    fig.savefig(FIG_DIR / "fig2_weingarten_so_vs_o.png", dpi=300)
    plt.close(fig)


def make_fig3() -> None:
    """Figure 3: SU(N) -> SU(N-1) Gelfand-Tsetlin Branching Sum Rules."""
    c08 = json.loads((CERT_DIR / "C08_gelfand_tsetlin_suN_branching.json").read_text(encoding="utf-8"))
    # Visualize stacked sub-irrep dimensions summing to parent dim across irreps up to dim 24
    chosen = [c for c in c08["cases"] if c["parent_dim"] <= 24]
    labels = [
        "SU(3)\n[1,0] (3)",
        "SU(3)\n[1,1] (8)",
        "SU(3)\n[2,1] (15)",
        "SU(4)\n[1,0,0] (4)",
        "SU(4)\n[1,0,1] (15)",
        "SU(5)\n[1,0,0,0] (5)",
        "SU(5)\n[1,0,0,1] (24)",
        "SU(5)\n[1,1,0,1] (45?)",
    ]
    # Replace last label with exact parent dim dynamically from certificate!
    labels = [
        f"SU({c['N']})\n{c['dynkin_weights']}\n(dim {c['parent_dim']})"
        for c in chosen
    ]

    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11.4, 4.45), gridspec_kw={"width_ratios": [1.25, 0.9]})
    fig.subplots_adjust(wspace=0.28, left=0.065, right=0.98, top=0.85, bottom=0.20)

    palette = ["#2b8cbe", "#e34a33", "#31a354", "#756bb1", "#fd8d3c", "#636363", "#dd1c77", "#1c9099"]
    x = np.arange(len(chosen))
    for i, c in enumerate(chosen):
        bottom = 0
        sdims = sorted(c["sub_dims"], reverse=True)
        for k, d in enumerate(sdims):
            ax1.bar(x[i], d, bottom=bottom, width=0.58, color=palette[k % len(palette)],
                    edgecolor="white", linewidth=0.9, zorder=3)
            if d >= 2 or len(sdims) <= 2:
                ax1.text(x[i], bottom + d / 2.0, str(d), ha="center", va="center",
                         fontsize=8.0, fontweight="bold", color="white", zorder=4)
            bottom += d
        ax1.text(x[i], bottom + 0.5, f"$\\Sigma={bottom}$\n({c['actual_pieces']} pcs)",
                 ha="center", va="bottom", fontsize=7.6, fontweight="bold", color="#222222")

    ax1.set_xticks(x)
    ax1.set_xticklabels(labels, fontsize=7.6)
    ax1.set_ylim(0, max(c["parent_dim"] for c in chosen) * 1.22)
    ax1.set_ylabel("Exact Weyl Dimension (Stacked Sub-Irreps)")
    ax1.set_title("(A) Exact $\\mathrm{SU}(N)\\downarrow\\mathrm{SU}(N-1)$ Weyl Dimension Sum Rules")
    ax1.grid(axis="y", linestyle=":", alpha=0.5, zorder=0)

    # Panel B: SU(3) -> SU(2) Adjoint [1,1] and [2,1] Gelfand-Tsetlin Square Grid
    # Grid for [2, 1]: k1 in {0,1,2}, k2 in {0,1} -> 6 SU(2) irreps with dim = k1 + (1 - k2) + 1
    grid = np.zeros((2, 3))
    for k2 in range(2):
        for k1 in range(3):
            grid[k2, k1] = k1 + (1 - k2) + 1
    ax2.imshow(grid, cmap="Blues", vmin=0.5, vmax=5.0)
    for k2 in range(2):
        for k1 in range(3):
            m = k1 + (1 - k2)
            d = m + 1
            col = "white" if d >= 4 else "#111111"
            ax2.text(k1, k2, f"$m={m}$\n$\\dim={d}$", ha="center", va="center",
                     fontsize=9.2, fontweight="bold", color=col)
    ax2.set_xticks([0, 1, 2])
    ax2.set_xticklabels(["$k_1=0$", "$k_1=1$", "$k_1=2$"])
    ax2.set_yticks([0, 1])
    ax2.set_yticklabels(["$k_2=0$", "$k_2=1$"])
    ax2.set_xlabel("$k_1 \\in \\{0,\\dots,n_1\\}$ ($n_1=2$)")
    ax2.set_ylabel("$k_2 \\in \\{0,\\dots,n_2\\}$ ($n_2=1$)")
    ax2.set_title("(B) $V_{(2,1)}$ ($\\dim=15$) Box Grid: $\\sum \\dim = 15$")

    fig.suptitle("Constructive Gelfand–Tsetlin Branching Rules $\\mathrm{SU}(N)\\downarrow\\mathrm{SU}(N-1)$", fontsize=12.0, fontweight="bold", y=0.96)
    fig.savefig(FIG_DIR / "fig3_sun_branching_lattice.png", dpi=300)
    plt.close(fig)


if __name__ == "__main__":
    make_fig1()
    make_fig2()
    make_fig3()
    print("FIGURES3_GENERATED_OK")
