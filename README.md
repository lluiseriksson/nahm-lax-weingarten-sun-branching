# Nahm Isospectrality, $\mathrm{SO}(N)$ Weingarten Moments, and $\mathrm{SU}(N)$ Branching Laws

**Author:** Lluis Eriksson (`editor@airr.science`)  
**AI Assistance Disclosure:** Developed and formally verified with Google Antigravity assistance.  
**Licenses:** Code, Lean 4 proofs, and exact-$\mathbb{Q}$ certificates under **MIT** (`LICENSE`); manuscript (`paper/main.pdf`) and figures (`figures/*.png`) under **CC-BY-4.0**.  
**Origin:** Synthesizes `mo-339195`, `mo-364052`, and `mo-162629` (tracked via [`lefttosolve-knowledge-hub`](https://github.com/lluiseriksson/lefttosolve-knowledge-hub)), bridging directly to `THE-ERIKSSON-PROGRAMME`, `lean-2d-yang-mills`, and `ym-d4-isospectral-vext-rg`.

---

## Verification & Reproducibility

| Layer | File | Standard |
|---|---|---|
| **Lean 4.36.0 Formal Kernel** | [`lean/NahmLaxWeingartenBranching.lean`](lean/NahmLaxWeingartenBranching.lean) | 20 constructive theorems, zero Mathlib, `-DwarningAsError=true`, `0 sorry`, `0 grind`, `0 Classical.choice` |
| **Zero-Float Exact-$\mathbb{Q}$ Engine** | [`verify_nahm_lax_weingarten.py`](verify_nahm_lax_weingarten.py) | 16 canonical certificates (`C01`–`C16`) + SHA-256 `certificates/MANIFEST.json`, AST-audited (`0` floats, `0 /`, `0 **`) |
| **Adversarial Test Suite** | [`tests/test_adversarial.py`](tests/test_adversarial.py) | 58 `pytest` checks |
| **Figures & Monograph** | [`paper/main.pdf`](paper/main.pdf), [`figures/`](figures/) | 3 inspected 300-DPI figures, clean 5-page Tectonic PDF (`0 Overfull \hbox`) |
