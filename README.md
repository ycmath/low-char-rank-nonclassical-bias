# Sharp Trilinear Slice Rank, Explicit Quartic Partition Rank, and Linear Non-Classical Strength–Bias in Low Characteristic

**Dual-Rail Carrier Program — Companion Release #30**

DOI: [10.5281/zenodo.25457842](https://doi.org/10.5281/zenodo.25457842) *(Concept DOI; canonical series index **#30**)*  
Author: Won Chul Yang  
Code License: Apache-2.0 (`LICENSE`)  
Text and Manuscript License: CC BY 4.0 (`LICENSE-text`)  
Citation metadata: `CITATION.cff`

---

## Overview

This repository contains the complete, self-contained mathematical manuscript, machine-checked Lean 4 proof library (zero external dependencies, zero `sorry`, zero `native_decide`, zero `Classical.choice`), and exact zero-float Python verification suite establishing four explicit theorems in low-characteristic additive combinatorics, multilinear tensor rank, and dual-rail Fourier spectral analysis:

1. **Universal Trilinear Slice-Rank Bound (Theorem 1.1):** For every finite field $\mathbb{F}_q$ and every linear matrix subspace $\mathcal{M} \subseteq \operatorname{Hom}(Y, Z)$,
   $$|\mathcal{M}|\,\operatorname{cover}(\mathcal{M}) \le 2 \sum_{A \in \mathcal{M}} \operatorname{rank}(A),$$
   bypassing commutative rank to remove the finite-field overhead $(1 - q^{-1})^{-1}$ and proving the exact pure-integer inequality
   $$|Z|^3 q^{\operatorname{sr}(T)} \le (|A|\,|B|)^3 \quad\Longrightarrow\quad \operatorname{sr}(T) \le 3\,\operatorname{ar}(T)$$
   (strict for every $T \ne 0$, including $\mathbb{F}_2$ and $\mathbb{F}_3$). For $3 \times 3 \times 3$ tensors of slice rank $3$ over any $\mathbb{F}_q$,
   $$\operatorname{bias}(T) \le \max\!\left\{\left(\frac{2q-1}{q^2}\right)^3,\; \frac{q^3 + q^2 - 1}{q^5}\right\},$$
   complemented by the symmetric flag inequality, the tripartite identity $\operatorname{sr}(S) = 3\tau(S) = 3\operatorname{sr}(T)$, and the minimal seven-dimensional alternating separation $O_{7.10}$ ($\operatorname{sr} = 7 < 9 = 3\tau$).
2. **Self-Contained Explicit Order-Four Tensor Bound (Theorem 1.2):** Using Gibbs resampling, uniformization on bilinear zero sets, seven-step projective relative Schur complements over $\mathbb{P}^1(\mathbb{F}_{16})$ ($\delta = 31/120$), projective kernel interpolation, the exact rational budget $566{,}091{,}751{,}333{,}933 / 4{,}976{,}640{,}000{,}000 < 114$, and an explicit rank-$24$ binary triple-multiplication descent from $\mathbb{F}_{16}$ to $\mathbb{F}_2$,
   $$\operatorname{pr}_{\mathbb{F}_{16}}(T) \le 114\,\operatorname{ar}_{\mathbb{F}_{16}}(T), \qquad \operatorname{pr}_{\mathbb{F}_2}(T) \le 2736\,\operatorname{ar}_{\mathbb{F}_2}(T),$$
   with zero dense-variety, geometric invariant theory, or external field-extension black boxes.
3. **Explicit Linear Low-Characteristic Strength–Bias Bounds (Theorem 1.3):** For non-classical cubics over $\mathbb{F}_2$ and $\mathbb{F}_3$,
   $$c_p\,\operatorname{ar}(T_P) \le R_3(P) \le 2\tau(T_P) + 1 \le 6\,\operatorname{ar}(T_P) + 1 \le 24\,b(P) + 1 \qquad (c_2 = \tfrac{1}{4},\ c_3 = \tfrac{1}{2}),$$
   with $R_3^{\mathrm{atom}}(P) \le \tau(T_P) \le 3\,\operatorname{ar}(T_P)$ over $\mathbb{F}_2$. For binary non-classical quartics $P \in \operatorname{Poly}_{\le 4}(\mathbb{F}_2^n \to \frac{1}{16}\mathbb{Z}/\mathbb{Z})$, amortized three-pairing relation elimination, symmetry-reduced two-generator $S_4$-equivariance, divided-square integration $\Delta^4(\iota(q)/4) = \frac{1}{2}\operatorname{Pf}_2(B)$, single-bit collapse, and zero-carry-leakage binary telescoping yield
   $$R_4(P) \le \frac{23}{3}\operatorname{pr}_{\mathbb{F}_2}(T_P) + 1, \qquad R_4^{\mathrm{atom}}(P) \le \frac{23}{6}\operatorname{pr}_{\mathbb{F}_2}(T_P) + 1,$$
   and hence
   $$\frac{1}{12}\,\operatorname{ar}_{\mathbb{F}_2}(T_P) \le R_4(P) \le 20976\,\operatorname{ar}_{\mathbb{F}_2}(T_P) + 1 \le 167808\,b(P) + 1,$$
   alongside an eight-line linear classical Schmidt strength lower bound $\frac{1}{4}\operatorname{rank}(B) - \frac{1}{2}$ for $S_4$.
4. **Exact Derivative Spectral Identity and Dual-Rail Collision-Defect Bridge (Theorem 1.4):** For every $P \in \operatorname{Poly}_{\le d}(\mathbb{F}_p^n \to \mathbb{T})$ and Fourier $\ell^1$ mass $A(f) = \sum_\xi |\widehat{f}(\xi)|$,
   $$p^{-\operatorname{ar}(T_P)} = \mathbb{E}_{h_1,\dots,h_{d-2} \in \mathbb{F}_p^n} A\!\left(e(\Delta_{h_1}\cdots\Delta_{h_{d-2}} P)\right)^{-2},$$
   linking analytic rank directly to the minimal-rank dual-rail collision defect $\Delta_{\min}(\mathcal{T}_{D_{f_h} H}; N) = N^3(A(f_h) - 1)$ for classical binary cubics, together with the combined spectral bound $\log_2 A((-1)^C) \ge \max\{\frac{1}{2}\operatorname{ar}(T_C), \frac{1}{4}\max_h \operatorname{rank} T_C(h)\}$ and two exact spectral separations.

---

## Repository Layout

- `paper/` — Authoritative modular LaTeX manuscript (`paper.tex`, `references.bib`, `sections/*.tex`), synchronized UTF-8 Markdown synopsis (`paper.md`), reproducible PDF (`paper.pdf`, built with `MiKTeX-pdfTeX` under `SOURCE_DATE_EPOCH=1797379200`), positional manifest gate (`verify_paper_numbers.py`, `number_manifest.json`), and deterministic temp-directory PDF builder (`build_paper.py`, pinning `lint_paper_prose` 1.0.0 by SHA-256).
- `lean/lowcharrank/` — Standalone core Lean 4 (`leanprover/lean4:v4.35.0`) proof library (`LowCharRank.lean` + 9 submodules, 13,716 lines; 2,364 environment declarations, 788 listed public declarations = 534 theorems + 254 definitions/types; dynamic axiom sweep `disallowed=0`, `axioms_used=[Quot.sound, propext]`, 0 `Classical.choice`; frozen `axcheck.lean` and `axcheck.log`). `Order4Schur.lean` proves the algebraic Schur identity, projective rational budget, and conditional well-founded closure assuming the one-step contraction proved in Section 5, while `F16Descent.lean` proves the unconditional general $\mathbb{F}_{16} \to \mathbb{F}_2$ descent (see Appendix A for full `K` vs. `K+T` scope).
- `verification/` — Six standalone zero-float standard-library Python replay scripts, unified runner (`run_all.py`), frozen transcript outputs (`frozen/`), exact machine-readable certificate summary (`certificates/fact_summary.json`, 1,620 fact leaf fields / 1,650 total JSON leaves), and independent clean-room rebuild (`independent/rebuild_facts.py`, 0 sibling imports, 100% recursive match).

---

## Verification and Reproduction

Run the full formal, computational, and manuscript verification pipeline from the repository root:

```bash
cd lean/lowcharrank && lake build && lake env lean axcheck.lean
cd ../..
PYTHONOPTIMIZE=1 python -B -X utf8 -W error verification/run_all.py --verify
PYTHONOPTIMIZE=1 python -B -X utf8 -W error verification/independent/rebuild_facts.py
python -B -X utf8 paper/verify_paper_numbers.py --mutate
python -B -X utf8 paper/build_paper.py --self-test
python -B -X utf8 paper/build_paper.py --compile-only
```

All verification scripts use only the Python standard library, contain zero floating-point arithmetic and zero `assert` statements, and run cleanly under `PYTHONOPTIMIZE=1 python -B -X utf8 -W error`.

---

## Companion Releases (Dual-Rail Carrier Program)

- **Companion Release 16:** *Native Phase-Polynomial Execution, Optimal Deep Boundary Identification, and the Single-Hadamard Mixing Dichotomy on the Flat Weyl Operator Chart* — Zenodo Concept DOI `10.5281/zenodo.24722581`
- **Companion Release 19:** *Odd-Prime Heisenberg–Weyl Operator Atlases, Multi-Evidence s-Rail Holography, and Covering-Free Self-Addressing Demodulation* — Zenodo Concept DOI `10.5281/zenodo.25030209`
- **Companion Release 23:** *Cubic Weyl-Chart Compilation and Collision Defect in Dual-Rail Operator Holography* — Zenodo Concept DOI `10.5281/zenodo.25265366`

---

## Provenance and Licensing

Automated computational and proof-checking tools assisted with small-dimension orbit enumeration, exact rational and cyclotomic checks, Lean 4 formalization, and manuscript typography/consistency verification. All mathematical definitions, theorem statements, proofs, and editorial judgments were reviewed and verified by the author.

- Source code, Lean 4 proofs, and verification scripts are licensed under the **Apache License 2.0** (`LICENSE`).
- Manuscript text, figures, and documentation are licensed under **Creative Commons Attribution 4.0 International (CC BY 4.0)** (`LICENSE-text`).
