# Single-pole pluricomplex Green functions need not be interior $C^2$ on strictly pseudoconvex domains

Author: Dave Goel

## Paper (v1.02, December 5, 2026)

This paper resolves Question 28 of Z. Blocki (in Dinew, Guedj, and Zeriahi, 2016) by constructing explicit smoothly bounded, contractible, degree-4 real-algebraic strictly pseudoconvex Hartogs domains in every dimension $n \ge 2$ whose single-pole pluricomplex Green functions fail to be interior $C^2$, together with an explicit annular counterexample in $\mathbb{C}^2$.

- **Zenodo (all versions):** https://doi.org/10.5281/zenodo.24886215
- **Zenodo (v1.02):** https://doi.org/10.5281/zenodo.24886216
- **Paper PDF (v1.02, 21 pages):** [paper/Goel_blocki_pluricomplex_green_c2_v1.02.pdf](paper/Goel_blocki_pluricomplex_green_c2_v1.02.pdf)
- **Public LaTeX source (v1.02):** [tex/blocki_pluricomplex_green_c2_v1.02.tex](tex/blocki_pluricomplex_green_c2_v1.02.tex)

## Lean 4 Formalization & Palomar Registration

- **Palomar Registry Entry (`PALOMAR-2026-12-06-000084` v1, automated review: no problems identified):** https://palomar-registry.org/entry?id=PALOMAR-2026-12-06-000084&version=1
  - Registers the 6 flagship unconditional declarations of Theorems 1.1 and 1.2, proved in Lean 4.35.0 from Lean's three standard axioms alone (`propext`, `Classical.choice`, `Quot.sound`) with zero custom axioms and zero `sorry` in `lean/BlockiGreen/` and `lean/RegistrySolution.lean`, checked with `lake comparator` using `nanoda 0.4.32` and `con-ron`.
- **[lean/](lean/)** — Lean 4.35.0 formalization (library `BlockiGreen`, Mathlib `v4.35.0`): all 22 mapped declarations (Theorems 1.1–1.2, Proposition 2.1, Lemmas 2.2–2.3, and Lemmas 3.1–3.3), Palomar registry challenge/solution pair (`RegistryChallenge.lean`, `RegistrySolution.lean`, `formalization.yaml`), and verification scripts. Start with [lean/README.md](lean/README.md) and [lean/WHAT_TO_READ.md](lean/WHAT_TO_READ.md).
- **[comparator/](comparator/)** — standalone 22-target full-library `lake comparator` challenge (`Challenge.lean`), configuration (`comparator.json`), and instructions. See [comparator/README.md](comparator/README.md).

## How to verify

Install Lean via [`elan`](https://github.com/leanprover/elan) and run from `lean/`:

```sh
cd lean
bash scripts/check.sh
```

Expected final output line:

```text
PASS Build, source scan and mapped declaration audit.
```

## Licensing

- **Paper PDF and LaTeX source (`paper/`, `tex/`):** Copyright (C) Dave Goel 2026--now. All rights reserved.
- **Lean 4 formalization, comparator, and repository code (`lean/`, `comparator/`):** Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see [LICENSE](LICENSE) and [NOTICE](NOTICE).
