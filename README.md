# Single-pole pluricomplex Green functions need not be interior $C^2$ on strictly pseudoconvex domains

**Author:** Dave Goel ([ORCID: 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))

**Preprint (v3, December 20, 2026, 22 pages):** [`paper/Goel_blocki_pluricomplex_green_c2_v3.pdf`](paper/Goel_blocki_pluricomplex_green_c2_v3.pdf) · [`tex/blocki_pluricomplex_green_c2_v3.tex`](tex/blocki_pluricomplex_green_c2_v3.tex)
**Zenodo DOI (all versions):** https://doi.org/10.5281/zenodo.24886215 (v2.00: https://doi.org/10.5281/zenodo.24912404 ; v1.02: https://doi.org/10.5281/zenodo.24886216 )
**Hexagon Math:** https://hexagonmath.org/2612.00645 (`hexagon:2612.00645`)
**Timestamp proofs:** [`timestamps/`](https://github.com/david44hello/paper_blocki_pluricomplex_green_c2/tree/main/timestamps)

## Summary

This paper resolves Question 28 of Z. Błocki (in Dinew, Guedj, and Zeriahi, 2016) by constructing explicit smoothly bounded, contractible, degree-4 real-algebraic strictly pseudoconvex Hartogs domains in every dimension $n \ge 2$ whose single-pole pluricomplex Green functions fail to be interior $C^2$, together with an explicit annular counterexample in $\mathbb{C}^2$. These results are verified in Lean.

## Lean 4 Formalization & Palomar Registration

- **Full Lean 4 formalization (`v3`, preserved byte-identically from `v2.00`):** [`lean/`](https://github.com/david44hello/paper_blocki_pluricomplex_green_c2/tree/v3/lean) and [`comparator/`](https://github.com/david44hello/paper_blocki_pluricomplex_green_c2/tree/v3/comparator) — verified in Lean 4 using only Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero custom axioms and zero `sorry`, checked standalone with `lake comparator` using `nanoda` 0.4.32 across all 22 mapped declarations (Theorems 1.1 and 1.2, Proposition 2.1, Lemmas 2.2–2.3, and Lemmas 3.1–3.3; the pointwise curvature bounds along $`\Sigma_c`$ use the paper's $C^1$ regularity condition).
- **Palomar Registry Entry (`6` selected declarations):** [PALOMAR-2026-12-06-000084 v1](https://palomar-registry.org/entry?id=PALOMAR-2026-12-06-000084&version=1) — registers the 6 selected Theorem 1.1 and 1.2 declarations (distinct from the full 22-declaration standalone comparison).

## How to verify

Install Lean via [`elan`](https://github.com/leanprover/elan) and run from `lean/`:

```sh
cd lean
bash scripts/check.sh
```

## Licensing

- **Paper PDF and LaTeX source (`paper/`, `tex/`):** Copyright (C) Dave Goel 2026. All rights reserved.
- **Lean 4 formalization, comparator, and repository code (`lean/`, `comparator/`):** Copyright (C) Dave Goel 2026. Licensed under the Apache License 2.0; see [LICENSE](LICENSE) and [NOTICE](NOTICE).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v3`** — [`timestamps/v3/TIMESTAMP_PROOF.md`](timestamps/v3/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v3/SHA256SUMS.txt`](timestamps/v3/SHA256SUMS.txt) (40 files: PDF, source archive, lean/, comparator/) | RFC 3161 (DigiCert): `2026-12-21 02:47:28 UTC` (verified) | Bitcoin (OpenTimestamps): Pending Bitcoin confirmation (submitted `2026-12-21 02:47 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
