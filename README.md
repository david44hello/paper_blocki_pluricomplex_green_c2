# Single-pole pluricomplex Green functions need not be interior $C^2$ on strictly pseudoconvex domains

**Author:** Dave Goel ([ORCID: 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))

**Preprint (v4, 22 pages):** [`paper/Goel_blocki_pluricomplex_green_c2_v4.pdf`](paper/Goel_blocki_pluricomplex_green_c2_v4.pdf) · [`tex/blocki_pluricomplex_green_c2_v4.tex`](tex/blocki_pluricomplex_green_c2_v4.tex)
**Permanent record:** https://mathpreprints.org/ZIDQF.DJQJS
**Zenodo DOI (all versions):** https://doi.org/10.5281/zenodo.24886215 (v4: https://doi.org/10.5281/zenodo.25528595 ; v3: https://doi.org/10.5281/zenodo.25468980 ; v2.00: https://doi.org/10.5281/zenodo.24912404 ; v1.02: https://doi.org/10.5281/zenodo.24886216 )
**Hexagon Math:** https://hexagonmath.org/2612.00645 (`hexagon:2612.00645`)
**Timestamp proofs:** [`timestamps/`](https://github.com/david44hello/paper_blocki_pluricomplex_green_c2/tree/main/timestamps)

## Summary

This paper resolves Question 28 of Z. Błocki (in Dinew, Guedj, and Zeriahi, 2016) by constructing explicit smoothly bounded, contractible, degree-4 real-algebraic strictly pseudoconvex Hartogs domains in every dimension $n \ge 2$ whose single-pole pluricomplex Green functions fail to be interior $C^2$, together with an explicit annular counterexample in $\mathbb{C}^2$.

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_blocki_pluricomplex_green_c2/tree/v3/lean (checked with `lake comparator` using `nanoda` 0.4.32; Palomar entry `PALOMAR-2026-12-06-000084` v1 at https://palomar-registry.org/entry?id=PALOMAR-2026-12-06-000084&version=1 registers 6 selected statements, two for Theorem 1.1 and four for Theorem 1.2, on tag https://github.com/david44hello/paper_blocki_pluricomplex_green_c2/tree/v2.02/lean ). 20 of 22 checked statements are proved unconditionally (the geometry of the domains and the failure of $C^2$ in Theorems 1.1 and 1.2, the explicit formula of Theorem 1.2(1), Proposition 2.1, Lemma 2.2, and Lemmas 2.3 and 3.1–3.3 under the continuity hypothesis they state), and 2 (the failure of twice differentiability at every point of $`\Sigma_c`$ in Theorems 1.1 and 1.2(2)) are proved from one cited result (the $C^1$ regularity of the Green function away from its pole, Błocki (2000)) passed as a theorem input (not formalized in Lean, and not a custom Lean axiom).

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

- **`v3`** — [`timestamps/v3/TIMESTAMP_PROOF.md`](timestamps/v3/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v3/SHA256SUMS.txt`](timestamps/v3/SHA256SUMS.txt) (40 files: PDF, TeX source, lean/, comparator/) | RFC 3161 (DigiCert): `2026-12-21 02:47:28 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981009** (`2026-12-21 03:06:20 UTC`)
- **`v4`** — [`timestamps/v4/TIMESTAMP_PROOF.md`](timestamps/v4/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v4/SHA256SUMS.txt`](timestamps/v4/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-22 14:45:54 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981189** (`2026-12-22 15:48:42 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
