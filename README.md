# Single-pole pluricomplex Green functions need not be interior C² on strictly pseudoconvex domains

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v5` (2026-12-23)  
**Permanent record:** https://mathpreprints.org/ZIDQF.DJQJS  
**Preprint (Zenodo, v5):** https://doi.org/10.5281/zenodo.25567733  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.24886215  
**Hexagon Math:** https://hexagonmath.org/2612.00645

## Abstract

On any smoothly bounded strictly pseudoconvex domain Omega subset C^n (n >= 2), the single-pole pluricomplex Green function g_Omega(., w) belongs to C^{1,1}(Omega \ {w}), and is C^infinity away from w on strictly convex domains. Whether g_Omega(., w) can fail to be C^2 in the interior has been open for thirty-eight years since Bedford and Demailly's boundary counterexample (1988), and was posed as Question 28 by Z. Blocki in Dinew, Guedj, and Zeriahi (2016). We answer Blocki's question affirmatively. In every dimension n >= 2, we construct an explicit family of smoothly bounded, contractible (real-analytically diffeomorphic to the unit ball), degree-4 real-algebraic strictly pseudoconvex Hartogs domains whose single-pole Green functions at the origin fail to be twice differentiable along an interior hypersurface. We also construct an annular counterexample in C^2 whose Green function is given explicitly (via the Lambert W equation) for fiber radii above its interior singularity hypersurface. Both proofs are elementary, self-contained, and avoid free-boundary PDE regularity theory by reducing via Kiselman-Legendre duality to planar obstacle and Hele-Shaw transitions.

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_blocki_pluricomplex_green_c2/tree/v3/lean (checked with lake comparator using nanoda 0.4.32; Palomar entry PALOMAR-2026-12-06-000084 v1 at https://palomar-registry.org/entry?id=PALOMAR-2026-12-06-000084&version=1 registers 6 selected statements, two for Theorem 1.1 and four for Theorem 1.2, on tag https://github.com/david44hello/paper_blocki_pluricomplex_green_c2/tree/v2.02/lean ). 20 of 22 checked statements are proved unconditionally (the geometry of the domains and the failure of C^2 in Theorems 1.1 and 1.2, the explicit formula of Theorem 1.2(1), Proposition 2.1, Lemma 2.2, and Lemmas 2.3 and 3.1–3.3 under the continuity hypothesis they state), and 2 (the failure of twice differentiability at every point of Σ_c in Theorems 1.1 and 1.2(2)) are proved from one cited result (the C^1 regularity of the Green function away from its pole, Błocki (2000)) passed as a theorem input (not formalized in Lean, and not a custom Lean axiom).

## Contents

- `paper/blocki_pluricomplex_green_c2_v5.pdf`: the paper (v5, 22 pages).
- `paper/blocki_pluricomplex_green_c2_v5.tex`: its LaTeX source.
- `lean/` and `comparator/`: the Lean 4 formalization.
- To check the Lean files: install Lean with [`elan`](https://github.com/leanprover/elan), then `cd lean && bash scripts/check.sh`.
- `SHA256SUMS`: checksums of the files.

Earlier versions remain available at their tags.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- The Lean 4 files and the documentation of this repository: Copyright (C) Dave Goel 2026–now, Apache License, Version 2.0.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v3`** — [`timestamps/v3/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_blocki_pluricomplex_green_c2/blob/main/timestamps/v3/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v3/SHA256SUMS.txt`](https://github.com/david44hello/paper_blocki_pluricomplex_green_c2/blob/main/timestamps/v3/SHA256SUMS.txt) (40 files: PDF, TeX source, lean/, comparator/) | RFC 3161 (DigiCert): `2026-12-21 02:47:28 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981009** (`2026-12-21 03:06:20 UTC`)
- **`v4`** — [`timestamps/v4/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_blocki_pluricomplex_green_c2/blob/main/timestamps/v4/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v4/SHA256SUMS.txt`](https://github.com/david44hello/paper_blocki_pluricomplex_green_c2/blob/main/timestamps/v4/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-22 14:45:54 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981189** (`2026-12-22 15:48:42 UTC`)
- **`v5`** — [`timestamps/v5/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_blocki_pluricomplex_green_c2/blob/main/timestamps/v5/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v5/SHA256SUMS.txt`](https://github.com/david44hello/paper_blocki_pluricomplex_green_c2/blob/main/timestamps/v5/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-23 13:50:19 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981317** (`2026-12-23 15:06:02 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
