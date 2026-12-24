<!-- LIVE-LINKS-START -->
**Checked by three separate proof checkers: Lean 4, nanoda and con-ron. Statements compared with Comparator. Registered on Palomar: [PALOMAR-2026-12-06-000084](https://palomar-registry.org/entry?id=PALOMAR-2026-12-06-000084&version=1).**

All main theorems of the paper are proved, given cited theorems from the literature (listed below; zero custom Lean axioms).

| Check | What it tells the reader | Result |
|---|---|---|
| Lean 4 | every step of the proofs is correct | passed |
| nanoda and con-ron | two other proof checkers, written independently, agree with Lean | passed |
| Comparator | the theorems that are proved are exactly the ones we state | passed |
| Palomar | a public registry of Lean proofs, which ran these checks again for the theorems in its entry | registered December 6, 2026 |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_blocki_pluricomplex_green_c2/
<!-- LIVE-LINKS-END -->

# Lean 4 formalization of *Single-pole pluricomplex Green functions need not be interior $C^2$ on strictly pseudoconvex domains*

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_blocki_pluricomplex_green_c2).

This Lean 4 library proves from Lean's three standard axioms alone (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms and zero `sorry` in `lean/BlockiGreen/` and `lean/RegistrySolution.lean`, all 22 mapped declarations in `BlockiGreen.Paper.Statements`: Theorem 1.1 in every complex dimension $n = m + 2 \ge 2$ (unconditionally proving $g_{\Omega_\eta}(\cdot, 0) \notin C^2(\Omega_\eta \setminus \{0\})$ with zero regularity hypotheses, together with the quantitative pointwise failure along the interior hypersurface under $C^1$ via the Legendre-profile trajectories `tProfileEta` at $s_0 \pm \delta$ and the right flat-plateau alternative), Theorem 1.2 in $\mathbb{C}^2$ (unconditionally proving cutoff existence, the explicit Lambert-$W$ Green function above $\Sigma_c$ with right second-derivative limit $8\pi^2 / (\pi^2 + 2)^3$, and $g_{\Omega_{\mathrm{exp}}}(\cdot, (1, 0)) \notin C^2(\Omega_{\mathrm{exp}} \setminus \{(1, 0)\})$ with zero regularity hypotheses, together with the quantitative pointwise failure under $C^1$ via either a left flat plateau or the left `limsup` ceiling along `tProfileExp` at $\lambda_c + \delta$), Proposition 2.1, Lemmas 2.2–2.3, and Lemmas 3.1–3.3 (with Lemmas 2.3(2)–(3), 3.1(3)–(4), 3.2, and 3.3 taking the paper's explicit $C^0$ hypothesis on $g_{\Omega_\eta}(\cdot, 0)$).

For a reader's guide to the definitions, module structure, proof routes, and multi-kernel verification receipts, see [WHAT_TO_READ.md](WHAT_TO_READ.md).

## How to verify

Install Lean via [`elan`](https://github.com/leanprover/elan) and run from this directory (`lean/`):

```sh
bash scripts/check.sh
```

Expected final output lines:

```text
PASS Source scan and claim-map format.
Audited 22 distinct declarations across 22 mapped rows (2 unmapped).
PASS Published AUDIT.md matches the permitted axiom reports.
PASS Build, source scan and mapped declaration audit.
```

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License, Version 2.0 (see LICENSE and NOTICE).
