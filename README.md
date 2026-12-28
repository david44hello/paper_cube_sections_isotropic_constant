# Central Cube Sections Nearly Parallel to Every Edge Satisfy the Sharp Slicing Conjecture Strictly in Every Positive Codimension

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v2` (2026-12-28)  
**Permanent record:** https://mathpreprints.org/VCCXL.RXPQC  
**Preprint (Zenodo, v2):** https://doi.org/10.5281/zenodo.25703746  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25670511

## Abstract

The sharp slicing conjecture for origin-symmetric convex bodies states that no such body has a larger isotropic constant than the cube, that is, L_K ≤ 1/√12. We prove this, with strict inequality and an explicit gap, for every proper central section of the cube [-1, 1]^N that is nearly parallel to all edges, in the sense that the projection of each standard basis vector onto the normal space has squared length at most 0.006. The codimension can grow proportionally to N. For a section K of dimension n and codimension k ≥ 1, let m be the largest of these squared lengths and δ the sum of their squares. We prove 2n log(1/(√12 L_K)) > k/500 if m ≤ 0.006. We also obtain the uniform expansion 2n log(1/(√12 L_K)) = k(log(6/π) − 3/5) − (3/175)δ + O(√m δ) as m tends to zero, however unequal the projection lengths are. The conjecture for all central sections of cubes, which is equivalent to the full conjecture, remains open. The proof estimates the volume of the section by Gaussian smoothing and its covariance by integrating vector fields tangent to the section. A weighted expansion of the coordinate marginals connects the two estimates, and a further section controls the smallest covariance eigenvalues.

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_cube_sections_isotropic_constant/tree/main/lean

Lean 4 (`v4.37.1`) checked proofs of Theorems 1.1–1.4, Corollary 1.5, Theorem 1.6, Theorem 1.7, and Corollary 6.1 of version 1 (`7` compared declarations in `lean/RegistryChallenge.lean`, all `7` direct and unconditional, with all `13` numbered results of the paper proved in the library) — checked against their stated Lean declarations via `lake comparator` and independently verified with `nanoda`. The proofs use only Lean's three standard axioms, with no external theorems, custom axioms, paper-specific proof steps, or computer-check hypotheses assumed. The full symmetric slicing conjecture remains open, and no optimality is claimed for the constants `0.006` or `1/500`.

The [Lean README](lean/README.md) details the compared statements, library results, and verification commands. The [claim map](lean/CLAIM_MAP.tsv) and [proof guide](lean/WHAT_TO_READ.md) index the individual declarations.

Theorem numbers as in version 1 of the paper.

Blog and proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_cube_sections_isotropic_constant/

## Contents

- `paper/cube_sections_isotropic_constant_v2.pdf`: the paper (v2, 18 pages).
- `paper/cube_sections_isotropic_constant_v2.tex`: its LaTeX source.
- `lean/`: the Lean 4 formalization.
- `LICENSE`: rights notice for the Lean files and documentation.
- `NOTICE`: attribution and Apache License 2.0 notice for the adapted Prékopa–Leindler proof in `lean/CubeSections/Prekopa.lean`.
- `SHA256SUMS`: checksums of the files.

Earlier versions remain available at their tags.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- Lean 4 files and repository documentation (`lean/` and root documentation): Copyright (C) Dave Goel 2026–now. All rights reserved (see `LICENSE`). The adapted Prékopa–Leindler proof in `lean/CubeSections/Prekopa.lean` retains its original Apache License 2.0 terms (see `NOTICE` and `lean/licenses/Apache-2.0.txt`). Mathlib and Lean are separate dependencies under their own licenses.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1-lean`** — [`timestamps/v1-lean/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_cube_sections_isotropic_constant/blob/main/timestamps/v1-lean/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1-lean/SHA256SUMS.txt`](https://github.com/david44hello/paper_cube_sections_isotropic_constant/blob/main/timestamps/v1-lean/SHA256SUMS.txt) (124 files: lean/) | RFC 3161 (DigiCert): `2026-12-28 02:47:40 UTC` (verified) | Bitcoin (OpenTimestamps): Pending confirmation (submitted `2026-12-28 02:47 UTC`)
- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_cube_sections_isotropic_constant/blob/main/timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_cube_sections_isotropic_constant/blob/main/timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-26 23:35:22 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981756** (`2026-12-26 23:49:34 UTC`)
- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_cube_sections_isotropic_constant/blob/main/timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](https://github.com/david44hello/paper_cube_sections_isotropic_constant/blob/main/timestamps/v2/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-28 03:29:06 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981932** (`2026-12-28 03:48:36 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
