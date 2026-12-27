# Central Cube Sections Nearly Parallel to Every Edge Satisfy the Sharp Slicing Conjecture Strictly in Every Positive Codimension

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v1` (2026-12-26)  
**Permanent record:** https://mathpreprints.org/VCCXL.RXPQC  
**Preprint (Zenodo, v1):** https://doi.org/10.5281/zenodo.25670512  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25670511

## Abstract

The sharp slicing conjecture for origin-symmetric convex bodies states that no such body has a larger isotropic constant than the cube, that is, L_K ≤ 1/√12. We prove this, with strict inequality and an explicit gap, for every proper central section of the cube [-1, 1]^N that is nearly parallel to all edges, in the sense that the projection of each standard basis vector onto the normal space has squared length at most 0.006. The codimension can grow proportionally to N. For a section K of dimension n and codimension k ≥ 1, let m be the largest of these squared lengths and δ the sum of their squares. We prove 2n log(1/(√12 L_K)) > k/500 if m ≤ 0.006. We also obtain the uniform expansion 2n log(1/(√12 L_K)) = k(log(6/π) − 3/5) − (3/175)δ + O(√m δ) as m tends to zero, however unequal the projection lengths are. The conjecture for all central sections of cubes, which is equivalent to the full conjecture, remains open. The proof estimates the volume of the section by Gaussian smoothing and its covariance by integrating vector fields tangent to the section. A weighted expansion of the coordinate marginals connects the two estimates, and a further section controls the smallest covariance eigenvalues.

## Contents

- `paper/cube_sections_isotropic_constant_v1.pdf`: the paper (v1, 18 pages).
- `paper/cube_sections_isotropic_constant_v1.tex`: its LaTeX source.
- `SHA256SUMS`: checksums of the files.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-26 23:35:22 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981756** (`2026-12-26 23:49:34 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
