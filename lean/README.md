<!-- LIVE-LINKS-START -->
**Checked by two separate proof checkers: Lean 4 and nanoda. Statements compared with Comparator.**

All main theorems of the paper are proved using only Lean's three standard axioms, with no external results assumed.

| Check | What it tells the reader | Result |
| --- | --- | --- |
| Lean 4 | Lean checked the proofs of all seven main results. | Passed |
| nanoda | An independent checker verified the seven exported proofs. | Passed |
| Comparator | All seven results match their reference statements in `RegistryChallenge.lean`. | Passed |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_cube_sections_isotropic_constant/
<!-- LIVE-LINKS-END -->

Theorem numbers as in version 1 of the paper.

# Central Cube Sections Nearly Parallel to Every Edge Satisfy the Sharp Slicing Conjecture Strictly in Every Positive Codimension

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_cube_sections_isotropic_constant).

Cut the cube [−1, 1]ᴺ by a linear subspace of codimension k, where 1 ≤ k < N. For each coordinate direction, let ρᵢ be the squared length of its projection on the normal space. Write m = max ρᵢ, δ = ∑ ρᵢ² and n = N−k. If **m ≤ 0.006**, the isotropic constant L of the section K is strictly below the cube value 1/√12. The gap G = 2n log(1/(√12 L)) exceeds k/500. The isotropic constants of equal-weight hyperplane sections tend to 1/√12 as N grows.

## Results

The expansions describe the limit as m tends to zero. The uniform estimates below control the errors over the entire stated range.

Volume and covariance C are intrinsic to K. Write D = N−3 tr C and b = log(6/π)−3/5. For the expansions in 1.2–1.7 and the explicit lower bound on G/k in 1.6 fix 0 < m₀ < 1/2 and take m ≤ m₀. Each error constant depends only on m₀. In rows 1.2–1.5 the absolute error is bounded by that constant times √m δ. The identity for G in terms of L holds for every section, and the last assertion of 1.6 has its own hypotheses.

| Result | Conclusion |
| --- | --- |
| Theorem 1.1 | For m ≤ 0.006, G > k/500, L < exp(−k/(1000n))/√12 and L < 1/√12. |
| Theorem 1.2 | The first two terms of 2 log(vol(K)/2ⁿ) are k log(6/π) − 3δ/10. |
| Theorem 1.3 | The first two terms of D are 2k/5 + 18δ/175. |
| Theorem 1.4 | The expansion of −log det(3C) is D−k + 9δ/50 up to the stated error. |
| Corollary 1.5 | The first two terms of G are kb − 3δ/175. |
| Theorem 1.6 | Put t = √(δ/k) and a = 2/(1−√(2m)). Then G/k = b + O(t²) and G/k ≥ b − (2.25+3.8a)t − 0.9a²t². The strict gap G > k/500 also holds whenever m ≤ 1/4 and δ/k ≤ 2·10⁻⁶. |
| Theorem 1.7 and Corollary 6.1 | For every s ≥ 0 the uniform estimate for smooth even coordinate tests with vanishing uniform zeroth and second moments gives a quartic correction. The proof also constructs the marginal densities and bounds their summed L¹ error. The [guide](WHAT_TO_READ.md) gives the normalization, test norm and rate. |

[Main.lean](CubeSections/Main.lean) proves these seven declarations. The library proves both geometric inequalities used in the argument, rank-one Brascamp–Lieb and Vaaler’s volume lower bound. It adds no axioms and assumes no computer checks. The [claim map](CLAIM_MAP.tsv) also lists the supporting propositions and lemmas.

The comparison includes one equal-weight sharpness family. The library also proves the limit for every equal-weight hyperplane family as N = r+167 grows, the example with arbitrary bases, the trace inequality in (1.1), Propositions 2.1, 3.1 and 8.1 and Lemmas 4.1 and 5.1. These supporting statements are outside the comparison.

The general symmetric slicing conjecture remains open. The comparison excludes the historical discussion, the equivalence with the conjecture for all symmetric bodies and the elementary angle interpretation. No optimality is claimed for 0.006 or 1/500.

## How to verify

Install Lean through elan. With network access for the pinned dependencies, run the following command from this directory.

```sh
./scripts/check.sh
```

It checks the statement hashes, builds the solution, checks the axiom report and runs the standard Lean comparator. Success ends with `All seven comparisons passed.` and exit code zero. Only the separate comparison file has seven intentional open proof bodies. The proof library and solution import none of them.

Copyright (C) Dave Goel 2026–now. All rights reserved for the new Lean proofs and documentation. The adapted Prékopa–Leindler proof retains its original license. See [LICENSE](../LICENSE) and [NOTICE](../NOTICE).
