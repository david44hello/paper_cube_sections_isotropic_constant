# Reading the proof

Dave Goel

The seven declarations in [Main.lean](CubeSections/Main.lean) follow version 1 of [the paper](https://doi.org/10.5281/zenodo.25670512). The [claim map](CLAIM_MAP.tsv) links each numbered result to its declaration. The last main declaration includes both Theorem 1.7 and Corollary 6.1.

The comments above the compared theorems name the theorem-specific hypotheses. All seven use the shared section hypotheses given below. All other comments of the library, also those at the head of a file, are short descriptions. They do not always repeat each hypothesis. What is proved is the Lean statement below the comment.

## The section and its law

[Defs.lean](CubeSections/Defs.lean) defines a section by a k by N real matrix A with orthonormal rows, 1 ≤ k < N, and an isometry from Euclidean space of dimension n = N−k onto its kernel. In [Geometry.lean](CubeSections/Geometry.lean), `Section.exists_for_matrix` supplies such coordinates for every admissible matrix. All estimates hold in every choice of those coordinates. K is the inverse image of the cube under this isometry. It is compact and contains a neighborhood of zero, so its n-dimensional volume is positive and finite.

For the uniform law on K, symmetry makes the mean zero. [Covariance.lean](CubeSections/Covariance.lean) proves positive definiteness of the second moment matrix C and the identity between G and 2n log(1/(√12 L)). Here L = (det C / vol(K)²)^(1/(2n)). [Law.lean](CubeSections/Law.lean) gives D = N−3 E‖X‖² for the embedded point X. The diagonal entries ρᵢ of AᵀA are the squared column lengths. They sum to k, their maximum is m, and δ = ∑ ρᵢ².

## How the estimates fit together

**1.1.** [VolumeLower.lean](CubeSections/VolumeLower.lean) obtains the lower bounds of Proposition 2.1 by smoothing the normal projection and controlling the derivative of its log density at the origin. [TangentIntegral.lean](CubeSections/TangentIntegral.lean) proves Proposition 3.1 by integration on K with tangent fields. The mixed term has a plus sign. [Sign.lean](CubeSections/Sign.lean) uses the sharper energy estimate of Lemma 4.1 when m ≤ 0.006 and D < 0.4k. For D ≥ 0.4k the lower estimate on D follows directly. The trace inequality for log det now gives G > k/500 for m ≤ 0.006. [Sharpness.lean](CubeSections/Sharpness.lean) converts the gap to the exponential bound. [EqualWeights.lean](CubeSections/EqualWeights.lean) constructs the example from r ≥ 2 orthonormal bases in dimension k. Here m = 1/r and δ = k/r. With k = 1 and r tending to infinity through integers at least 167, Corollary 1.5 gives convergence of G to log(6/π)−3/5 and L to 1/√12.

**1.2–1.5.** Fix 0 < m₀ < 1/2 and m ≤ m₀. The constants in `Uniform` precede all dimensions and sections. The absolute remainder in each expansion is at most a constant depending only on m₀ times √m δ. [FieldProof.lean](CubeSections/FieldProof.lean) proves uniform field estimates for smooth odd or even coordinate functions qᵢ on [−1,1]. The derivative of (1−t²)qᵢ(t) has absolute value at most one, and in the even case the uniform mean of (1−t²)qᵢ(t) is zero. These estimates give the inertia expansion and the marginal estimate. [Endpoint.lean](CubeSections/Endpoint.lean) recovers the volume correction by integrating an estimate for the endpoint derivative. The `Compress` argument uses two Cauchy–Schwarz bounds for the normal correction. [SmallEigen.lean](CubeSections/SmallEigen.lean) and [Removal.lean](CubeSections/Removal.lean) control the low eigenvalues using a further section, a Gaussian entropy bound and coordinate deletion. [Results.lean](CubeSections/Results.lean) combines the determinant and volume terms. Their corrections, including the inertia term, add up to (−3/10 + 18/175 + 9/50)δ = −3δ/175. The bound in Proposition 8.1 also follows from these expansions.

**1.6.** The same range of m and m₀ gives the two-sided error in G/k of order δ/k. [Exceptional.lean](CubeSections/Exceptional.lean) obtains the explicit lower bound using Lemma 5.1 and the general lower volume estimate. After fixing any 0 < m₀ < 1/2 the strict consequence assumes m ≤ 1/4 and δ/k ≤ 2·10⁻⁶, with no requirement that m ≤ m₀. Likewise the identity in `Main.gap` holds for every section once any such m₀ is fixed.

**1.7 and 6.1.** Take 0 < m₀ < 1/2, m ≤ m₀ and s ≥ 0. At s = 0 the law is uniform on the section. For s > 0 the density on the full cube is proportional to exp(−‖Ax‖²/(2s)). The normalizing integral is finite and positive. Write M(g) for the uniform mean on [−1,1]. For each coordinate choose a smooth even pᵢ on that interval with M(pᵢ) = M(t²pᵢ) = 0. Let B be the maximum over i of the sum of two suprema on [−1,1], the absolute value of (1−t²)pᵢ(t) and the absolute value of the integral of pᵢ from −1 to t. These quantities are finite by continuity.

Set qᵢ = 9ρᵢ²/(8(1+3s)²). The difference between ∑ Eₛ pᵢ(Xᵢ) and ∑ qᵢ M(t⁴pᵢ) has absolute value at most C₁ B √m δ/(1+3s)^(5/2).

At s = 0, [MarginalZero.lean](CubeSections/MarginalZero.lean) applies the odd and even field bounds to weighted primitives of the tests. At each fixed s > 0, [Tilt.lean](CubeSections/Tilt.lean) adjoins q copies of the k coordinate directions scaled by √(3s/q), with q a positive integer, then divides all columns by √(1+3s). The original squared weights become ρᵢ/(1+3s) and the new ones are 3s/(q(1+3s)). The enlarged section therefore satisfies the same cutoff for all sufficiently large q. Extending the tests by zero preserves B. The zero-time estimate there gives exactly the desired quartic coefficient on the original coordinates. As q grows, the enlarged error scale tends to √m δ/(1+3s)^(5/2). The slicing formula in [TiltSlice.lean](CubeSections/TiltSlice.lean) and the Fourier estimates in [LocalCLT.lean](CubeSections/LocalCLT.lean) give convergence of each original test average to its tilted value. This passage keeps the zero-time constant.

[Densities.lean](CubeSections/Densities.lean) constructs densities relative to uniform probability on [−1,1], specifying each law by its integrals against continuous functions. Their approximants are

```text
1 + (5/4)(1−3 Eₛ Xᵢ²)(1−3t²) + qᵢ(t⁴−6t²/7+3/35).
```

The sum of the uniform means of the absolute errors is at most C₂ √m δ/(1+3s)^(5/2). Both constants depend only on m₀. [DensityCorollary.lean](CubeSections/DensityCorollary.lean) proves the estimate by projecting tests away from 1 and t² and approximating the sign of the residual.

## Geometric inequalities and dependencies

[Published.lean](CubeSections/Inputs/Published.lean) gives names to two propositions, so the intermediate arguments can state where each one is used. The library supplies both proofs.

* [BrascampLieb.lean](CubeSections/BrascampLieb.lean) proves `BL.geometric`, the rank-one geometric Brascamp–Lieb inequality with constant one for unit directions resolving the identity with positive weights and nonnegative measurable integrable factors. See Bennett, Carbery, Christ and Tao, Proposition 2.8, as cited in the paper. The proof uses monotone transport to the Gaussian, a determinant bound in an eigenbasis, change of variables and approximation with Fatou’s lemma.
* [Vaaler.lean](CubeSections/Vaaler.lean) proves `Vaaler.lower`, Vaaler’s 1979 lower bound vol(K) ≥ 2ⁿ for the stated sections. The proof replaces intervals by equal-mass Gaussians one coordinate at a time and takes the zero-smoothing limit.

Mathlib supplies finite-dimensional linear algebra, the spectral theorem, integration, the change-of-variables formula, Gaussian integrals, Fourier analysis and convergence theorems. [Prekopa.lean](CubeSections/Prekopa.lean) adapts the Euclidean Prékopa–Leindler proof from [HubbardCoexistence](https://github.com/david44hello/paper_doped-hubbard-magnetic-coexistence-hole-binding/commit/1092dd9b4a9f444401cdff071add54646691b6ec). See [NOTICE](../NOTICE).

## Verification

Run the command in [README.md](README.md). The toolchain and Mathlib are pinned at 4.37.1. [RegistrySolution.lean](RegistrySolution.lean) imports the proof library. [PrintAxioms.lean](PrintAxioms.lean) prints the types and axiom dependencies of all seven results. The only permitted axioms are `propext`, `Classical.choice` and `Quot.sound`. [RegistryChallenge.lean](RegistryChallenge.lean) imports Mathlib independently and contains the definitions and seven open statements for comparison. The solution has no open proof bodies. Comparator checks agreement with these Lean statements. Comparing the statements to the paper requires reading the definitions and the paper. The independent nanoda kernel can check the exported proof terms.

Copyright (C) Dave Goel 2026–now. All rights reserved for the new Lean proofs and documentation. The adapted Prékopa–Leindler proof retains its original license. See [LICENSE](../LICENSE) and [NOTICE](../NOTICE).
