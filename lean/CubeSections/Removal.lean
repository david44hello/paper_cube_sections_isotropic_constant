-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeSections.Analysis
@[expose] public section
noncomputable section

namespace CubeSections.Removal

open Real Finset MeasureTheory Set Matrix
open scoped RealInnerProductSpace Matrix NNReal ENNReal

/-!
# Small eigenvalue removal and coordinate deletion (§8)

This standalone module formalizes Subsection 8.4 ("Removal of the smallest eigenvalues")
and the resulting proofs of `prop:remove` and `th:det`:

1. **Entropy-to-determinant algebra `(eq:det-entropy)` → `(eq:det-missing)`**:
   cancellation of `2 log(|K'|/|K|) + d log(2πe/3)` against the normalized volume
   quantities `V_{K'}` and `V_K`, yielding `-log det(3 C_E) ≤ V_{K'} - V_K + d` and
   `0 ≤ ∑_{λ < 1/6} (3λ - 1 - log(3λ)) ≤ V_{K'} - V_K + d/2`.
2. **Counting and leverage perturbation bounds for coordinate deletions at threshold `0.02`**:
   `l ≤ 10^6 ∑ ρ_i^3 + 100 d` (and `l ≤ 100 d` when `m ≤ 0.01`),
   `∑ |ρ'_i - ρ_i| ≤ d + l`, `|∑ (ρ'_i)^2 - δ| ≤ 2(d + l)`,
   and `∑ (ρ'_i)^3 ≤ ∑ ρ_i^3 + 3(d + l)`.
3. **Concrete subspace removal & coordinate deletion geometry (`SubspaceGeometry`)**:
   - Normal weights `normalWeight (H ⊓ Eᗮ) i = normalWeight H i + projWeight E i` (`= ρ_i + τ_i`)
     and `∑_i τ_i = finrank ℝ E`.
   - Injectivity of coordinate deletion `delCoord` on `W` when `normalWeight W i₀ > 0`,
     preserving subspace dimension, decreasing codimension by `1`, mapping the cube section
     into the projected cube section, and monotonically decreasing remaining normal weights
     via the zero-insertion adjoint isometry `insCoord`.
   - Exact Gram matrix `I - v vᵀ`, Sylvester rank-one determinant `det(I - v vᵀ) = τ`,
     Haar volume Jacobian `|det(delCoordMap)| = √τ`, and single-step factor `1/√τ ≤ 10`
     for `τ ≥ 0.02`.
   - Full iterative deletion `exists_deleted_subspace`, orthonormal row-matrix realization
     (including the full-cube codimension-zero terminal case), and `(eq:det-deletion)`.
4. **Pure-Mathlib Gaussian entropy & Prékopa–Leindler fiber peak (`EntropyAndFiberPeak`)**:
   - Unconditional pure-Mathlib proof of `neg_log_prod_three_le_of_peak`
     (`-log(∏ 3 λ_r) ≤ 2 log M + d log(2πe/3)`).
   - Translated fiber peak `fiberVol_le_subVol` from `MidpointPrekopa` and Fubini
     disintegration over `H = E ⊕⊥ (H ⊓ Eᗮ)` proving `(eq:det-entropy)`
     (`det_entropy_subspace_of_prekopa`), yielding `prop_remove_of_prekopa` and
     `thm_det_of_prekopa`.
5. **Direct matrix-section bridge (`MatrixSectionBridge`)**:
   - One-call theorems `lowerTail_matrix`, `prop_remove_matrix`, and `thm_det_matrix`
     directly for `(A : Matrix (Fin k) (Fin N) ℝ, A * Aᵀ = 1, coord : ℝ^{N-k} ≃ₗᵢ ker A)`,
     constructing the small eigenspace `E ≤ ker A` internally from the spectral basis of
     `matSectionCov A coord`.
-/

/-! ## Normalized logarithmic volume and scalar eigenvalue loss -/

/-- Normalized logarithmic volume `V_K = 2 log(|K| / 2^n) - k log(6 / π)` from Proposition 2.1. -/
def volCorrection (vol : ℝ) (n k : ℕ) : ℝ :=
  2 * log (vol / (2 : ℝ) ^ n) - (k : ℝ) * log (6 / π)

/-- Scalar Taylor loss `3λ - 1 - log(3λ)` in `-log det(3C)`. -/
def eigLoss (lam : ℝ) : ℝ :=
  3 * lam - 1 - log (3 * lam)

theorem eigLoss_nonneg {lam : ℝ} (hpos : 0 < lam) : 0 ≤ eigLoss lam := by
  unfold eigLoss
  linarith [log_le_sub_one_of_pos (by positivity : 0 < 3 * lam)]

theorem log_six_div_pi_pos : 0 < log (6 / π) := by
  apply log_pos
  rw [one_lt_div pi_pos]
  linarith [pi_lt_four]

theorem log_two_pi_exp_div_three :
    log (2 * π * exp 1 / 3) = 2 * log 2 - log (6 / π) + 1 := by
  have hpi : 0 < π := pi_pos
  have he : 0 < exp 1 := exp_pos 1
  have h1 : 2 * π * exp 1 / 3 = 4 / (6 / π) * exp 1 := by
    field_simp
    ring
  rw [h1, log_mul (by positivity) he.ne', log_exp, log_div (by norm_num) (by positivity)]
  have h4 : log (4 : ℝ) = 2 * log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow]
    norm_num
  rw [h4]

/-- Exact logarithmic cancellation linking `(eq:det-entropy)` to `V_{K'} - V_K + d`. -/
theorem entropy_rhs_eq_volCorrection_diff {volK volK' : ℝ} {n k d : ℕ}
    (hK : 0 < volK) (hK' : 0 < volK') (hd : d ≤ n) :
    2 * log (volK' / volK) + (d : ℝ) * log (2 * π * exp 1 / 3) =
      volCorrection volK' (n - d) (k + d) - volCorrection volK n k + (d : ℝ) := by
  have h2n : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have h2nd : (0 : ℝ) < (2 : ℝ) ^ (n - d) := by positivity
  unfold volCorrection
  rw [log_two_pi_exp_div_three,
    log_div hK'.ne' hK.ne',
    log_div hK'.ne' h2nd.ne',
    log_div hK.ne' h2n.ne',
    log_pow, log_pow, Nat.cast_sub hd, Nat.cast_add]
  ring

/-- From `(eq:det-entropy)` (`-log det(3 C_E) ≤ 2 log(|K'|/|K|) + d log(2πe/3)`),
the negative log determinant on the small eigenspace `E` is bounded by `V_{K'} - V_K + d`. -/
theorem neg_log_det_small_le_volCorrection_diff {det3CE volK volK' : ℝ} {n k d : ℕ}
    (hK : 0 < volK) (hK' : 0 < volK') (hd : d ≤ n)
    (hentropy : -log det3CE ≤ 2 * log (volK' / volK) + (d : ℝ) * log (2 * π * exp 1 / 3)) :
    -log det3CE ≤
      volCorrection volK' (n - d) (k + d) - volCorrection volK n k + (d : ℝ) := by
  linarith [entropy_rhs_eq_volCorrection_diff (k := k) hK hK' hd]

/-- Exact trace-determinant decomposition on a finite set of positive eigenvalues. -/
theorem sum_eigLoss_eq {ι : Type*} (s : Finset ι) (lam : ι → ℝ)
    (hpos : ∀ i ∈ s, 0 < lam i) :
    ∑ i ∈ s, eigLoss (lam i) =
      -log (∏ i ∈ s, (3 * lam i)) + (3 * ∑ i ∈ s, lam i) - (s.card : ℝ) := by
  rw [log_prod (fun i hi => (mul_pos (by norm_num : (0 : ℝ) < 3) (hpos i hi)).ne'),
    Finset.mul_sum]
  have hcard : (s.card : ℝ) = ∑ _i ∈ s, (1 : ℝ) := by simp
  rw [hcard, ← sum_neg_distrib, ← sum_add_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  unfold eigLoss
  ring

/-- Equation `(eq:det-missing)`: for eigenvalues `< 1/6` (or `≤ 1/6`),
`0 ≤ ∑ (3λ - 1 - log(3λ)) ≤ V_{K'} - V_K + d / 2`. -/
theorem det_missing_bounds {ι : Type*} (s : Finset ι) (lam : ι → ℝ)
    {volK volK' : ℝ} {n k : ℕ}
    (hpos : ∀ i ∈ s, 0 < lam i) (hsmall : ∀ i ∈ s, lam i ≤ 1 / 6)
    (hK : 0 < volK) (hK' : 0 < volK') (hd : s.card ≤ n)
    (hentropy : -log (∏ i ∈ s, (3 * lam i)) ≤
      2 * log (volK' / volK) + (s.card : ℝ) * log (2 * π * exp 1 / 3)) :
    0 ≤ ∑ i ∈ s, eigLoss (lam i) ∧
      ∑ i ∈ s, eigLoss (lam i) ≤
        volCorrection volK' (n - s.card) (k + s.card) - volCorrection volK n k +
          (s.card : ℝ) / 2 := by
  refine ⟨sum_nonneg fun i hi => eigLoss_nonneg (hpos i hi), ?_⟩
  have hdet := neg_log_det_small_le_volCorrection_diff (k := k) hK hK' hd hentropy
  have htr : 3 * ∑ i ∈ s, lam i ≤ (s.card : ℝ) / 2 := by
    rw [Finset.mul_sum]
    calc
      ∑ i ∈ s, 3 * lam i ≤ ∑ _i ∈ s, (1 / 2 : ℝ) :=
        sum_le_sum fun i hi => by linarith [hsmall i hi]
      _ = (s.card : ℝ) / 2 := by simp; ring
  rw [sum_eigLoss_eq s lam hpos]
  linarith

/-! ## Deletion count and normal-weight perturbation bounds -/

/-- Each deleted index has `ρ_i + τ_i > 0.02`, hence either `ρ_i > 0.01` or `τ_i > 0.01`,
giving `1 ≤ 10^6 ρ_i^3 + 100 τ_i`. -/
theorem one_le_cube_add_tau {ρ τ : ℝ} (hρ : 0 ≤ ρ) (hτ : 0 ≤ τ)
    (hsum : (0.02 : ℝ) < ρ + τ) :
    (1 : ℝ) ≤ (10 : ℝ) ^ 6 * ρ ^ 3 + 100 * τ := by
  by_cases h1 : (0.01 : ℝ) < ρ
  · have hcube : (0.01 : ℝ) ^ 3 < ρ ^ 3 := pow_lt_pow_left₀ h1 (by norm_num) (by norm_num)
    have hmul : (1 : ℝ) < (10 : ℝ) ^ 6 * ρ ^ 3 := by nlinarith
    nlinarith
  · have h2 : (0.01 : ℝ) < τ := by linarith
    have hcube_nonneg : 0 ≤ ρ ^ 3 := pow_nonneg hρ 3
    nlinarith

/-- Line 1148: `l ≤ 10^6 ∑ ρ_i^3 + 100 d` for any set `D` of deleted coordinates
whose initial weights `ρ_i + τ_i` exceed `0.02`. -/
theorem deletion_card_le {ι : Type*} [DecidableEq ι] (u D : Finset ι)
    (ρ τ : ι → ℝ) {d : ℝ}
    (hD : D ⊆ u)
    (hρ : ∀ i ∈ u, 0 ≤ ρ i) (hτ : ∀ i ∈ u, 0 ≤ τ i)
    (hsum_τ : ∑ i ∈ u, τ i = d)
    (hbad : ∀ i ∈ D, (0.02 : ℝ) < ρ i + τ i) :
    (D.card : ℝ) ≤ (10 : ℝ) ^ 6 * (∑ i ∈ u, ρ i ^ 3) + 100 * d := by
  calc
    (D.card : ℝ) = ∑ _i ∈ D, (1 : ℝ) := by simp
    _ ≤ ∑ i ∈ D, ((10 : ℝ) ^ 6 * ρ i ^ 3 + 100 * τ i) :=
      sum_le_sum fun i hi =>
        one_le_cube_add_tau (hρ i (hD hi)) (hτ i (hD hi)) (hbad i hi)
    _ ≤ ∑ i ∈ u, ((10 : ℝ) ^ 6 * ρ i ^ 3 + 100 * τ i) :=
      sum_le_sum_of_subset_of_nonneg hD fun i hi _ => by
        have h1 : 0 ≤ ρ i ^ 3 := pow_nonneg (hρ i hi) 3
        have h2 : 0 ≤ τ i := hτ i hi
        positivity
    _ = (10 : ℝ) ^ 6 * (∑ i ∈ u, ρ i ^ 3) + 100 * d := by
      rw [sum_add_distrib, ← mul_sum, ← mul_sum, hsum_τ]

/-- Line 1151: when `m ≤ 0.01`, only the second count is needed: `l ≤ 100 d`. -/
theorem deletion_card_le_of_small_m {ι : Type*} [DecidableEq ι] (u D : Finset ι)
    (ρ τ : ι → ℝ) {d : ℝ}
    (hD : D ⊆ u)
    (hρ_hi : ∀ i ∈ u, ρ i ≤ (0.01 : ℝ)) (hτ : ∀ i ∈ u, 0 ≤ τ i)
    (hsum_τ : ∑ i ∈ u, τ i = d)
    (hbad : ∀ i ∈ D, (0.02 : ℝ) < ρ i + τ i) :
    (D.card : ℝ) ≤ 100 * d := by
  calc
    (D.card : ℝ) = ∑ _i ∈ D, (1 : ℝ) := by simp
    _ ≤ ∑ i ∈ D, (100 * τ i) := by
      refine sum_le_sum fun i hi => ?_
      have h1 := hρ_hi i (hD hi)
      have h2 := hbad i hi
      linarith
    _ ≤ ∑ i ∈ u, (100 * τ i) :=
      sum_le_sum_of_subset_of_nonneg hD fun i hi _ =>
        mul_nonneg (by norm_num) (hτ i hi)
    _ = 100 * d := by rw [← mul_sum, hsum_τ]

/-- Line 1152: `∑ |ρ'_i - ρ_i| ≤ d + l` by comparing `ρ'_i ≤ ρ_i + τ_i` and using that
`l` deletions reduce the total weight sum from `k + d` to `k + d - l`. -/
theorem sum_abs_weight_diff_le {ι : Type*} (u : Finset ι) (ρ τ ρ' : ι → ℝ) {k d l : ℝ}
    (hτ : ∀ i ∈ u, 0 ≤ τ i)
    (hle : ∀ i ∈ u, ρ' i ≤ ρ i + τ i)
    (hsum_ρ : ∑ i ∈ u, ρ i = k)
    (hsum_τ : ∑ i ∈ u, τ i = d)
    (hsum_ρ' : ∑ i ∈ u, ρ' i = k + d - l) :
    ∑ i ∈ u, |ρ' i - ρ i| ≤ d + l := by
  calc
    ∑ i ∈ u, |ρ' i - ρ i|
        ≤ ∑ i ∈ u, (|(ρ i + τ i) - ρ' i| + |τ i|) := by
          refine sum_le_sum fun i _ => ?_
          have htri := abs_sub_le (ρ' i) (ρ i + τ i) (ρ i)
          rw [abs_sub_comm (ρ' i) (ρ i + τ i), add_sub_cancel_left] at htri
          exact htri
    _ = ∑ i ∈ u, ((ρ i + τ i - ρ' i) + τ i) := by
          refine sum_congr rfl fun i hi => ?_
          rw [abs_of_nonneg (sub_nonneg.mpr (hle i hi)), abs_of_nonneg (hτ i hi)]
    _ = (∑ i ∈ u, ρ i) + (∑ i ∈ u, τ i) - (∑ i ∈ u, ρ' i) + (∑ i ∈ u, τ i) := by
          rw [sum_add_distrib, sum_sub_distrib, sum_add_distrib]
    _ = d + l := by
          rw [hsum_ρ, hsum_τ, hsum_ρ']
          ring

/-- Line 1156 (first estimate): `|∑ (ρ'_i)^2 - δ| ≤ 2 (d + l)` since weights lie in `[0, 1]`. -/
theorem abs_sum_sq_diff_le {ι : Type*} (u : Finset ι) (ρ ρ' : ι → ℝ)
    (hρ0 : ∀ i ∈ u, 0 ≤ ρ i) (hρ1 : ∀ i ∈ u, ρ i ≤ 1)
    (hρ'0 : ∀ i ∈ u, 0 ≤ ρ' i) (hρ'1 : ∀ i ∈ u, ρ' i ≤ 1) :
    |(∑ i ∈ u, ρ' i ^ 2) - (∑ i ∈ u, ρ i ^ 2)| ≤ 2 * ∑ i ∈ u, |ρ' i - ρ i| := by
  rw [← sum_sub_distrib, mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi => ?_)
  have hfac : ρ' i ^ 2 - ρ i ^ 2 = (ρ' i - ρ i) * (ρ' i + ρ i) := by ring
  rw [hfac, abs_mul, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  rw [abs_of_nonneg (add_nonneg (hρ'0 i hi) (hρ0 i hi))]
  linarith [hρ1 i hi, hρ'1 i hi]

/-- Line 1157 (second estimate): `∑ (ρ'_i)^3 ≤ ∑ ρ_i^3 + 3 ∑ |ρ'_i - ρ_i|` for weights in `[0, 1]`. -/
theorem sum_cube_le_add_three_diff {ι : Type*} (u : Finset ι) (ρ ρ' : ι → ℝ)
    (hρ0 : ∀ i ∈ u, 0 ≤ ρ i) (hρ1 : ∀ i ∈ u, ρ i ≤ 1)
    (hρ'0 : ∀ i ∈ u, 0 ≤ ρ' i) (hρ'1 : ∀ i ∈ u, ρ' i ≤ 1) :
    ∑ i ∈ u, ρ' i ^ 3 ≤ (∑ i ∈ u, ρ i ^ 3) + 3 * ∑ i ∈ u, |ρ' i - ρ i| := by
  have hdiff :
      |(∑ i ∈ u, ρ' i ^ 3) - (∑ i ∈ u, ρ i ^ 3)| ≤ 3 * ∑ i ∈ u, |ρ' i - ρ i| := by
    rw [← sum_sub_distrib, mul_sum]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi => ?_)
    have hfac : ρ' i ^ 3 - ρ i ^ 3 =
        (ρ' i - ρ i) * (ρ' i ^ 2 + ρ' i * ρ i + ρ i ^ 2) := by ring
    rw [hfac, abs_mul, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    have ha0 := hρ'0 i hi
    have ha1 := hρ'1 i hi
    have hb0 := hρ0 i hi
    have hb1 := hρ1 i hi
    have hnn : 0 ≤ ρ' i ^ 2 + ρ' i * ρ i + ρ i ^ 2 := by positivity
    rw [abs_of_nonneg hnn]
    nlinarith
  linarith [(abs_le.mp hdiff).2]

/-! ## Volume cost of deletions and `(eq:det-deletion)` -/

/-- Each coordinate deleted at threshold `τ > 0.02` has inverse Jacobian `1 / √τ ≤ 10`. -/
theorem inv_sqrt_le_ten {τ : ℝ} (hτ : (0.02 : ℝ) ≤ τ) : 1 / √τ ≤ 10 := by
  have hpos : 0 < τ := by linarith
  have hsqrt_pos : 0 < √τ := Real.sqrt_pos.mpr hpos
  rw [div_le_iff₀ hsqrt_pos]
  have h1 : (1 : ℝ) ≤ 100 * τ := by linarith
  have h2 : (1 : ℝ) ≤ √(100 * τ) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt h1
  have h100 : √(100 * τ) = 10 * √τ := by
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 100),
      show (100 : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  linarith

/-- If `vol₀ ≤ 10^l * vol_l` across `l` deletions (with subspace dimension `n'` fixed and
codimension decreasing from `k₀` to `k₀ - l`), then
`V(vol₀, n', k₀) ≤ V(vol_l, n', k₀ - l) + l * (2 log 10 - log(6/π))`,
and in particular `≤ V(vol_l, n', k₀ - l) + 2 l log 10`. -/
theorem volCorrection_le_of_deletions {vol₀ vol_l : ℝ} {n' k₀ l : ℕ}
    (h0 : 0 < vol₀) (hl_le : l ≤ k₀)
    (hvol : vol₀ ≤ (10 : ℝ) ^ l * vol_l) :
    volCorrection vol₀ n' k₀ ≤
      volCorrection vol_l n' (k₀ - l) + (l : ℝ) * (2 * log 10 - log (6 / π)) := by
  have h10l : (0 : ℝ) < (10 : ℝ) ^ l := by positivity
  have hvl : 0 < vol_l := by
    by_contra! h
    have : (10 : ℝ) ^ l * vol_l ≤ 0 := mul_nonpos_of_nonneg_of_nonpos h10l.le h
    linarith
  have h2n : (0 : ℝ) < (2 : ℝ) ^ n' := by positivity
  have hdiv : vol₀ / (2 : ℝ) ^ n' ≤ (10 : ℝ) ^ l * (vol_l / (2 : ℝ) ^ n') := by
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right hvol h2n.le
  have hlog := Real.log_le_log (div_pos h0 h2n) hdiv
  rw [log_mul h10l.ne' (div_pos hvl h2n).ne', log_pow] at hlog
  unfold volCorrection
  rw [Nat.cast_sub hl_le]
  linarith

/-- Full cube case (final codimension zero): when `vol_l = 2^{n'}`, `volCorrection = 0`. -/
theorem volCorrection_full_cube (n' : ℕ) :
    volCorrection ((2 : ℝ) ^ n') n' 0 = 0 := by
  unfold volCorrection
  rw [div_self (by positivity : ((2 : ℝ) ^ n') ≠ 0), log_one]
  ring

/-- Equation `(eq:det-deletion)` in quantitative form before substituting `d ≤ C_d m δ`:
combining `vol₀ ≤ 10^l vol_l`, the upper volume estimate
`V(vol_l) ≤ -0.3 ∑ (ρ'_i)^2 + C₀ ∑ (ρ'_i)^3` (which also holds with equality `0 ≤ 0` at
codimension `0`), and the weight perturbation bounds. -/
theorem det_deletion_step {ι : Type*} (u : Finset ι) (ρ τ ρ' : ι → ℝ)
    {volK' vol_l C₀ : ℝ} {n' k d l : ℕ}
    (hC₀ : 0 ≤ C₀)
    (hρ0 : ∀ i ∈ u, 0 ≤ ρ i) (hρ1 : ∀ i ∈ u, ρ i ≤ 1)
    (hτ0 : ∀ i ∈ u, 0 ≤ τ i)
    (hρ'0 : ∀ i ∈ u, 0 ≤ ρ' i) (hρ'1 : ∀ i ∈ u, ρ' i ≤ 1)
    (hle : ∀ i ∈ u, ρ' i ≤ ρ i + τ i)
    (hsum_ρ : ∑ i ∈ u, ρ i = (k : ℝ))
    (hsum_τ : ∑ i ∈ u, τ i = (d : ℝ))
    (hsum_ρ' : ∑ i ∈ u, ρ' i = (k : ℝ) + (d : ℝ) - (l : ℝ))
    (hK' : 0 < volK') (hl_le : l ≤ k + d)
    (hvol_del : volK' ≤ (10 : ℝ) ^ l * vol_l)
    (hvol_upper : volCorrection vol_l n' (k + d - l) ≤
      -(0.3 : ℝ) * (∑ i ∈ u, ρ' i ^ 2) + C₀ * (∑ i ∈ u, ρ' i ^ 3)) :
    volCorrection volK' n' (k + d) ≤
      -(0.3 : ℝ) * (∑ i ∈ u, ρ i ^ 2) + C₀ * (∑ i ∈ u, ρ i ^ 3) +
        ((0.6 : ℝ) + 3 * C₀) * ((d : ℝ) + (l : ℝ)) +
        (l : ℝ) * (2 * log 10 - log (6 / π)) := by
  have hdiff := sum_abs_weight_diff_le u ρ τ ρ' hτ0 hle hsum_ρ hsum_τ hsum_ρ'
  have hsq := abs_sum_sq_diff_le u ρ ρ' hρ0 hρ1 hρ'0 hρ'1
  have hsq_lo : (∑ i ∈ u, ρ i ^ 2) - 2 * ((d : ℝ) + (l : ℝ)) ≤ ∑ i ∈ u, ρ' i ^ 2 := by
    linarith [(abs_le.mp hsq).1, hdiff]
  have hcube : ∑ i ∈ u, ρ' i ^ 3 ≤ (∑ i ∈ u, ρ i ^ 3) + 3 * ((d : ℝ) + (l : ℝ)) := by
    linarith [sum_cube_le_add_three_diff u ρ ρ' hρ0 hρ1 hρ'0 hρ'1, hdiff]
  have hdel := volCorrection_le_of_deletions (n' := n') hK' hl_le hvol_del
  have hmulC : C₀ * (∑ i ∈ u, ρ' i ^ 3) ≤
      C₀ * ((∑ i ∈ u, ρ i ^ 3) + 3 * ((d : ℝ) + (l : ℝ))) :=
    mul_le_mul_of_nonneg_left hcube hC₀
  linarith

/-- Explicit constant in `(eq:det-deletion)`: `V_{K'} ≤ -0.3 δ + delConst C₀ C_d * m * δ`. -/
def delConst (C₀ C_d : ℝ) : ℝ :=
  C₀ + ((0.6 : ℝ) + 3 * C₀) * (C_d + (10 : ℝ) ^ 6 + 100 * C_d) +
    2 * log 10 * ((10 : ℝ) ^ 6 + 100 * C_d)

theorem delConst_nonneg {C₀ C_d : ℝ} (hC₀ : 0 ≤ C₀) (hCd : 0 ≤ C_d) :
    0 ≤ delConst C₀ C_d := by
  unfold delConst
  have hlog10 : 0 < log 10 := log_pos (by norm_num)
  positivity

/-- Equation `(eq:det-deletion)`: `V_{K'} ≤ -0.30 δ + O(m δ)`. -/
theorem det_deletion_bound {ι : Type*} [DecidableEq ι] (u D : Finset ι)
    (ρ τ ρ' : ι → ℝ) {volK' vol_l m δ C₀ C_d : ℝ} {n' k d : ℕ}
    (hD : D ⊆ u)
    (hC₀ : 0 ≤ C₀)
    (hρ0 : ∀ i ∈ u, 0 ≤ ρ i) (hρm : ∀ i ∈ u, ρ i ≤ m) (hm1 : m ≤ 1)
    (hδ : ∑ i ∈ u, ρ i ^ 2 = δ)
    (hτ0 : ∀ i ∈ u, 0 ≤ τ i)
    (hρ'0 : ∀ i ∈ u, 0 ≤ ρ' i) (hρ'1 : ∀ i ∈ u, ρ' i ≤ 1)
    (hle : ∀ i ∈ u, ρ' i ≤ ρ i + τ i)
    (hbad : ∀ i ∈ D, (0.02 : ℝ) < ρ i + τ i)
    (hsum_ρ : ∑ i ∈ u, ρ i = (k : ℝ))
    (hsum_τ : ∑ i ∈ u, τ i = (d : ℝ))
    (hsum_ρ' : ∑ i ∈ u, ρ' i = (k : ℝ) + (d : ℝ) - (D.card : ℝ))
    (hK' : 0 < volK') (hl_le : D.card ≤ k + d)
    (hvol_del : volK' ≤ (10 : ℝ) ^ D.card * vol_l)
    (hvol_upper : volCorrection vol_l n' (k + d - D.card) ≤
      -(0.3 : ℝ) * (∑ i ∈ u, ρ' i ^ 2) + C₀ * (∑ i ∈ u, ρ' i ^ 3))
    (hd_bound : (d : ℝ) ≤ C_d * (m * δ)) :
    volCorrection volK' n' (k + d) ≤ -(0.3 : ℝ) * δ + delConst C₀ C_d * (m * δ) := by
  have hρ1 : ∀ i ∈ u, ρ i ≤ 1 := fun i hi => (hρm i hi).trans hm1
  have hcube_ρ : ∑ i ∈ u, ρ i ^ 3 ≤ m * δ := by
    rw [← hδ, mul_sum]
    refine sum_le_sum fun i hi => ?_
    rw [pow_succ', sq]
    exact mul_le_mul_of_nonneg_right (hρm i hi) (mul_self_nonneg _)
  have hl_card : (D.card : ℝ) ≤ ((10 : ℝ) ^ 6 + 100 * C_d) * (m * δ) := by
    have h1 := deletion_card_le u D ρ τ hD hρ0 hτ0 hsum_τ hbad
    linarith
  have hstep := det_deletion_step u ρ τ ρ' hC₀ hρ0 hρ1 hτ0 hρ'0 hρ'1 hle
    hsum_ρ hsum_τ hsum_ρ' hK' hl_le hvol_del hvol_upper
  rw [hδ] at hstep
  have hlog6pi : 0 < log (6 / π) := log_six_div_pi_pos
  have hl_nn : (0 : ℝ) ≤ (D.card : ℝ) := Nat.cast_nonneg _
  have hlog_drop :
      (D.card : ℝ) * (2 * log 10 - log (6 / π)) ≤ 2 * log 10 * (D.card : ℝ) := by
    nlinarith
  have hlog10 : 0 ≤ 2 * log 10 := by
    have : 0 < log 10 := log_pos (by norm_num)
    linarith
  have hcoeff1 : 0 ≤ (0.6 : ℝ) + 3 * C₀ := by positivity
  have hterm1 : C₀ * (∑ i ∈ u, ρ i ^ 3) ≤ C₀ * (m * δ) :=
    mul_le_mul_of_nonneg_left hcube_ρ hC₀
  have hterm2 :
      ((0.6 : ℝ) + 3 * C₀) * ((d : ℝ) + (D.card : ℝ)) ≤
        ((0.6 : ℝ) + 3 * C₀) * (C_d + (10 : ℝ) ^ 6 + 100 * C_d) * (m * δ) := by
    have hdl : (d : ℝ) + (D.card : ℝ) ≤ (C_d + (10 : ℝ) ^ 6 + 100 * C_d) * (m * δ) := by
      linarith
    calc
      ((0.6 : ℝ) + 3 * C₀) * ((d : ℝ) + (D.card : ℝ))
          ≤ ((0.6 : ℝ) + 3 * C₀) * ((C_d + (10 : ℝ) ^ 6 + 100 * C_d) * (m * δ)) :=
        mul_le_mul_of_nonneg_left hdl hcoeff1
      _ = _ := by ring
  have hterm3 :
      2 * log 10 * (D.card : ℝ) ≤
        2 * log 10 * ((10 : ℝ) ^ 6 + 100 * C_d) * (m * δ) := by
    calc
      2 * log 10 * (D.card : ℝ)
          ≤ 2 * log 10 * (((10 : ℝ) ^ 6 + 100 * C_d) * (m * δ)) :=
        mul_le_mul_of_nonneg_left hl_card hlog10
      _ = _ := by ring
  unfold delConst
  linarith

/-! ## Proofs of `Proposition prop:remove` and `Theorem th:det` -/

/-- Spectral partition of `-log(∏ 3 λ_i)` into the trace term `∑ (1 - 3 λ_i)`,
the small-eigenvalue loss `λ_i < 1/6`, and the remaining Taylor error `R` (`λ_i ≥ 1/6`). -/
theorem neg_log_prod_split {ι : Type*} (s : Finset ι) (lam : ι → ℝ)
    (hpos : ∀ i ∈ s, 0 < lam i) :
    -log (∏ i ∈ s, (3 * lam i)) =
      (∑ i ∈ s, (1 - 3 * lam i)) +
      (∑ i ∈ s.filter (fun i => lam i < 1 / 6), eigLoss (lam i)) +
      (∑ i ∈ s.filter (fun i => 1 / 6 ≤ lam i), eigLoss (lam i)) := by
  rw [log_prod (fun i hi => (mul_pos (by norm_num : (0 : ℝ) < 3) (hpos i hi)).ne')]
  have hpart := s.sum_filter_add_sum_filter_not (fun i => lam i < 1 / 6)
    (fun i => eigLoss (lam i))
  have hnot : s.filter (fun i => ¬lam i < 1 / 6) = s.filter (fun i => 1 / 6 ≤ lam i) := by
    ext i
    simp [not_lt]
  rw [hnot] at hpart
  rw [add_assoc, hpart, ← sum_neg_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  unfold eigLoss
  ring

/-- Proof of `Proposition prop:remove`:
the term `V_K` in `G(K) = 2 log(|K|/2^n) - log det_H(3C)` cancels against `-V_K` in
`(eq:det-missing)`, leaving `G(K) ≤ k log(6/π) + D - k + O_{m₀}(δ)`. -/
theorem prop_remove_of_deletion {ι : Type*} (s : Finset ι) (lam : ι → ℝ)
    {volK volK' D_inertia m m₀ δ C_del C_d C_R : ℝ} {n k : ℕ}
    (hpos : ∀ i ∈ s, 0 < lam i)
    (htrace : ∑ i ∈ s, (1 - 3 * lam i) = D_inertia - (k : ℝ))
    (hK : 0 < volK) (hK' : 0 < volK')
    (hd_le_n : (s.filter (fun i => lam i < 1 / 6)).card ≤ n)
    (hentropy : -log (∏ i ∈ s.filter (fun i => lam i < 1 / 6), (3 * lam i)) ≤
      2 * log (volK' / volK) +
        ((s.filter (fun i => lam i < 1 / 6)).card : ℝ) * log (2 * π * exp 1 / 3))
    (hdel : volCorrection volK' (n - (s.filter (fun i => lam i < 1 / 6)).card)
        (k + (s.filter (fun i => lam i < 1 / 6)).card) ≤
      -(0.3 : ℝ) * δ + C_del * (m * δ))
    (hd_bound : ((s.filter (fun i => lam i < 1 / 6)).card : ℝ) ≤ C_d * (m * δ))
    (hR : ∑ i ∈ s.filter (fun i => 1 / 6 ≤ lam i), eigLoss (lam i) ≤ C_R * δ)
    (hm : m ≤ m₀) (hδ : 0 ≤ δ) (hCdel : 0 ≤ C_del) (hCd : 0 ≤ C_d) :
    2 * log (volK / (2 : ℝ) ^ n) - log (∏ i ∈ s, (3 * lam i)) ≤
      (k : ℝ) * log (6 / π) + D_inertia - (k : ℝ) +
        ((C_del + C_d / 2) * m₀ + C_R) * δ := by
  let small := s.filter (fun i => lam i < 1 / 6)
  have hmiss := (det_missing_bounds (k := k) small lam
    (fun i hi => hpos i (mem_filter.mp hi).1)
    (fun i hi => (mem_filter.mp hi).2.le)
    hK hK' hd_le_n hentropy).2
  have hsplit := neg_log_prod_split s lam hpos
  have hVK : 2 * log (volK / (2 : ℝ) ^ n) = volCorrection volK n k + (k : ℝ) * log (6 / π) := by
    unfold volCorrection
    ring
  have hmδ : (C_del + C_d / 2) * (m * δ) ≤ (C_del + C_d / 2) * m₀ * δ := by
    have hc : 0 ≤ C_del + C_d / 2 := by positivity
    calc
      (C_del + C_d / 2) * (m * δ) = ((C_del + C_d / 2) * m) * δ := by ring
      _ ≤ ((C_del + C_d / 2) * m₀) * δ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm hc) hδ
      _ = _ := by ring
  linarith

/-- Lower-tail bound in the exact `SpectralEstimates.lowerTail` form used by `Determinant.lean`:
`-log(∏_{λ < 1/6} 3λ) ≤ (C_del + C_vol) * (√m * δ) + d`. -/
theorem lowerTail_of_deletion_and_volume {det3CE volK volK' m δ C_del C_vol : ℝ} {n k d : ℕ}
    (hm0 : 0 ≤ m) (hm1 : m ≤ 1) (hδ : 0 ≤ δ) (hCdel : 0 ≤ C_del)
    (hK : 0 < volK) (hK' : 0 < volK') (hd : d ≤ n)
    (hentropy : -log det3CE ≤ 2 * log (volK' / volK) + (d : ℝ) * log (2 * π * exp 1 / 3))
    (hdel : volCorrection volK' (n - d) (k + d) ≤ -(0.3 : ℝ) * δ + C_del * (m * δ))
    (hvol : |volCorrection volK n k - (-(0.3 : ℝ) * δ)| ≤ C_vol * (√m * δ)) :
    -log det3CE ≤ (C_del + C_vol) * (√m * δ) + (d : ℝ) := by
  have h1 := neg_log_det_small_le_volCorrection_diff (k := k) hK hK' hd hentropy
  have hm_sqrt : m ≤ √m := Real.le_sqrt_of_sq_le (by nlinarith)
  have hmδ : C_del * (m * δ) ≤ C_del * (√m * δ) := by
    calc
      C_del * (m * δ) = C_del * δ * m := by ring
      _ ≤ C_del * δ * √m := mul_le_mul_of_nonneg_left hm_sqrt (mul_nonneg hCdel hδ)
      _ = C_del * (√m * δ) := by ring
  linarith [(abs_le.mp hvol).1]

/-- Proof of `Theorem th:det`: combining `th:volume`,
`(eq:det-deletion)`, `(eq:det-missing)` and `(eq:det-rem)`. -/
theorem thm_det_of_deletion {ι : Type*} (s : Finset ι) (lam : ι → ℝ)
    {volK volK' D_inertia m δ C_del C_vol C_d C_rem : ℝ} {n k : ℕ}
    (hpos : ∀ i ∈ s, 0 < lam i)
    (htrace : ∑ i ∈ s, (1 - 3 * lam i) = D_inertia - (k : ℝ))
    (hm0 : 0 ≤ m) (hm1 : m ≤ 1) (hδ : 0 ≤ δ)
    (hCdel : 0 ≤ C_del) (hCd : 0 ≤ C_d)
    (hK : 0 < volK) (hK' : 0 < volK')
    (hd_le_n : (s.filter (fun i => lam i < 1 / 6)).card ≤ n)
    (hentropy : -log (∏ i ∈ s.filter (fun i => lam i < 1 / 6), (3 * lam i)) ≤
      2 * log (volK' / volK) +
        ((s.filter (fun i => lam i < 1 / 6)).card : ℝ) * log (2 * π * exp 1 / 3))
    (hdel : volCorrection volK' (n - (s.filter (fun i => lam i < 1 / 6)).card)
        (k + (s.filter (fun i => lam i < 1 / 6)).card) ≤
      -(0.3 : ℝ) * δ + C_del * (m * δ))
    (hvol : |volCorrection volK n k - (-(0.3 : ℝ) * δ)| ≤ C_vol * (√m * δ))
    (hd_bound : ((s.filter (fun i => lam i < 1 / 6)).card : ℝ) ≤ C_d * (m * δ))
    (hrem : |(∑ i ∈ s.filter (fun i => 1 / 6 ≤ lam i), eigLoss (lam i)) - (0.18 : ℝ) * δ| ≤
      C_rem * (√m * δ)) :
    |-log (∏ i ∈ s, (3 * lam i)) - (D_inertia - (k : ℝ) + (0.18 : ℝ) * δ)| ≤
      (C_del + C_vol + C_d / 2 + C_rem) * (√m * δ) := by
  let small := s.filter (fun i => lam i < 1 / 6)
  have hmiss := det_missing_bounds (k := k) small lam
    (fun i hi => hpos i (mem_filter.mp hi).1)
    (fun i hi => (mem_filter.mp hi).2.le)
    hK hK' hd_le_n hentropy
  have hsplit := neg_log_prod_split s lam hpos
  have hm_sqrt : m ≤ √m := Real.le_sqrt_of_sq_le (by nlinarith)
  have hmδ : (C_del + C_d / 2) * (m * δ) ≤ (C_del + C_d / 2) * (√m * δ) := by
    have hc : 0 ≤ C_del + C_d / 2 := by positivity
    calc
      (C_del + C_d / 2) * (m * δ) = (C_del + C_d / 2) * δ * m := by ring
      _ ≤ (C_del + C_d / 2) * δ * √m := mul_le_mul_of_nonneg_left hm_sqrt (mul_nonneg hc hδ)
      _ = (C_del + C_d / 2) * (√m * δ) := by ring
  have hsmall_abs :
      |∑ i ∈ small, eigLoss (lam i)| ≤ (C_del + C_vol + C_d / 2) * (√m * δ) := by
    rw [abs_of_nonneg hmiss.1]
    linarith [hmiss.2, (abs_le.mp hvol).1]
  rw [hsplit, htrace]
  have htarget :
      D_inertia - (k : ℝ) + (∑ i ∈ small, eigLoss (lam i)) +
        (∑ i ∈ s.filter (fun i => 1 / 6 ≤ lam i), eigLoss (lam i)) -
        (D_inertia - (k : ℝ) + (0.18 : ℝ) * δ) =
      (∑ i ∈ small, eigLoss (lam i)) +
        ((∑ i ∈ s.filter (fun i => 1 / 6 ≤ lam i), eigLoss (lam i)) - (0.18 : ℝ) * δ) := by
    ring
  rw [htarget]
  refine (abs_add_le _ _).trans ?_
  linarith

/-! ## Subspace projection weights and coordinate deletion geometry -/

section SubspaceGeometry

/-- The unit cube `[-1, 1]^I` in the coordinate space `EuclideanSpace ℝ I`. -/
def cubeOn {N : ℕ} (I : Finset (Fin N)) : Set (EuclideanSpace ℝ I) :=
  {x | ∀ j : I, |x j| ≤ 1}

/-- Squared norm of the orthogonal projection of coordinate basis vector `e_i` onto `U`,
extended by `0` for deleted coordinates `i ∉ I`. -/
def projWeight {N : ℕ} {I : Finset (Fin N)} (U : Submodule ℝ (EuclideanSpace ℝ I))
    (i : Fin N) : ℝ :=
  if hi : i ∈ I then ‖U.starProjection (EuclideanSpace.single ⟨i, hi⟩ (1 : ℝ))‖ ^ 2
  else 0

/-- Normal projection weight of coordinate `i` for a subspace `W ≤ ℝ^I`, extended by `0`
outside `I`. -/
def normalWeight {N : ℕ} {I : Finset (Fin N)} (W : Submodule ℝ (EuclideanSpace ℝ I))
    (i : Fin N) : ℝ :=
  projWeight Wᗮ i

theorem projWeight_of_notMem {N : ℕ} {I : Finset (Fin N)}
    (U : Submodule ℝ (EuclideanSpace ℝ I)) {i : Fin N} (hi : i ∉ I) :
    projWeight U i = 0 := by
  simp [projWeight, hi]

theorem projWeight_nonneg {N : ℕ} {I : Finset (Fin N)}
    (U : Submodule ℝ (EuclideanSpace ℝ I)) (i : Fin N) :
    0 ≤ projWeight U i := by
  unfold projWeight
  split_ifs
  · exact sq_nonneg _
  · exact le_rfl

theorem normalWeight_nonneg {N : ℕ} {I : Finset (Fin N)}
    (W : Submodule ℝ (EuclideanSpace ℝ I)) (i : Fin N) :
    0 ≤ normalWeight W i :=
  projWeight_nonneg Wᗮ i

theorem projWeight_le_one {N : ℕ} {I : Finset (Fin N)}
    (U : Submodule ℝ (EuclideanSpace ℝ I)) (i : Fin N) :
    projWeight U i ≤ 1 := by
  unfold projWeight
  split_ifs with hi
  · set e : EuclideanSpace ℝ I := EuclideanSpace.single (⟨i, hi⟩ : ↥I) (1 : ℝ)
    have he : ‖e‖ = 1 := by simp [e, EuclideanSpace.single, PiLp.norm_single]
    have hle : ‖U.starProjection e‖ ≤ 1 :=
      (U.norm_starProjection_apply_le e).trans_eq he
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hle 2
    linarith
  · norm_num

theorem normalWeight_le_one {N : ℕ} {I : Finset (Fin N)}
    (W : Submodule ℝ (EuclideanSpace ℝ I)) (i : Fin N) :
    normalWeight W i ≤ 1 :=
  projWeight_le_one Wᗮ i

theorem projWeight_add_normalWeight {N : ℕ} {I : Finset (Fin N)}
    (W : Submodule ℝ (EuclideanSpace ℝ I)) {i : Fin N} (hi : i ∈ I) :
    projWeight W i + normalWeight W i = 1 := by
  simp only [normalWeight, projWeight, hi, ↓reduceDIte]
  set e : EuclideanSpace ℝ I := EuclideanSpace.single (⟨i, hi⟩ : ↥I) (1 : ℝ)
  have he : ‖e‖ ^ 2 = 1 := by
    have h1 : ‖e‖ = 1 := by simp [e, EuclideanSpace.single, PiLp.norm_single]
    rw [h1]
    norm_num
  have hpyth := Submodule.norm_sq_eq_add_norm_sq_projection e W
  rw [he] at hpyth
  have h1 : ‖W.orthogonalProjectionOnto e‖ = ‖W.starProjection e‖ := by
    rw [← Submodule.norm_coe, Submodule.coe_orthogonalProjectionOnto_apply]
  have h2 : ‖Wᗮ.orthogonalProjectionOnto e‖ = ‖Wᗮ.starProjection e‖ := by
    rw [← Submodule.norm_coe, Submodule.coe_orthogonalProjectionOnto_apply]
  rw [← h1, ← h2]
  exact hpyth.symm

@[simp]
theorem projWeight_bot {N : ℕ} {I : Finset (Fin N)} (i : Fin N) :
    projWeight (⊥ : Submodule ℝ (EuclideanSpace ℝ I)) i = 0 := by
  unfold projWeight
  split_ifs <;> simp

@[simp]
theorem normalWeight_top {N : ℕ} {I : Finset (Fin N)} (i : Fin N) :
    normalWeight (⊤ : Submodule ℝ (EuclideanSpace ℝ I)) i = 0 := by
  unfold normalWeight
  rw [Submodule.top_orthogonal_eq_bot, projWeight_bot]

/-- Coordinate expansion of `‖U.starProjection e_j‖^2` in the standard orthonormal basis of `U`. -/
theorem norm_starProjection_single_sq {N : ℕ} {I : Finset (Fin N)}
    (U : Submodule ℝ (EuclideanSpace ℝ I)) (j : ↥I) :
    ‖U.starProjection (EuclideanSpace.single j (1 : ℝ))‖ ^ 2 =
      ∑ r : Fin (Module.finrank ℝ U),
        (((stdOrthonormalBasis ℝ U) r : EuclideanSpace ℝ I) j) ^ 2 := by
  let b := stdOrthonormalBasis ℝ U
  let ej : EuclideanSpace ℝ I := EuclideanSpace.single j (1 : ℝ)
  have hnorm : ‖U.starProjection ej‖ ^ 2 = ‖U.orthogonalProjectionOnto ej‖ ^ 2 := by
    rw [← Submodule.norm_coe (U.orthogonalProjectionOnto ej),
      Submodule.coe_orthogonalProjectionOnto_apply]
  rw [hnorm, ← b.sum_sq_norm_inner_right (U.orthogonalProjectionOnto ej)]
  refine Finset.sum_congr rfl fun r _ => ?_
  have hinner :
      ⟪b r, U.orthogonalProjectionOnto ej⟫ = ((b r : EuclideanSpace ℝ I) j) := by
    have h0 : ⟪ej - U.starProjection ej, (b r : EuclideanSpace ℝ I)⟫ = 0 :=
      U.starProjection_inner_eq_zero ej (b r) (b r).2
    rw [inner_sub_left] at h0
    have heq_in : ⟪(b r : EuclideanSpace ℝ I), U.starProjection ej⟫ =
        ⟪(b r : EuclideanSpace ℝ I), ej⟫ := by
      rw [real_inner_comm (U.starProjection ej), real_inner_comm ej]
      linarith
    calc
      ⟪b r, U.orthogonalProjectionOnto ej⟫
          = ⟪(b r : EuclideanSpace ℝ I), U.starProjection ej⟫ := rfl
      _ = ⟪(b r : EuclideanSpace ℝ I), ej⟫ := heq_in
      _ = (b r : EuclideanSpace ℝ I) j := by
          rw [EuclideanSpace.inner_single_right]
          simp
  rw [hinner, Real.norm_eq_abs, sq_abs]

/-- The sum of projection weights onto any subspace `U ≤ ℝ^I` equals `finrank ℝ U`. -/
theorem sum_projWeight {N : ℕ} {I : Finset (Fin N)}
    (U : Submodule ℝ (EuclideanSpace ℝ I)) :
    ∑ i : Fin N, projWeight U i = (Module.finrank ℝ U : ℝ) := by
  have hsub : ∑ i : Fin N, projWeight U i = ∑ i ∈ I, projWeight U i := by
    refine (Finset.sum_subset (Finset.subset_univ I) ?_).symm
    intro i _ hi
    exact projWeight_of_notMem U hi
  have hattach : ∑ i ∈ I, projWeight U i =
      ∑ j : I, ‖U.starProjection (EuclideanSpace.single j (1 : ℝ))‖ ^ 2 := by
    rw [← Finset.sum_attach I (projWeight U)]
    have huniv : I.attach = (Finset.univ : Finset I) := by ext ⟨x, hx⟩; simp
    rw [huniv]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [projWeight, j.2]
  rw [hsub, hattach]
  let b := stdOrthonormalBasis ℝ U
  simp_rw [norm_starProjection_single_sq U]
  rw [Finset.sum_comm]
  calc
    ∑ r : Fin (Module.finrank ℝ U), ∑ j : I, ((b r : EuclideanSpace ℝ I) j) ^ 2
        = ∑ r : Fin (Module.finrank ℝ U), ‖(b r : EuclideanSpace ℝ I)‖ ^ 2 := by
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [EuclideanSpace.real_norm_sq_eq]
    _ = ∑ _r : Fin (Module.finrank ℝ U), (1 : ℝ) := by
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [Submodule.norm_coe, b.norm_eq_one r]
          norm_num
    _ = (Module.finrank ℝ U : ℝ) := by simp

/-- The sum of normal weights of `W ≤ ℝ^I` equals the codimension `finrank ℝ Wᗮ`. -/
theorem sum_normalWeight {N : ℕ} {I : Finset (Fin N)}
    (W : Submodule ℝ (EuclideanSpace ℝ I)) :
    ∑ i : Fin N, normalWeight W i = (Module.finrank ℝ ↥Wᗮ : ℝ) :=
  sum_projWeight Wᗮ

/-- Orthogonal projection onto `(H ⊓ Eᗮ)ᗮ` splits orthogonally as `proj_{Hᗮ} + proj_E`
whenever `E ≤ H`. -/
theorem starProjection_inf_orthogonal_compl {N : ℕ} {I : Finset (Fin N)}
    {H E : Submodule ℝ (EuclideanSpace ℝ I)} (hEH : E ≤ H) (v : EuclideanSpace ℝ I) :
    (H ⊓ Eᗮ)ᗮ.starProjection v = Hᗮ.starProjection v + E.starProjection v := by
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
  · rw [Submodule.mem_orthogonal]
    intro w hw
    rw [inner_add_right]
    have h1 : ⟪w, Hᗮ.starProjection v⟫ = 0 :=
      (Submodule.mem_orthogonal H (Hᗮ.starProjection v)).mp
        (Submodule.starProjection_apply_mem Hᗮ v) w hw.1
    have h2 : ⟪w, E.starProjection v⟫ = 0 := by
      rw [real_inner_comm]
      exact (Submodule.mem_orthogonal E w).mp hw.2 _ (Submodule.starProjection_apply_mem E v)
    rw [h1, h2, add_zero]
  · intro z hz
    have hdiff_mem : v - (Hᗮ.starProjection v + E.starProjection v) ∈ H ⊓ Eᗮ := by
      constructor
      · have heq : v - (Hᗮ.starProjection v + E.starProjection v) =
            H.starProjection v - E.starProjection v := by
          rw [Submodule.starProjection_orthogonal_val]
          abel
        rw [heq]
        exact H.sub_mem (Submodule.starProjection_apply_mem H v)
          (hEH (Submodule.starProjection_apply_mem E v))
      · have heq : v - (Hᗮ.starProjection v + E.starProjection v) =
            (v - E.starProjection v) - Hᗮ.starProjection v := by abel
        rw [heq]
        exact Eᗮ.sub_mem (E.sub_starProjection_mem_orthogonal v)
          (Submodule.orthogonal_le hEH (Submodule.starProjection_apply_mem Hᗮ v))
    exact (Submodule.mem_orthogonal (H ⊓ Eᗮ) z).mp hz _ hdiff_mem

/-- Line 1134: removing `E ≤ H` shifts the normal weights from `ρ_i` to `ρ_i + τ_i`
where `τ_i = |proj_E e_i|^2`. -/
theorem normalWeight_inf_orthogonal {N : ℕ} {I : Finset (Fin N)}
    {H E : Submodule ℝ (EuclideanSpace ℝ I)} (hEH : E ≤ H) (i : Fin N) :
    normalWeight (H ⊓ Eᗮ) i = normalWeight H i + projWeight E i := by
  unfold normalWeight projWeight
  split_ifs with hi
  · let e : EuclideanSpace ℝ I := EuclideanSpace.single ⟨i, hi⟩ (1 : ℝ)
    rw [starProjection_inf_orthogonal_compl hEH e]
    have horth : ⟪Hᗮ.starProjection e, E.starProjection e⟫ = 0 := by
      rw [real_inner_comm]
      exact (Submodule.mem_orthogonal H (Hᗮ.starProjection e)).mp
        (Submodule.starProjection_apply_mem Hᗮ e) _
        (hEH (Submodule.starProjection_apply_mem E e))
    simpa [sq] using
      norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero
        (Hᗮ.starProjection e) (E.starProjection e) horth
  · ring

theorem finrank_inf_orthogonal_add {N : ℕ} {I : Finset (Fin N)}
    {H E : Submodule ℝ (EuclideanSpace ℝ I)} (hEH : E ≤ H) :
    Module.finrank ℝ ↥(H ⊓ Eᗮ) + Module.finrank ℝ ↥E = Module.finrank ℝ ↥H := by
  have h := Submodule.finrank_add_inf_finrank_orthogonal hEH
  rwa [inf_comm, add_comm] at h

theorem finrank_orthogonal_inf_orthogonal {N : ℕ} {I : Finset (Fin N)}
    {H E : Submodule ℝ (EuclideanSpace ℝ I)} (hEH : E ≤ H) :
    Module.finrank ℝ ↥(H ⊓ Eᗮ)ᗮ = Module.finrank ℝ ↥Hᗮ + Module.finrank ℝ ↥E := by
  have h1 := Submodule.finrank_add_finrank_orthogonal (H ⊓ Eᗮ)
  have h2 := Submodule.finrank_add_finrank_orthogonal H
  have h3 := finrank_inf_orthogonal_add hEH
  omega

/-! ### Single coordinate deletion and zero-insertion adjoint -/

/-- Embedding of indices `I.erase i₀ ↪ I`. -/
def eraseEmb {N : ℕ} {I : Finset (Fin N)} {i₀ : Fin N} (_hi₀ : i₀ ∈ I) :
    ↥(I.erase i₀) ↪ ↥I where
  toFun j := ⟨j.1, Finset.mem_of_mem_erase j.2⟩
  inj' _ _ h := Subtype.ext (congrArg (fun x : ↥I => x.1) h)

@[simp]
theorem eraseEmb_val {N : ℕ} {I : Finset (Fin N)} {i₀ : Fin N} (hi₀ : i₀ ∈ I)
    (j : ↥(I.erase i₀)) : ((eraseEmb hi₀ j : ↥I) : Fin N) = (j : Fin N) := rfl

theorem sum_univ_erase_add {N : ℕ} {I : Finset (Fin N)} {i₀ : Fin N} (hi₀ : i₀ ∈ I)
    (f : ↥I → ℝ) :
    f ⟨i₀, hi₀⟩ + ∑ j : ↥(I.erase i₀), f (eraseEmb hi₀ j) = ∑ j : ↥I, f j := by
  have hmap :
      (Finset.univ : Finset ↥(I.erase i₀)).map (eraseEmb hi₀) =
        (Finset.univ : Finset ↥I).erase (⟨i₀, hi₀⟩ : ↥I) := by
    ext j
    simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_erase, ne_eq,
      Subtype.ext_iff]
    constructor
    · rintro ⟨k, hk⟩
      have hkj : (k : Fin N) = (j : Fin N) := hk
      exact ⟨hkj ▸ (Finset.mem_erase.mp k.2).1, trivial⟩
    · rintro ⟨hne, _⟩
      exact ⟨⟨j.1, Finset.mem_erase.mpr ⟨hne, j.2⟩⟩, rfl⟩
  rw [← Finset.sum_map Finset.univ (eraseEmb hi₀) f, hmap]
  exact Finset.add_sum_erase Finset.univ f (Finset.mem_univ (⟨i₀, hi₀⟩ : ↥I))

/-- Coordinate deletion map `ℝ^I →ₗ[ℝ] ℝ^{I \ {i₀}}`. -/
def delCoord {N : ℕ} {I : Finset (Fin N)} {i₀ : Fin N} (hi₀ : i₀ ∈ I) :
    EuclideanSpace ℝ I →ₗ[ℝ] EuclideanSpace ℝ (I.erase i₀) where
  toFun x := WithLp.toLp 2 (fun j : I.erase i₀ => x (eraseEmb hi₀ j))
  map_add' x y := by ext j; rfl
  map_smul' c x := by ext j; rfl

@[simp]
theorem delCoord_apply {N : ℕ} {I : Finset (Fin N)} {i₀ : Fin N} (hi₀ : i₀ ∈ I)
    (x : EuclideanSpace ℝ I) (j : I.erase i₀) :
    delCoord hi₀ x j = x (eraseEmb hi₀ j) := rfl

/-- Zero-insertion linear map `ℝ^{I \ {i₀}} →ₗ[ℝ] ℝ^I`, inserting `0` at coordinate `i₀`. -/
def insCoordLin {N : ℕ} {I : Finset (Fin N)} {i₀ : Fin N} (_hi₀ : i₀ ∈ I) :
    EuclideanSpace ℝ (I.erase i₀) →ₗ[ℝ] EuclideanSpace ℝ I where
  toFun y := WithLp.toLp 2 (fun j : I =>
    if h : j.1 = i₀ then 0 else y ⟨j.1, Finset.mem_erase.mpr ⟨h, j.2⟩⟩)
  map_add' x y := by
    ext j
    change (if h : j.1 = i₀ then (0 : ℝ) else _) =
      (if h : j.1 = i₀ then 0 else _) + (if h : j.1 = i₀ then 0 else _)
    split_ifs <;> simp
  map_smul' c x := by
    ext j
    change (if h : j.1 = i₀ then (0 : ℝ) else _) = c * (if h : j.1 = i₀ then 0 else _)
    split_ifs <;> simp

@[simp]
theorem insCoordLin_apply {N : ℕ} {I : Finset (Fin N)} {i₀ : Fin N} (hi₀ : i₀ ∈ I)
    (y : EuclideanSpace ℝ (I.erase i₀)) (j : ↥I) :
    insCoordLin hi₀ y j =
      if h : j.1 = i₀ then 0 else y ⟨j.1, Finset.mem_erase.mpr ⟨h, j.2⟩⟩ := rfl

@[simp]
theorem delCoord_insCoordLin {N : ℕ} {I : Finset (Fin N)} {i₀ : Fin N} (hi₀ : i₀ ∈ I)
    (y : EuclideanSpace ℝ (I.erase i₀)) :
    delCoord hi₀ (insCoordLin hi₀ y) = y := by
  ext j
  have hne : j.1 ≠ i₀ := (Finset.mem_erase.mp j.2).1
  simp [delCoord_apply, insCoordLin_apply, hne]

/-- Zero-insertion is the adjoint of coordinate deletion. -/
theorem inner_insCoordLin_right {N : ℕ} {I : Finset (Fin N)} {i₀ : Fin N} (hi₀ : i₀ ∈ I)
    (x : EuclideanSpace ℝ I) (y : EuclideanSpace ℝ (I.erase i₀)) :
    ⟪x, insCoordLin hi₀ y⟫ = ⟪delCoord hi₀ x, y⟫ := by
  rw [PiLp.inner_apply, PiLp.inner_apply]
  rw [← sum_univ_erase_add hi₀ (fun j => ⟪x j, insCoordLin hi₀ y j⟫)]
  have hzero : ⟪x ⟨i₀, hi₀⟩, insCoordLin hi₀ y ⟨i₀, hi₀⟩⟫ = 0 := by
    simp [insCoordLin_apply]
  rw [hzero, zero_add]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hne : j.1 ≠ i₀ := (Finset.mem_erase.mp j.2).1
  simp [insCoordLin_apply, delCoord_apply, hne]

/-- Zero-insertion as a linear isometry `ℝ^{I \ {i₀}} →ₗᵢ[ℝ] ℝ^I`. -/
def insCoord {N : ℕ} {I : Finset (Fin N)} {i₀ : Fin N} (hi₀ : i₀ ∈ I) :
    EuclideanSpace ℝ (I.erase i₀) →ₗᵢ[ℝ] EuclideanSpace ℝ I where
  toLinearMap := insCoordLin hi₀
  norm_map' y := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [← real_inner_self_eq_norm_sq, inner_insCoordLin_right, delCoord_insCoordLin,
      real_inner_self_eq_norm_sq]

/-- Line 1138 (bilinear form of the Gram matrix): on `ℝ^I`,
`⟪delCoord x, delCoord y⟫ = ⟪x, y⟫ - x_{i₀} y_{i₀}`. -/
theorem inner_delCoord {N : ℕ} {I : Finset (Fin N)} {i₀ : Fin N} (hi₀ : i₀ ∈ I)
    (x y : EuclideanSpace ℝ I) :
    ⟪delCoord hi₀ x, delCoord hi₀ y⟫ = ⟪x, y⟫ - x ⟨i₀, hi₀⟩ * y ⟨i₀, hi₀⟩ := by
  rw [PiLp.inner_apply, PiLp.inner_apply,
    ← sum_univ_erase_add hi₀ (fun j => ⟪x j, y j⟫)]
  simp only [delCoord_apply, Real.inner_apply]
  ring

/-- Line 1137: when `0 < normalWeight W i₀`, coordinate deletion is injective on `W`. -/
theorem delCoord_injOn_of_normalWeight_pos {N : ℕ} {I : Finset (Fin N)}
    (W : Submodule ℝ (EuclideanSpace ℝ I)) {i₀ : Fin N} (hi₀ : i₀ ∈ I)
    (hpos : 0 < normalWeight W i₀) :
    Function.Injective ((delCoord hi₀).comp W.subtype) := by
  intro w₁ w₂ h
  have hsub : delCoord hi₀ ((w₁ - w₂ : W) : EuclideanSpace ℝ I) = 0 := by
    have h' : delCoord hi₀ w₁ - delCoord hi₀ w₂ = 0 := sub_eq_zero.mpr h
    simpa [map_sub] using h'
  let u : EuclideanSpace ℝ I := ((w₁ - w₂ : W) : EuclideanSpace ℝ I)
  have huW : u ∈ W := (w₁ - w₂).2
  have hu_single : u = (u ⟨i₀, hi₀⟩) • EuclideanSpace.single (⟨i₀, hi₀⟩ : ↥I) (1 : ℝ) := by
    ext j
    by_cases hj : j = ⟨i₀, hi₀⟩
    · subst hj
      simp
    · have hj_ne : j.1 ≠ i₀ := fun heq => hj (Subtype.ext heq)
      have hj_mem : j.1 ∈ I.erase i₀ := Finset.mem_erase.mpr ⟨hj_ne, j.2⟩
      have h0 : u j = delCoord hi₀ u ⟨j.1, hj_mem⟩ := rfl
      have h0' : delCoord hi₀ u ⟨j.1, hj_mem⟩ = 0 := by rw [hsub]; rfl
      rw [h0, h0']
      simp [hj]
  have hproj0 : Wᗮ.starProjection u = 0 :=
    Submodule.starProjection_orthogonal_apply_eq_zero huW
  rw [hu_single, map_smul] at hproj0
  have hnorm0 :
      ‖(u ⟨i₀, hi₀⟩) • Wᗮ.starProjection (EuclideanSpace.single (⟨i₀, hi₀⟩ : ↥I) (1 : ℝ))‖ ^ 2 =
        0 := by
    rw [hproj0, norm_zero]
    norm_num
  rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at hnorm0
  have hnw :
      ‖Wᗮ.starProjection (EuclideanSpace.single (⟨i₀, hi₀⟩ : ↥I) (1 : ℝ))‖ ^ 2 =
        normalWeight W i₀ := by
    simp [normalWeight, projWeight, hi₀]
  rw [hnw] at hnorm0
  have hc0 : u ⟨i₀, hi₀⟩ = 0 := by
    rcases mul_eq_zero.mp hnorm0 with hsq | hnw0
    · exact sq_eq_zero_iff.mp hsq
    · linarith
  have hu0 : u = 0 := by rw [hu_single, hc0, zero_smul]
  have hw0 : w₁ - w₂ = 0 := Subtype.ext hu0
  exact sub_eq_zero.mp hw0

/-- Linear equivalence `W ≃ₗ[ℝ] W.map (delCoord hi₀)` induced by deleting a coordinate of
positive normal weight. -/
def delEquiv {N : ℕ} {I : Finset (Fin N)}
    (W : Submodule ℝ (EuclideanSpace ℝ I)) {i₀ : Fin N} (hi₀ : i₀ ∈ I)
    (hpos : 0 < normalWeight W i₀) :
    W ≃ₗ[ℝ] W.map (delCoord hi₀) :=
  LinearEquiv.ofBijective
    ((delCoord hi₀).restrict (p := W) (q := W.map (delCoord hi₀))
      (fun w hw => Submodule.mem_map_of_mem hw))
    ⟨by
      intro w₁ w₂ h
      apply delCoord_injOn_of_normalWeight_pos W hi₀ hpos
      exact congrArg Subtype.val h,
     by
      rintro ⟨y, w, hw, rfl⟩
      exact ⟨⟨w, hw⟩, rfl⟩⟩

@[simp]
theorem coe_delEquiv {N : ℕ} {I : Finset (Fin N)}
    (W : Submodule ℝ (EuclideanSpace ℝ I)) {i₀ : Fin N} (hi₀ : i₀ ∈ I)
    (hpos : 0 < normalWeight W i₀) (w : W) :
    ((delEquiv W hi₀ hpos w : W.map (delCoord hi₀)) : EuclideanSpace ℝ (I.erase i₀)) =
      delCoord hi₀ (w : EuclideanSpace ℝ I) := rfl

theorem finrank_map_delCoord {N : ℕ} {I : Finset (Fin N)}
    (W : Submodule ℝ (EuclideanSpace ℝ I)) {i₀ : Fin N} (hi₀ : i₀ ∈ I)
    (hpos : 0 < normalWeight W i₀) :
    Module.finrank ℝ ↥(W.map (delCoord hi₀)) = Module.finrank ℝ ↥W :=
  (delEquiv W hi₀ hpos).finrank_eq.symm

/-- Line 1141: deleting a coordinate with positive normal weight decreases the codimension by one. -/
theorem finrank_orthogonal_map_delCoord {N : ℕ} {I : Finset (Fin N)}
    (W : Submodule ℝ (EuclideanSpace ℝ I)) {i₀ : Fin N} (hi₀ : i₀ ∈ I)
    (hpos : 0 < normalWeight W i₀) :
    Module.finrank ℝ ↥(W.map (delCoord hi₀))ᗮ + 1 = Module.finrank ℝ ↥Wᗮ := by
  have hW : Module.finrank ℝ ↥W + Module.finrank ℝ ↥Wᗮ = I.card := by
    rw [Submodule.finrank_add_finrank_orthogonal, finrank_euclideanSpace, Fintype.card_coe]
  have hW' : Module.finrank ℝ ↥(W.map (delCoord hi₀)) +
      Module.finrank ℝ ↥(W.map (delCoord hi₀))ᗮ = (I.erase i₀).card := by
    rw [Submodule.finrank_add_finrank_orthogonal, finrank_euclideanSpace, Fintype.card_coe]
  have hcard : (I.erase i₀).card + 1 = I.card := Finset.card_erase_add_one hi₀
  have hdim := finrank_map_delCoord W hi₀ hpos
  omega

/-- Line 1140: the image of the cube section in `W` lies in the cube section in `W.map delCoord`. -/
theorem delEquiv_mem_cubeOn {N : ℕ} {I : Finset (Fin N)}
    (W : Submodule ℝ (EuclideanSpace ℝ I)) {i₀ : Fin N} (hi₀ : i₀ ∈ I)
    (hpos : 0 < normalWeight W i₀) {w : W}
    (hw : (w : EuclideanSpace ℝ I) ∈ cubeOn I) :
    ((delEquiv W hi₀ hpos w : W.map (delCoord hi₀)) : EuclideanSpace ℝ (I.erase i₀)) ∈
      cubeOn (I.erase i₀) := by
  intro j
  exact hw (eraseEmb hi₀ j)

/-- Line 1142: zero-insertion embeds the new normal space `(W.map delCoord)ᗮ` into `Wᗮ`. -/
theorem insCoord_mem_orthogonal {N : ℕ} {I : Finset (Fin N)}
    (W : Submodule ℝ (EuclideanSpace ℝ I)) {i₀ : Fin N} (hi₀ : i₀ ∈ I)
    {y : EuclideanSpace ℝ (I.erase i₀)} (hy : y ∈ (W.map (delCoord hi₀))ᗮ) :
    insCoord hi₀ y ∈ Wᗮ := by
  rw [Submodule.mem_orthogonal]
  intro w hw
  change ⟪w, insCoordLin hi₀ y⟫ = 0
  rw [inner_insCoordLin_right]
  exact (Submodule.mem_orthogonal (W.map (delCoord hi₀)) y).mp hy _
    (Submodule.mem_map_of_mem hw)

/-- Remaining normal weights can only decrease under coordinate deletion. -/
theorem normalWeight_map_delCoord_le {N : ℕ} {I : Finset (Fin N)}
    (W : Submodule ℝ (EuclideanSpace ℝ I)) {i₀ : Fin N} (hi₀ : i₀ ∈ I) (i : Fin N) :
    normalWeight (W.map (delCoord hi₀)) i ≤ normalWeight W i := by
  let W' := W.map (delCoord hi₀)
  by_cases hi' : i ∈ I.erase i₀
  · have hi : i ∈ I := Finset.mem_of_mem_erase hi'
    simp only [normalWeight, projWeight, hi', hi, ↓reduceDIte]
    let e' : EuclideanSpace ℝ (I.erase i₀) := EuclideanSpace.single (⟨i, hi'⟩ : ↥(I.erase i₀)) (1 : ℝ)
    let e : EuclideanSpace ℝ I := EuclideanSpace.single (⟨i, hi⟩ : ↥I) (1 : ℝ)
    have hdel_e : delCoord hi₀ e = e' := by
      ext j
      simp [delCoord_apply, e, e', PiLp.single_apply, Subtype.ext_iff]
    let u' : EuclideanSpace ℝ (I.erase i₀) := W'ᗮ.starProjection e'
    have hu'_mem : u' ∈ W'ᗮ := Submodule.starProjection_apply_mem W'ᗮ e'
    have hins_mem : insCoord hi₀ u' ∈ Wᗮ := insCoord_mem_orthogonal W hi₀ hu'_mem
    have hsq_u' : ‖u'‖ ^ 2 = ⟪Wᗮ.starProjection e, insCoord hi₀ u'⟫ := by
      calc
        ‖u'‖ ^ 2 = ⟪u', u'⟫ := (real_inner_self_eq_norm_sq u').symm
        _ = ⟪e', u'⟫ - ⟪e' - u', u'⟫ := by rw [inner_sub_left]; ring
        _ = ⟪e', u'⟫ := by
          have h0 : ⟪e' - u', u'⟫ = 0 :=
            W'ᗮ.starProjection_inner_eq_zero e' u' hu'_mem
          rw [h0, sub_zero]
        _ = ⟪delCoord hi₀ e, u'⟫ := by rw [hdel_e]
        _ = ⟪e, insCoord hi₀ u'⟫ := (inner_insCoordLin_right hi₀ e u').symm
        _ = ⟪Wᗮ.starProjection e, insCoord hi₀ u'⟫ +
              ⟪e - Wᗮ.starProjection e, insCoord hi₀ u'⟫ := by
          rw [← inner_add_left, add_sub_cancel]
        _ = ⟪Wᗮ.starProjection e, insCoord hi₀ u'⟫ := by
          have h0 : ⟪e - Wᗮ.starProjection e, insCoord hi₀ u'⟫ = 0 :=
            Wᗮ.starProjection_inner_eq_zero e _ hins_mem
          rw [h0, add_zero]
    have hcs : ‖u'‖ ^ 2 ≤ ‖Wᗮ.starProjection e‖ * ‖u'‖ := by
      rw [hsq_u']
      calc
        ⟪Wᗮ.starProjection e, insCoord hi₀ u'⟫
            ≤ ‖Wᗮ.starProjection e‖ * ‖insCoord hi₀ u'‖ := real_inner_le_norm _ _
        _ = ‖Wᗮ.starProjection e‖ * ‖u'‖ := by rw [(insCoord hi₀).norm_map u']
    by_cases hu0 : ‖u'‖ = 0
    · rw [hu0]
      simp
    · have hu_pos : 0 < ‖u'‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hu0)
      have hle_norm : ‖u'‖ ≤ ‖Wᗮ.starProjection e‖ := by
        nlinarith
      exact pow_le_pow_left₀ (norm_nonneg _) hle_norm 2
  · unfold normalWeight
    rw [projWeight_of_notMem _ hi']
    exact normalWeight_nonneg W i

/-! ### Gram determinant `det(I - v vᵀ)` and intrinsic section volume Jacobian `√τ` -/

/-- Sylvester / Weinstein–Aronszajn rank-one determinant: `det(I - v vᵀ) = 1 - ∑ v_r^2`. -/
theorem det_one_sub_vecMulVec {m : ℕ} (v : Fin m → ℝ) :
    (1 - Matrix.vecMulVec v v).det = 1 - ∑ r : Fin m, v r ^ 2 := by
  let A : Matrix (Fin m) (Fin 1) ℝ := Matrix.of (fun r _ => v r)
  let B : Matrix (Fin 1) (Fin m) ℝ := Matrix.of (fun _ s => v s)
  have hAB : A * B = Matrix.vecMulVec v v := by
    ext r s
    simp [A, B, Matrix.mul_apply, Matrix.vecMulVec_apply]
  rw [← hAB, Matrix.det_one_sub_mul_comm, Matrix.det_fin_one]
  simp [A, B, Matrix.mul_apply, sq]

theorem inner_toEuclideanLin_single {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) (r s : Fin m) :
    ⟪M.toEuclideanLin (EuclideanSpace.single r (1 : ℝ)),
      M.toEuclideanLin (EuclideanSpace.single s (1 : ℝ))⟫ = (Mᵀ * M) r s := by
  have col_eq : ∀ (t k : Fin m),
      (M.toEuclideanLin (EuclideanSpace.single t (1 : ℝ))) k = M k t := by
    intro t k
    simp [Matrix.toLpLin_apply]
  rw [PiLp.inner_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [col_eq r k, col_eq s k, Real.inner_apply, Matrix.transpose_apply, mul_comm]

theorem cubeOn_isClosed {N : ℕ} (I : Finset (Fin N)) : IsClosed (cubeOn I) := by
  have heq : cubeOn I = ⋂ j : ↥I, {x : EuclideanSpace ℝ I | |x j| ≤ 1} := by
    ext x
    simp [cubeOn]
  rw [heq]
  exact isClosed_iInter fun j => isClosed_le (by fun_prop) continuous_const

theorem cubeOn_vol {N : ℕ} (I : Finset (Fin N)) :
    volume.real (cubeOn I) = (2 : ℝ) ^ I.card := by
  let a : ↥I → ℝ := fun _ => -1
  let b : ↥I → ℝ := fun _ => 1
  have hab : a ≤ b := fun _ => by norm_num [a, b]
  have he : WithLp.toLp 2 ⁻¹' (cubeOn I) = Set.Icc a b := by
    ext x
    simp only [cubeOn, Set.mem_preimage, abs_le,
      Set.mem_Icc, Pi.le_def, forall_and, a, b]
    rfl
  unfold Measure.real
  rw [← (PiLp.volume_preserving_toLp ↥I).measure_preimage
      (cubeOn_isClosed I).measurableSet.nullMeasurableSet,
    he, Real.volume_Icc_pi_toReal hab]
  simp [a, b]
  norm_num

/-- The cube section `W ∩ [-1, 1]^I`, represented in `stdOrthonormalBasis ℝ W` coordinates. -/
def subSection {N : ℕ} {I : Finset (Fin N)}
    (W : Submodule ℝ (EuclideanSpace ℝ I)) :
    Set (EuclideanSpace ℝ (Fin (Module.finrank ℝ ↥W))) :=
  {x | ((stdOrthonormalBasis ℝ ↥W).repr.symm x : EuclideanSpace ℝ I) ∈ cubeOn I}

/-- Intrinsic `(finrank ℝ W)`-dimensional Lebesgue measure of `W ∩ [-1, 1]^I`
(equals `1` in dimension zero). -/
def subVol {N : ℕ} {I : Finset (Fin N)}
    (W : Submodule ℝ (EuclideanSpace ℝ I)) : ℝ :=
  volume.real (subSection W)

theorem subSection_isClosed {N : ℕ} {I : Finset (Fin N)}
    (W : Submodule ℝ (EuclideanSpace ℝ I)) :
    IsClosed (subSection W) :=
  (cubeOn_isClosed I).preimage
    (continuous_subtypeVal.comp (stdOrthonormalBasis ℝ ↥W).repr.symm.continuous)

theorem subSection_isCompact {N : ℕ} {I : Finset (Fin N)}
    (W : Submodule ℝ (EuclideanSpace ℝ I)) :
    IsCompact (subSection W) := by
  apply Metric.isCompact_iff_isClosed_bounded.mpr
  refine ⟨subSection_isClosed W, (Metric.isBounded_iff_subset_closedBall 0).mpr ⟨√(I.card : ℝ), ?_⟩⟩
  intro x hx
  rw [Metric.mem_closedBall, dist_zero_right]
  let z : EuclideanSpace ℝ I := ((stdOrthonormalBasis ℝ ↥W).repr.symm x : EuclideanSpace ℝ I)
  have hnorm : ‖x‖ = ‖z‖ := by
    rw [← (stdOrthonormalBasis ℝ ↥W).repr.symm.norm_map x, Submodule.norm_coe]
  rw [hnorm]
  apply Real.le_sqrt_of_sq_le
  rw [EuclideanSpace.real_norm_sq_eq]
  calc
    ∑ j : ↥I, (z j) ^ 2 ≤ ∑ _j : ↥I, (1 : ℝ) :=
      Finset.sum_le_sum fun j _ => by
        have h1 : |z j| ≤ 1 := hx j
        nlinarith [abs_le.mp h1]
    _ = (I.card : ℝ) := by simp

theorem subVol_pos {N : ℕ} {I : Finset (Fin N)}
    (W : Submodule ℝ (EuclideanSpace ℝ I)) :
    0 < subVol W := by
  have hball_sub :
      Metric.ball (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ ↥W))) 1 ⊆ subSection W := by
    intro x hx j
    rw [Metric.mem_ball, dist_zero_right] at hx
    let z : EuclideanSpace ℝ I := ((stdOrthonormalBasis ℝ ↥W).repr.symm x : EuclideanSpace ℝ I)
    have hzj : |z j| ≤ ‖z‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le z j
    have hz : ‖z‖ = ‖x‖ := by
      rw [Submodule.norm_coe, (stdOrthonormalBasis ℝ ↥W).repr.symm.norm_map x]
    exact hzj.trans (hz.le.trans hx.le)
  have hp := Metric.isOpen_ball.measure_pos (μ := volume)
    ⟨(0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ ↥W))), Metric.mem_ball_self zero_lt_one⟩
  exact ENNReal.toReal_pos
    (ne_of_gt (hp.trans_le (measure_mono hball_sub)))
    (subSection_isCompact W).measure_lt_top.ne

/-- Intrinsic section volume is independent of the choice of orthonormal coordinates on `W`. -/
theorem subVol_eq_of_isometry {N : ℕ} {I : Finset (Fin N)}
    (W : Submodule ℝ (EuclideanSpace ℝ I)) {E_coord : Type*}
    [NormedAddCommGroup E_coord] [InnerProductSpace ℝ E_coord] [MeasureSpace E_coord]
    (coord : E_coord ≃ₗᵢ[ℝ] ↥W)
    (hmp : MeasurePreserving (coord.trans (stdOrthonormalBasis ℝ ↥W).repr) volume volume) :
    volume.real {x : E_coord | (coord x : EuclideanSpace ℝ I) ∈ cubeOn I} = subVol W := by
  let φ := coord.trans (stdOrthonormalBasis ℝ ↥W).repr
  have hpre : {x : E_coord | (coord x : EuclideanSpace ℝ I) ∈ cubeOn I} = φ ⁻¹' (subSection W) := by
    ext x
    simp [φ, subSection]
  unfold subVol Measure.real
  rw [hpre, hmp.measure_preimage (subSection_isClosed W).measurableSet.nullMeasurableSet]

/-- Specialization of `subVol_eq_of_isometry` to any `EuclideanSpace ℝ (Fin m) ≃ₗᵢ[ℝ] ↥W`. -/
theorem subVol_eq_of_fin_isometry {N m : ℕ} {I : Finset (Fin N)}
    (W : Submodule ℝ (EuclideanSpace ℝ I))
    (coord : EuclideanSpace ℝ (Fin m) ≃ₗᵢ[ℝ] ↥W) :
    volume.real {x : EuclideanSpace ℝ (Fin m) | (coord x : EuclideanSpace ℝ I) ∈ cubeOn I} =
      subVol W :=
  subVol_eq_of_isometry W coord
    (LinearIsometryEquiv.measurePreserving (coord.trans (stdOrthonormalBasis ℝ ↥W).repr))

/-- When `W = ⊤` (codimension zero), the section is the full cube of volume `2 ^ |I|`. -/
theorem subVol_top {N : ℕ} (I : Finset (Fin N)) :
    subVol (⊤ : Submodule ℝ (EuclideanSpace ℝ I)) = (2 : ℝ) ^ I.card := by
  let topIso : EuclideanSpace ℝ I ≃ₗᵢ[ℝ] ↥(⊤ : Submodule ℝ (EuclideanSpace ℝ I)) :=
    { toLinearEquiv := Submodule.topEquiv.symm
      norm_map' := fun _ => rfl }
  have heq := subVol_eq_of_isometry (⊤ : Submodule ℝ (EuclideanSpace ℝ I)) topIso
    (LinearIsometryEquiv.measurePreserving
      (topIso.trans (stdOrthonormalBasis ℝ ↥(⊤ : Submodule ℝ (EuclideanSpace ℝ I))).repr))
  have hset : {x : EuclideanSpace ℝ I | (topIso x : EuclideanSpace ℝ I) ∈ cubeOn I} = cubeOn I :=
    rfl
  rw [← heq, hset, cubeOn_vol]

/-- Coordinate representation of `delEquiv` in orthonormal bases of `W` and `W.map delCoord`. -/
def delCoordMap {N : ℕ} {I : Finset (Fin N)}
    (W : Submodule ℝ (EuclideanSpace ℝ I)) {i₀ : Fin N} (hi₀ : i₀ ∈ I)
    (hpos : 0 < normalWeight W i₀) :
    EuclideanSpace ℝ (Fin (Module.finrank ℝ ↥W)) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin (Module.finrank ℝ ↥W)) :=
  let b := stdOrthonormalBasis ℝ ↥W
  let b' := (stdOrthonormalBasis ℝ ↥(W.map (delCoord hi₀))).reindex
    (finCongr (finrank_map_delCoord W hi₀ hpos))
  b'.repr.toLinearEquiv.toLinearMap ∘ₗ
    (delEquiv W hi₀ hpos).toLinearMap ∘ₗ
    b.repr.symm.toLinearEquiv.toLinearMap

/-- Line 1138: the volume Jacobian `|det(delCoordMap)|` equals `√τ` where `τ = normalWeight W i₀`. -/
theorem abs_det_delCoordMap {N : ℕ} {I : Finset (Fin N)}
    (W : Submodule ℝ (EuclideanSpace ℝ I)) {i₀ : Fin N} (hi₀ : i₀ ∈ I)
    (hpos : 0 < normalWeight W i₀) :
    |LinearMap.det (delCoordMap W hi₀ hpos)| = √(normalWeight W i₀) := by
  let m := Module.finrank ℝ ↥W
  let b : OrthonormalBasis (Fin m) ℝ ↥W := stdOrthonormalBasis ℝ ↥W
  let b' : OrthonormalBasis (Fin m) ℝ ↥(W.map (delCoord hi₀)) :=
    (stdOrthonormalBasis ℝ ↥(W.map (delCoord hi₀))).reindex
      (finCongr (finrank_map_delCoord W hi₀ hpos))
  let L := delCoordMap W hi₀ hpos
  let M : Matrix (Fin m) (Fin m) ℝ := Matrix.toEuclideanLin.symm L
  have hML : M.toEuclideanLin = L := Matrix.toEuclideanLin.apply_symm_apply L
  have hdetL : LinearMap.det L = M.det := by
    rw [← hML]
    exact LinearMap.det_toLpLin 2 M
  let v : Fin m → ℝ := fun r => (b r : EuclideanSpace ℝ I) ⟨i₀, hi₀⟩
  have hgram : Mᵀ * M = 1 - Matrix.vecMulVec v v := by
    ext r s
    rw [← inner_toEuclideanLin_single M r s, hML]
    have hLr : L (EuclideanSpace.single r (1 : ℝ)) = b'.repr (delEquiv W hi₀ hpos (b r)) := by
      simp only [L, delCoordMap, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
        LinearIsometryEquiv.coe_toLinearEquiv]
      congr 2
      exact b.repr_symm_single r
    have hLs : L (EuclideanSpace.single s (1 : ℝ)) = b'.repr (delEquiv W hi₀ hpos (b s)) := by
      simp only [L, delCoordMap, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
        LinearIsometryEquiv.coe_toLinearEquiv]
      congr 2
      exact b.repr_symm_single s
    rw [hLr, hLs, b'.repr.inner_map_map]
    change ⟪delCoord hi₀ (b r : EuclideanSpace ℝ I), delCoord hi₀ (b s : EuclideanSpace ℝ I)⟫ = _
    rw [inner_delCoord hi₀]
    have hbrs : ⟪(b r : EuclideanSpace ℝ I), (b s : EuclideanSpace ℝ I)⟫ =
        if r = s then 1 else 0 := by
      change ⟪b r, b s⟫ = _
      exact b.inner_eq_ite r s
    rw [hbrs]
    simp [Matrix.one_apply, Matrix.vecMulVec_apply, v]
  have hv_sq : ∑ r : Fin m, v r ^ 2 = 1 - normalWeight W i₀ := by
    have hpw : projWeight W i₀ = ∑ r : Fin m, v r ^ 2 := by
      simp only [projWeight, hi₀, ↓reduceDIte, v, b]
      exact norm_starProjection_single_sq W ⟨i₀, hi₀⟩
    linarith [projWeight_add_normalWeight W hi₀]
  have hdet_sq : (LinearMap.det L) ^ 2 = normalWeight W i₀ := by
    calc
      (LinearMap.det L) ^ 2 = Mᵀ.det * M.det := by
        rw [hdetL, Matrix.det_transpose, sq]
      _ = (Mᵀ * M).det := (Matrix.det_mul Mᵀ M).symm
      _ = normalWeight W i₀ := by
        rw [hgram, det_one_sub_vecMulVec, hv_sq]
        ring
  rw [← hdet_sq, Real.sqrt_sq_eq_abs]

/-- Deleting a coordinate of normal weight `τ > 0` satisfies
`√τ * subVol W ≤ subVol (W.map delCoord)`. -/
theorem sqrt_normalWeight_mul_subVol_le {N : ℕ} {I : Finset (Fin N)}
    (W : Submodule ℝ (EuclideanSpace ℝ I)) {i₀ : Fin N} (hi₀ : i₀ ∈ I)
    (hpos : 0 < normalWeight W i₀) :
    √(normalWeight W i₀) * subVol W ≤ subVol (W.map (delCoord hi₀)) := by
  let W' := W.map (delCoord hi₀)
  let m := Module.finrank ℝ ↥W
  let b : OrthonormalBasis (Fin m) ℝ ↥W := stdOrthonormalBasis ℝ ↥W
  let b' : OrthonormalBasis (Fin m) ℝ ↥W' :=
    (stdOrthonormalBasis ℝ ↥W').reindex (finCongr (finrank_map_delCoord W hi₀ hpos))
  let L := delCoordMap W hi₀ hpos
  let S' : Set (EuclideanSpace ℝ (Fin m)) :=
    {y | (b'.repr.symm y : EuclideanSpace ℝ (I.erase i₀)) ∈ cubeOn (I.erase i₀)}
  have hS'_vol : volume.real S' = subVol W' :=
    subVol_eq_of_fin_isometry W' b'.repr.symm
  have hS'_fin : volume S' ≠ ⊤ := by
    let φ := b'.repr.symm.trans (stdOrthonormalBasis ℝ ↥W').repr
    have hpre : S' = φ ⁻¹' (subSection W') := by ext y; simp [S', φ, subSection]
    rw [hpre, (LinearIsometryEquiv.measurePreserving φ).measure_preimage
      (subSection_isClosed W').measurableSet.nullMeasurableSet]
    exact (subSection_isCompact W').measure_lt_top.ne
  have himg_sub : L '' (subSection W) ⊆ S' := by
    rintro _ ⟨x, hx, rfl⟩
    have hLx : b'.repr.symm (L x) = delEquiv W hi₀ hpos (b.repr.symm x) :=
      b'.repr.symm_apply_apply (delEquiv W hi₀ hpos (b.repr.symm x))
    change (b'.repr.symm (L x) : EuclideanSpace ℝ (I.erase i₀)) ∈ cubeOn (I.erase i₀)
    rw [hLx]
    exact delEquiv_mem_cubeOn W hi₀ hpos hx
  have hmeas_le : volume (L '' (subSection W)) ≤ volume S' :=
    measure_mono himg_sub
  rw [Measure.addHaar_image_linearMap volume L (subSection W)] at hmeas_le
  have hreal_le := ENNReal.toReal_mono hS'_fin hmeas_le
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _), abs_det_delCoordMap] at hreal_le
  rw [← hS'_vol]
  exact hreal_le

/-- Line 1159 (single step): deleting a coordinate with `normalWeight W i₀ ≥ 0.02`
increases volume by at most a factor of `10`: `subVol W ≤ 10 * subVol (W.map delCoord)`. -/
theorem subVol_le_ten_mul_of_threshold {N : ℕ} {I : Finset (Fin N)}
    (W : Submodule ℝ (EuclideanSpace ℝ I)) {i₀ : Fin N} (hi₀ : i₀ ∈ I)
    (hτ : (0.02 : ℝ) ≤ normalWeight W i₀) :
    subVol W ≤ 10 * subVol (W.map (delCoord hi₀)) := by
  have hpos : 0 < normalWeight W i₀ := by linarith
  have hsqrt_pos : 0 < √(normalWeight W i₀) := Real.sqrt_pos.mpr hpos
  have hjac := sqrt_normalWeight_mul_subVol_le W hi₀ hpos
  have hdiv : subVol W ≤ (1 / √(normalWeight W i₀)) * subVol (W.map (delCoord hi₀)) := by
    rw [one_div, inv_mul_eq_div, le_div_iff₀' hsqrt_pos]
    exact hjac
  have h10 := inv_sqrt_le_ten hτ
  have hvol_nn : 0 ≤ subVol (W.map (delCoord hi₀)) := (subVol_pos _).le
  exact hdiv.trans (mul_le_mul_of_nonneg_right h10 hvol_nn)

/-! ### Inductive coordinate deletion and orthonormal row-matrix realization -/

private theorem exists_deleted_subspace_aux {N : ℕ} :
    ∀ (c : ℕ) (I : Finset (Fin N)) (W : Submodule ℝ (EuclideanSpace ℝ I)),
      I.card ≤ c →
      ∃ (I' : Finset (Fin N)) (_hsub : I' ⊆ I) (W' : Submodule ℝ (EuclideanSpace ℝ I')),
        Module.finrank ℝ ↥W' = Module.finrank ℝ ↥W ∧
        Module.finrank ℝ ↥W'ᗮ + (I \ I').card = Module.finrank ℝ ↥Wᗮ ∧
        (∀ i : Fin N, normalWeight W' i ≤ (0.02 : ℝ)) ∧
        (∀ i : Fin N, normalWeight W' i ≤ normalWeight W i) ∧
        (∀ i ∈ I \ I', (0.02 : ℝ) < normalWeight W i) ∧
        subVol W ≤ (10 : ℝ) ^ (I \ I').card * subVol W' := by
  intro c
  induction c with
  | zero =>
    intro I W hc
    have hI0 : I = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hc)
    refine ⟨I, Finset.Subset.rfl, W, rfl, ?_, ?_, fun _ => le_rfl, ?_, ?_⟩
    · simp
    · intro i
      have hi : i ∉ I := by simp [hI0]
      unfold normalWeight
      rw [projWeight_of_notMem _ hi]
      norm_num
    · intro i hi
      simp at hi
    · simp
  | succ c ih =>
    intro I W hc
    by_cases hex : ∃ i₀ ∈ I, (0.02 : ℝ) < normalWeight W i₀
    · obtain ⟨i₀, hi₀, hgt⟩ := hex
      have hcard_erase : (I.erase i₀).card ≤ c := by
        have h1 := Finset.card_erase_add_one hi₀
        omega
      let W₁ := W.map (delCoord hi₀)
      obtain ⟨I', hsub₁, W', hdim₁, hcodim₁, hsmall', hmono₁, hbad₁, hvol₁⟩ :=
        ih (I.erase i₀) W₁ hcard_erase
      have hsub : I' ⊆ I := hsub₁.trans (Finset.erase_subset i₀ I)
      have hi₀_not_I' : i₀ ∉ I' := fun h => Finset.notMem_erase i₀ I (hsub₁ h)
      have hi₀_not_D₁ : i₀ ∉ (I.erase i₀) \ I' :=
        fun h => Finset.notMem_erase i₀ I (Finset.mem_sdiff.mp h).1
      have hsdiff_eq : I \ I' = insert i₀ ((I.erase i₀) \ I') := by
        ext x
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
        constructor
        · rintro ⟨hxI, hxI'⟩
          by_cases hx : x = i₀
          · exact Or.inl hx
          · exact Or.inr ⟨⟨hx, hxI⟩, hxI'⟩
        · rintro (rfl | ⟨⟨_, hxI⟩, hxI'⟩)
          · exact ⟨hi₀, hi₀_not_I'⟩
          · exact ⟨hxI, hxI'⟩
      have hcard_D : (I \ I').card = ((I.erase i₀) \ I').card + 1 := by
        rw [hsdiff_eq, Finset.card_insert_of_notMem hi₀_not_D₁]
      have hpos : 0 < normalWeight W i₀ := by linarith
      refine ⟨I', hsub, W', ?_, ?_, hsmall', ?_, ?_, ?_⟩
      · exact hdim₁.trans (finrank_map_delCoord W hi₀ hpos)
      · rw [hcard_D, ← add_assoc, hcodim₁]
        exact finrank_orthogonal_map_delCoord W hi₀ hpos
      · intro i
        exact (hmono₁ i).trans (normalWeight_map_delCoord_le W hi₀ i)
      · intro i hi
        rw [hsdiff_eq, Finset.mem_insert] at hi
        rcases hi with rfl | hi₁
        · exact hgt
        · exact (hbad₁ i hi₁).trans_le (normalWeight_map_delCoord_le W hi₀ i)
      · calc
          subVol W ≤ 10 * subVol W₁ := subVol_le_ten_mul_of_threshold W hi₀ hgt.le
          _ ≤ 10 * ((10 : ℝ) ^ ((I.erase i₀) \ I').card * subVol W') :=
            mul_le_mul_of_nonneg_left hvol₁ (by norm_num)
          _ = (10 : ℝ) ^ (I \ I').card * subVol W' := by
            rw [hcard_D, pow_succ']
            ring
    · refine ⟨I, Finset.Subset.rfl, W, rfl, ?_, ?_, fun _ => le_rfl, ?_, ?_⟩
      · simp
      · intro i
        by_cases hi : i ∈ I
        · by_contra! hgt
          exact hex ⟨i, hi, hgt⟩
        · unfold normalWeight
          rw [projWeight_of_notMem _ hi]
          norm_num
      · intro i hi
        simp at hi
      · simp

/-- Full iterative coordinate deletion at threshold `0.02`: starting from `(I, W)`, repeatedly
deleting coordinates of normal weight `> 0.02` produces `(I', W')` with `I' ⊆ I`, unchanged
subspace dimension, codimension reduced by `(I \ I').card`, all remaining normal weights `≤ 0.02`
and bounded by the initial weights, every deleted coordinate having initial weight `> 0.02`,
and `subVol W ≤ 10^l * subVol W'`. -/
theorem exists_deleted_subspace {N : ℕ} (I : Finset (Fin N))
    (W : Submodule ℝ (EuclideanSpace ℝ I)) :
    ∃ (I' : Finset (Fin N)) (_hsub : I' ⊆ I) (W' : Submodule ℝ (EuclideanSpace ℝ I')),
      Module.finrank ℝ ↥W' = Module.finrank ℝ ↥W ∧
      Module.finrank ℝ ↥W'ᗮ + (I \ I').card = Module.finrank ℝ ↥Wᗮ ∧
      (∀ i : Fin N, normalWeight W' i ≤ (0.02 : ℝ)) ∧
      (∀ i : Fin N, normalWeight W' i ≤ normalWeight W i) ∧
      (∀ i ∈ I \ I', (0.02 : ℝ) < normalWeight W i) ∧
      subVol W ≤ (10 : ℝ) ^ (I \ I').card * subVol W' :=
  exists_deleted_subspace_aux I.card I W le_rfl

/-- If `W' ≤ ℝ^{I'}` has positive codimension and all normal weights `< 1`, then `W'` also has
positive dimension, so `0 < codim(W') < |I'|`. -/
theorem finrank_pos_of_orthogonal_pos_of_normalWeight_lt_one {N : ℕ} {I' : Finset (Fin N)}
    (W' : Submodule ℝ (EuclideanSpace ℝ I'))
    (hk' : 0 < Module.finrank ℝ ↥W'ᗮ)
    (hlt : ∀ i : Fin N, normalWeight W' i < 1) :
    0 < Module.finrank ℝ ↥W' ∧ Module.finrank ℝ ↥W'ᗮ < I'.card := by
  have hsum : Module.finrank ℝ ↥W' + Module.finrank ℝ ↥W'ᗮ = I'.card := by
    rw [Submodule.finrank_add_finrank_orthogonal, finrank_euclideanSpace, Fintype.card_coe]
  have hn_pos : 0 < Module.finrank ℝ ↥W' := by
    by_contra! hn0
    have h0 : Module.finrank ℝ ↥W' = 0 := Nat.eq_zero_of_le_zero hn0
    have hcard_pos : 0 < I'.card := by omega
    obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp hcard_pos
    have hWbot : W' = ⊥ := Submodule.finrank_eq_zero.mp h0
    have hWtop : W'ᗮ = ⊤ := by rw [hWbot, Submodule.bot_orthogonal_eq_top]
    have hnw1 : normalWeight W' i₀ = 1 := by
      simp [normalWeight, projWeight, hi₀, hWtop, Submodule.starProjection_top,
        EuclideanSpace.single, PiLp.norm_single]
    linarith [hlt i₀]
  exact ⟨hn_pos, by omega⟩

/-- Upper volume bound of Proposition 2.1 (`prop:volume`, §2.3) stated directly for standard
`k × N` orthonormal row matrices (`0 < k < N`, `A * Aᵀ = 1`) with normal weights `≤ 0.02`. -/
def UpperVolumeBound (C₀ : ℝ) : Prop :=
  ∀ {N' k' : ℕ} (_hk : 0 < k') (_hdim : k' < N')
    (A : Matrix (Fin k') (Fin N') ℝ) (_hrows : A * Aᵀ = 1)
    (_hm : ∀ j : Fin N', (Aᵀ * A) j j ≤ (0.02 : ℝ))
    (coord : EuclideanSpace ℝ (Fin (N' - k')) ≃ₗᵢ[ℝ] LinearMap.ker A.toEuclideanLin),
    volCorrection
      (volume.real {x : EuclideanSpace ℝ (Fin (N' - k')) |
        ∀ j : Fin N', |(coord x : EuclideanSpace ℝ (Fin N')) j| ≤ 1})
      (N' - k') k' ≤
    -(0.3 : ℝ) * (∑ j : Fin N', ((Aᵀ * A) j j) ^ 2) +
      C₀ * (∑ j : Fin N', ((Aᵀ * A) j j) ^ 3)

/-- Applying `UpperVolumeBound C₀` to any coordinate subspace `W' ≤ ℝ^{I'}` whose normal weights
are all `≤ 0.02`, including the full-cube case `finrank ℝ W'ᗮ = 0`. -/
theorem volCorrection_subVol_le_of_small_weights {N : ℕ} {I' : Finset (Fin N)}
    (W' : Submodule ℝ (EuclideanSpace ℝ I')) {C₀ : ℝ}
    (hupper : UpperVolumeBound C₀)
    (hsmall : ∀ i : Fin N, normalWeight W' i ≤ (0.02 : ℝ)) :
    volCorrection (subVol W') (Module.finrank ℝ ↥W') (Module.finrank ℝ ↥W'ᗮ) ≤
      -(0.3 : ℝ) * (∑ i : Fin N, (normalWeight W' i) ^ 2) +
        C₀ * (∑ i : Fin N, (normalWeight W' i) ^ 3) := by
  have hsum_dim : Module.finrank ℝ ↥W' + Module.finrank ℝ ↥W'ᗮ = I'.card := by
    rw [Submodule.finrank_add_finrank_orthogonal, finrank_euclideanSpace, Fintype.card_coe]
  by_cases hk0 : Module.finrank ℝ ↥W'ᗮ = 0
  · have hWperp : W'ᗮ = ⊥ := Submodule.finrank_eq_zero.mp hk0
    have hWtop : W' = ⊤ := Submodule.orthogonal_eq_bot_iff.mp hWperp
    have hn_eq : Module.finrank ℝ ↥W' = I'.card := by omega
    rw [hk0, hn_eq]
    subst hWtop
    rw [subVol_top I', volCorrection_full_cube]
    simp [normalWeight_top]
  · have hk_pos : 0 < Module.finrank ℝ ↥W'ᗮ := Nat.pos_of_ne_zero hk0
    have hlt1 : ∀ i : Fin N, normalWeight W' i < 1 := fun i =>
      lt_of_le_of_lt (hsmall i) (by norm_num)
    have hdims := finrank_pos_of_orthogonal_pos_of_normalWeight_lt_one W' hk_pos hlt1
    let N' := I'.card
    let k' := Module.finrank ℝ ↥W'ᗮ
    let n' := Module.finrank ℝ ↥W'
    have hn'_eq : n' = N' - k' := by omega
    let eI' : Fin N' ≃ ↥I' := (Fintype.equivFinOfCardEq (Fintype.card_coe I')).symm
    let b_perp : OrthonormalBasis (Fin k') ℝ ↥W'ᗮ := stdOrthonormalBasis ℝ ↥W'ᗮ
    let A' : Matrix (Fin k') (Fin N') ℝ :=
      Matrix.of (fun r j => (b_perp r : EuclideanSpace ℝ I') (eI' j))
    have hrows : A' * A'ᵀ = 1 := by
      ext r s
      rw [Matrix.mul_apply, Matrix.one_apply]
      simp only [A', Matrix.of_apply, Matrix.transpose_apply]
      rw [eI'.sum_comp (fun u : ↥I' => (b_perp r : EuclideanSpace ℝ I') u *
        (b_perp s : EuclideanSpace ℝ I') u)]
      have hinner : ∑ u : ↥I', (b_perp r : EuclideanSpace ℝ I') u *
          (b_perp s : EuclideanSpace ℝ I') u = ⟪b_perp r, b_perp s⟫ := by
        change _ = ⟪(b_perp r : EuclideanSpace ℝ I'), (b_perp s : EuclideanSpace ℝ I')⟫
        rw [PiLp.inner_apply]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [Real.inner_apply, mul_comm]
      rw [hinner, b_perp.inner_eq_ite r s]
    have hdiag : ∀ j : Fin N', (A'ᵀ * A') j j = normalWeight W' (eI' j).1 := by
      intro j
      rw [Matrix.mul_apply]
      simp only [A', Matrix.of_apply, Matrix.transpose_apply, ← sq]
      have hsq := norm_starProjection_single_sq W'ᗮ (eI' j)
      simp only [normalWeight, projWeight, (eI' j).2, ↓reduceDIte]
      exact hsq.symm
    have hsum_pow : ∀ {p : ℕ}, p ≠ 0 →
        ∑ j : Fin N', ((A'ᵀ * A') j j) ^ p = ∑ i : Fin N, (normalWeight W' i) ^ p := by
      intro p hp
      simp_rw [hdiag]
      rw [eI'.sum_comp (fun u : ↥I' => (normalWeight W' u.1) ^ p)]
      have hatt : ∑ u : ↥I', (normalWeight W' u.1) ^ p =
          ∑ i ∈ I', (normalWeight W' i) ^ p := by
        have huniv : (Finset.univ : Finset ↥I') = I'.attach := by ext ⟨x, hx⟩; simp
        change ∑ u ∈ (Finset.univ : Finset ↥I'), (normalWeight W' u.1) ^ p = _
        rw [huniv, Finset.sum_attach I' (fun i => (normalWeight W' i) ^ p)]
      rw [hatt]
      refine Finset.sum_subset (Finset.subset_univ I') ?_
      intro i _ hi
      unfold normalWeight
      rw [projWeight_of_notMem _ hi, zero_pow hp]
    let isoI' : EuclideanSpace ℝ I' ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin N') :=
      { toFun := fun z => WithLp.toLp 2 (fun j => z (eI' j))
        invFun := fun x => WithLp.toLp 2 (fun u => x (eI'.symm u))
        left_inv := fun z => by ext u; simp
        right_inv := fun x => by ext j; simp
        map_add' := fun _ _ => by ext j; rfl
        map_smul' := fun _ _ => by ext j; rfl
        norm_map' := fun z => by
          apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
          rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
          exact eI'.sum_comp (fun u : ↥I' => (z u) ^ 2) }
    have hmem_ker : ∀ z : EuclideanSpace ℝ I',
        isoI' z ∈ LinearMap.ker A'.toEuclideanLin ↔ z ∈ W' := by
      intro z
      rw [LinearMap.mem_ker]
      have hAz : ∀ r : Fin k',
          (A'.toEuclideanLin (isoI' z)) r = ⟪(b_perp r : EuclideanSpace ℝ I'), z⟫ := by
        intro r
        change (A' *ᵥ (isoI' z).ofLp) r = _
        rw [Matrix.mulVec, dotProduct]
        simp only [A', Matrix.of_apply]
        change (∑ j : Fin N', (b_perp r : EuclideanSpace ℝ I') (eI' j) * z (eI' j)) = _
        rw [eI'.sum_comp (fun u : ↥I' => (b_perp r : EuclideanSpace ℝ I') u * z u),
          PiLp.inner_apply]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [Real.inner_apply, mul_comm]
      constructor
      · intro hker
        have hproj0 : W'ᗮ.orthogonalProjectionOnto z = 0 := by
          have hnorm_sq : ‖W'ᗮ.orthogonalProjectionOnto z‖ ^ 2 = 0 := by
            rw [← b_perp.sum_sq_norm_inner_right (W'ᗮ.orthogonalProjectionOnto z)]
            refine Finset.sum_eq_zero fun r _ => ?_
            have hin : ⟪b_perp r, W'ᗮ.orthogonalProjectionOnto z⟫ =
                ⟪(b_perp r : EuclideanSpace ℝ I'), z⟫ := by
              have h0 : ⟪z - W'ᗮ.starProjection z, (b_perp r : EuclideanSpace ℝ I')⟫ = 0 :=
                W'ᗮ.starProjection_inner_eq_zero z (b_perp r) (b_perp r).2
              rw [inner_sub_left] at h0
              change ⟪(b_perp r : EuclideanSpace ℝ I'), W'ᗮ.starProjection z⟫ = _
              rw [real_inner_comm (W'ᗮ.starProjection z), real_inner_comm z]
              linarith
            have hr0 : (A'.toEuclideanLin (isoI' z)) r = 0 := by rw [hker]; rfl
            rw [hin, ← hAz r, hr0, norm_zero]
            norm_num
          exact norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm_sq)
        have hz_mem : z ∈ W'ᗮᗮ := Submodule.orthogonalProjectionOnto_eq_zero_iff.mp hproj0
        rwa [W'.orthogonal_orthogonal] at hz_mem
      · intro hzW'
        ext r
        change (A'.toEuclideanLin (isoI' z)) r = 0
        rw [hAz r, real_inner_comm]
        exact (Submodule.mem_orthogonal W' (b_perp r : EuclideanSpace ℝ I')).mp
          (b_perp r).2 z hzW'
    let isoW' : ↥W' ≃ₗᵢ[ℝ] LinearMap.ker A'.toEuclideanLin :=
      { toFun := fun w => ⟨isoI' w.1, (hmem_ker w.1).mpr w.2⟩
        invFun := fun v => ⟨isoI'.symm v.1, (hmem_ker (isoI'.symm v.1)).mp (by simp [v.2])⟩
        left_inv := fun w => Subtype.ext (isoI'.symm_apply_apply w.1)
        right_inv := fun v => Subtype.ext (isoI'.apply_symm_apply v.1)
        map_add' := fun w₁ w₂ => Subtype.ext (isoI'.map_add w₁.1 w₂.1)
        map_smul' := fun c w => Subtype.ext (isoI'.map_smul c w.1)
        norm_map' := fun w => isoI'.norm_map w.1 }
    let bW' : OrthonormalBasis (Fin (N' - k')) ℝ ↥W' :=
      (stdOrthonormalBasis ℝ ↥W').reindex (finCongr hn'_eq)
    let coord' : EuclideanSpace ℝ (Fin (N' - k')) ≃ₗᵢ[ℝ] LinearMap.ker A'.toEuclideanLin :=
      bW'.repr.symm.trans isoW'
    have hm' : ∀ j : Fin N', (A'ᵀ * A') j j ≤ (0.02 : ℝ) := fun j => by
      rw [hdiag j]
      exact hsmall (eI' j).1
    have hvol_eq :
        volume.real {x : EuclideanSpace ℝ (Fin (N' - k')) |
          ∀ j : Fin N', |(coord' x : EuclideanSpace ℝ (Fin N')) j| ≤ 1} = subVol W' := by
      have hset :
          {x : EuclideanSpace ℝ (Fin (N' - k')) |
            ∀ j : Fin N', |(coord' x : EuclideanSpace ℝ (Fin N')) j| ≤ 1} =
          {x : EuclideanSpace ℝ (Fin (N' - k')) |
            (bW'.repr.symm x : EuclideanSpace ℝ I') ∈ cubeOn I'} := by
        ext x
        simp only [cubeOn]
        constructor
        · intro hx u
          have h := hx (eI'.symm u)
          simpa [coord', isoW', isoI'] using h
        · intro hx j
          simpa [coord', isoW', isoI'] using hx (eI' j)
      rw [hset]
      exact subVol_eq_of_fin_isometry W' bW'.repr.symm
    have hbound := hupper hk_pos hdims.2 A' hrows hm' coord'
    rw [hvol_eq, ← hn'_eq, hsum_pow (by decide : (2 : ℕ) ≠ 0),
      hsum_pow (by decide : (3 : ℕ) ≠ 0)] at hbound
    exact hbound

/-- Geometric equation `(eq:det-deletion)` for concrete subspaces `E ≤ H ≤ ℝ^N`:
starting from `H ⊓ Eᗮ`, executing the coordinate-deletion algorithm at threshold `0.02`,
and applying `UpperVolumeBound C₀` yields `V_{K'} ≤ -0.30 δ + delConst C₀ C_d * (m * δ)`. -/
theorem det_deletion_subspace {N : ℕ}
    (H E : Submodule ℝ (EuclideanSpace ℝ (Finset.univ : Finset (Fin N))))
    (hEH : E ≤ H) {m δ C₀ C_d : ℝ}
    (hC₀ : 0 ≤ C₀)
    (hupper : UpperVolumeBound C₀)
    (hρm : ∀ i : Fin N, normalWeight H i ≤ m)
    (hm1 : m ≤ 1)
    (hδ : ∑ i : Fin N, (normalWeight H i) ^ 2 = δ)
    (hd_bound : (Module.finrank ℝ ↥E : ℝ) ≤ C_d * (m * δ)) :
    volCorrection (subVol (H ⊓ Eᗮ))
      (Module.finrank ℝ ↥H - Module.finrank ℝ ↥E)
      (Module.finrank ℝ ↥Hᗮ + Module.finrank ℝ ↥E) ≤
      -(0.3 : ℝ) * δ + delConst C₀ C_d * (m * δ) := by
  let u : Finset (Fin N) := Finset.univ
  obtain ⟨I', hsub, W', hdimW', hcodimW', hsmall', hmono', hbad', hvol'⟩ :=
    exists_deleted_subspace u (H ⊓ Eᗮ)
  let D := u \ I'
  have hdim_HE : Module.finrank ℝ ↥(H ⊓ Eᗮ) = Module.finrank ℝ ↥H - Module.finrank ℝ ↥E := by
    have h := finrank_inf_orthogonal_add hEH
    omega
  have hcodim_HE : Module.finrank ℝ ↥(H ⊓ Eᗮ)ᗮ =
      Module.finrank ℝ ↥Hᗮ + Module.finrank ℝ ↥E :=
    finrank_orthogonal_inf_orthogonal hEH
  have hdim_W' : Module.finrank ℝ ↥W' = Module.finrank ℝ ↥H - Module.finrank ℝ ↥E :=
    hdimW'.trans hdim_HE
  have hsum_codim : Module.finrank ℝ ↥W'ᗮ + D.card =
      Module.finrank ℝ ↥Hᗮ + Module.finrank ℝ ↥E :=
    hcodimW'.trans hcodim_HE
  have hcodim_W' : Module.finrank ℝ ↥W'ᗮ =
      Module.finrank ℝ ↥Hᗮ + Module.finrank ℝ ↥E - D.card := by
    omega
  have hl_le : D.card ≤ Module.finrank ℝ ↥Hᗮ + Module.finrank ℝ ↥E := by
    omega
  have hvol_upper := volCorrection_subVol_le_of_small_weights W' hupper hsmall'
  rw [hdim_W', hcodim_W'] at hvol_upper
  refine det_deletion_bound u D (normalWeight H) (projWeight E) (normalWeight W')
    (Finset.subset_univ D) hC₀
    (fun i _ => normalWeight_nonneg H i)
    (fun i _ => hρm i) hm1 hδ
    (fun i _ => projWeight_nonneg E i)
    (fun i _ => normalWeight_nonneg W' i)
    (fun i _ => normalWeight_le_one W' i)
    (fun i _ => (hmono' i).trans_eq (normalWeight_inf_orthogonal hEH i))
    (fun i hi => by
      have h := hbad' i hi
      rwa [normalWeight_inf_orthogonal hEH i] at h)
    (sum_normalWeight H)
    (sum_projWeight E)
    (by
      rw [sum_normalWeight W', hcodim_W', Nat.cast_sub hl_le, Nat.cast_add])
    (subVol_pos (H ⊓ Eᗮ))
    hl_le
    hvol'
    hvol_upper
    hd_bound

/-- End-to-end geometric `Proposition prop:remove` for concrete subspaces
`E ≤ H ≤ ℝ^N`, deriving `(eq:det-deletion)` via coordinate deletion from `UpperVolumeBound C₀`. -/
theorem prop_remove_subspace {N : ℕ} {ι : Type*}
    (H E : Submodule ℝ (EuclideanSpace ℝ (Finset.univ : Finset (Fin N))))
    (hEH : E ≤ H) (s : Finset ι) (lam : ι → ℝ)
    {D_inertia m m₀ δ C₀ C_d C_R : ℝ}
    (hC₀ : 0 ≤ C₀) (hCd : 0 ≤ C_d)
    (hupper : UpperVolumeBound C₀)
    (hρm : ∀ i : Fin N, normalWeight H i ≤ m)
    (hm_m₀ : m ≤ m₀) (hm₀_1 : m₀ ≤ 1)
    (hδ_eq : ∑ i : Fin N, (normalWeight H i) ^ 2 = δ)
    (hpos : ∀ i ∈ s, 0 < lam i)
    (htrace : ∑ i ∈ s, (1 - 3 * lam i) = D_inertia - (Module.finrank ℝ ↥Hᗮ : ℝ))
    (hcard_E : (s.filter (fun i => lam i < 1 / 6)).card = Module.finrank ℝ ↥E)
    (hentropy : -log (∏ i ∈ s.filter (fun i => lam i < 1 / 6), (3 * lam i)) ≤
      2 * log (subVol (H ⊓ Eᗮ) / subVol H) +
        (Module.finrank ℝ ↥E : ℝ) * log (2 * π * exp 1 / 3))
    (hd_bound : (Module.finrank ℝ ↥E : ℝ) ≤ C_d * (m * δ))
    (hR : ∑ i ∈ s.filter (fun i => 1 / 6 ≤ lam i), eigLoss (lam i) ≤ C_R * δ) :
    2 * log (subVol H / (2 : ℝ) ^ (Module.finrank ℝ ↥H)) -
      log (∏ i ∈ s, (3 * lam i)) ≤
      (Module.finrank ℝ ↥Hᗮ : ℝ) * log (6 / π) + D_inertia - (Module.finrank ℝ ↥Hᗮ : ℝ) +
        ((delConst C₀ C_d + C_d / 2) * m₀ + C_R) * δ := by
  have hm1 : m ≤ 1 := hm_m₀.trans hm₀_1
  have hδ_nn : 0 ≤ δ := by
    rw [← hδ_eq]
    exact Finset.sum_nonneg fun i _ => sq_nonneg _
  have hdel := det_deletion_subspace H E hEH hC₀ hupper hρm hm1 hδ_eq hd_bound
  have hd_le_n : (s.filter (fun i => lam i < 1 / 6)).card ≤ Module.finrank ℝ ↥H := by
    rw [hcard_E]
    have h := finrank_inf_orthogonal_add hEH
    omega
  have hentropy' : -log (∏ i ∈ s.filter (fun i => lam i < 1 / 6), (3 * lam i)) ≤
      2 * log (subVol (H ⊓ Eᗮ) / subVol H) +
        ((s.filter (fun i => lam i < 1 / 6)).card : ℝ) * log (2 * π * exp 1 / 3) := by
    rwa [hcard_E]
  have hdel' : volCorrection (subVol (H ⊓ Eᗮ))
      (Module.finrank ℝ ↥H - (s.filter (fun i => lam i < 1 / 6)).card)
      (Module.finrank ℝ ↥Hᗮ + (s.filter (fun i => lam i < 1 / 6)).card) ≤
      -(0.3 : ℝ) * δ + delConst C₀ C_d * (m * δ) := by
    rwa [hcard_E]
  have hd_bound' : ((s.filter (fun i => lam i < 1 / 6)).card : ℝ) ≤ C_d * (m * δ) := by
    rwa [hcard_E]
  exact prop_remove_of_deletion s lam hpos htrace (subVol_pos H) (subVol_pos (H ⊓ Eᗮ))
    hd_le_n hentropy' hdel' hd_bound' hR hm_m₀ hδ_nn (delConst_nonneg hC₀ hCd) hCd

/-- End-to-end geometric `Theorem th:det` for concrete subspaces
`E ≤ H ≤ ℝ^N`, combining `th:volume`, coordinate-deletion `(eq:det-deletion)`,
`(eq:det-missing)` and `(eq:det-rem)`. -/
theorem thm_det_subspace {N : ℕ} {ι : Type*}
    (H E : Submodule ℝ (EuclideanSpace ℝ (Finset.univ : Finset (Fin N))))
    (hEH : E ≤ H) (s : Finset ι) (lam : ι → ℝ)
    {D_inertia m δ C₀ C_vol C_d C_rem : ℝ}
    (hC₀ : 0 ≤ C₀) (hCd : 0 ≤ C_d)
    (hupper : UpperVolumeBound C₀)
    (hρm : ∀ i : Fin N, normalWeight H i ≤ m)
    (hm0 : 0 ≤ m) (hm1 : m ≤ 1)
    (hδ_eq : ∑ i : Fin N, (normalWeight H i) ^ 2 = δ)
    (hpos : ∀ i ∈ s, 0 < lam i)
    (htrace : ∑ i ∈ s, (1 - 3 * lam i) = D_inertia - (Module.finrank ℝ ↥Hᗮ : ℝ))
    (hcard_E : (s.filter (fun i => lam i < 1 / 6)).card = Module.finrank ℝ ↥E)
    (hentropy : -log (∏ i ∈ s.filter (fun i => lam i < 1 / 6), (3 * lam i)) ≤
      2 * log (subVol (H ⊓ Eᗮ) / subVol H) +
        (Module.finrank ℝ ↥E : ℝ) * log (2 * π * exp 1 / 3))
    (hvol : |volCorrection (subVol H) (Module.finrank ℝ ↥H) (Module.finrank ℝ ↥Hᗮ) -
        (-(0.3 : ℝ) * δ)| ≤ C_vol * (√m * δ))
    (hd_bound : (Module.finrank ℝ ↥E : ℝ) ≤ C_d * (m * δ))
    (hrem : |(∑ i ∈ s.filter (fun i => 1 / 6 ≤ lam i), eigLoss (lam i)) - (0.18 : ℝ) * δ| ≤
      C_rem * (√m * δ)) :
    |-log (∏ i ∈ s, (3 * lam i)) -
        (D_inertia - (Module.finrank ℝ ↥Hᗮ : ℝ) + (0.18 : ℝ) * δ)| ≤
      (delConst C₀ C_d + C_vol + C_d / 2 + C_rem) * (√m * δ) := by
  have hδ_nn : 0 ≤ δ := by
    rw [← hδ_eq]
    exact Finset.sum_nonneg fun i _ => sq_nonneg _
  have hdel := det_deletion_subspace H E hEH hC₀ hupper hρm hm1 hδ_eq hd_bound
  have hd_le_n : (s.filter (fun i => lam i < 1 / 6)).card ≤ Module.finrank ℝ ↥H := by
    rw [hcard_E]
    have h := finrank_inf_orthogonal_add hEH
    omega
  have hentropy' : -log (∏ i ∈ s.filter (fun i => lam i < 1 / 6), (3 * lam i)) ≤
      2 * log (subVol (H ⊓ Eᗮ) / subVol H) +
        ((s.filter (fun i => lam i < 1 / 6)).card : ℝ) * log (2 * π * exp 1 / 3) := by
    rwa [hcard_E]
  have hdel' : volCorrection (subVol (H ⊓ Eᗮ))
      (Module.finrank ℝ ↥H - (s.filter (fun i => lam i < 1 / 6)).card)
      (Module.finrank ℝ ↥Hᗮ + (s.filter (fun i => lam i < 1 / 6)).card) ≤
      -(0.3 : ℝ) * δ + delConst C₀ C_d * (m * δ) := by
    rwa [hcard_E]
  have hd_bound' : ((s.filter (fun i => lam i < 1 / 6)).card : ℝ) ≤ C_d * (m * δ) := by
    rwa [hcard_E]
  exact thm_det_of_deletion s lam hpos htrace hm0 hm1 hδ_nn (delConst_nonneg hC₀ hCd) hCd
    (subVol_pos H) (subVol_pos (H ⊓ Eᗮ)) hd_le_n hentropy' hdel' hvol hd_bound' hrem

end SubspaceGeometry

/-! ## Pure-Mathlib Gaussian entropy bound and Prékopa–Leindler fiber peak (`eq:det-entropy`) -/

section EntropyAndFiberPeak

/-- One-dimensional centered Gaussian density of variance `σ2`. -/
def gauss1 (σ2 t : ℝ) : ℝ :=
  (1 / √(2 * π * σ2)) * exp (-(1 / (2 * σ2)) * t ^ 2)

theorem gauss1_pos {σ2 : ℝ} (hσ : 0 < σ2) (t : ℝ) : 0 < gauss1 σ2 t := by
  unfold gauss1
  have hpi : 0 < π := pi_pos
  positivity

theorem integrable_gauss1 {σ2 : ℝ} (hσ : 0 < σ2) :
    Integrable (gauss1 σ2) volume := by
  have hb : 0 < 1 / (2 * σ2) := by positivity
  exact (integrable_exp_neg_mul_sq hb).const_mul (1 / √(2 * π * σ2))

theorem integral_gauss1 {σ2 : ℝ} (hσ : 0 < σ2) :
    (∫ t : ℝ, gauss1 σ2 t) = 1 := by
  unfold gauss1
  rw [integral_const_mul, integral_gaussian (1 / (2 * σ2))]
  have hpi : 0 < π := pi_pos
  have harg : π / (1 / (2 * σ2)) = 2 * π * σ2 := by field_simp
  rw [harg]
  have hs : √(2 * π * σ2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  exact one_div_mul_cancel hs

/-- Diagonal `d`-dimensional centered Gaussian density with coordinate variances `lam r`. -/
def gaussProd {d : ℕ} (lam : Fin d → ℝ) (y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∏ r : Fin d, gauss1 (lam r) (y r)

theorem gaussProd_pos {d : ℕ} {lam : Fin d → ℝ} (hpos : ∀ r, 0 < lam r)
    (y : EuclideanSpace ℝ (Fin d)) : 0 < gaussProd lam y :=
  Finset.prod_pos fun r _ => gauss1_pos (hpos r) (y r)

theorem integrable_gaussProd {d : ℕ} {lam : Fin d → ℝ} (hpos : ∀ r, 0 < lam r) :
    Integrable (gaussProd lam) volume := by
  let gPi : (Fin d → ℝ) → ℝ := fun x => ∏ r : Fin d, gauss1 (lam r) (x r)
  have hgPi : Integrable gPi volume :=
    Integrable.fintype_prod (fun r => integrable_gauss1 (hpos r))
  have hmp := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)
  have hemb := (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm.measurableEmbedding
  exact (hmp.integrable_comp_emb hemb (g := gPi)).mpr hgPi

theorem integral_gaussProd {d : ℕ} {lam : Fin d → ℝ} (hpos : ∀ r, 0 < lam r) :
    (∫ y : EuclideanSpace ℝ (Fin d), gaussProd lam y) = 1 := by
  let gPi : (Fin d → ℝ) → ℝ := fun x => ∏ r : Fin d, gauss1 (lam r) (x r)
  have hmp := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)
  have hemb := (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm.measurableEmbedding
  calc
    (∫ y : EuclideanSpace ℝ (Fin d), gaussProd lam y)
        = ∫ x : (Fin d → ℝ), gPi x := hmp.integral_comp hemb gPi
    _ = ∏ r : Fin d, ∫ t : ℝ, gauss1 (lam r) t :=
        integral_fintype_prod_volume_eq_prod (fun r t => gauss1 (lam r) t)
    _ = ∏ _r : Fin d, (1 : ℝ) :=
        Finset.prod_congr rfl fun r _ => integral_gauss1 (hpos r)
    _ = 1 := by simp

theorem log_gaussProd_div {d : ℕ} {lam : Fin d → ℝ} {M : ℝ}
    (hpos : ∀ r, 0 < lam r) (hM : 0 < M) (y : EuclideanSpace ℝ (Fin d)) :
    log (gaussProd lam y / M) =
      (-log M - (1 / 2 : ℝ) * ∑ r : Fin d, log (2 * π * lam r)) -
        ∑ r : Fin d, (1 / (2 * lam r)) * (y r) ^ 2 := by
  have hpi : 0 < π := pi_pos
  rw [log_div (gaussProd_pos hpos y).ne' hM.ne']
  unfold gaussProd
  rw [log_prod (fun r _ => (gauss1_pos (hpos r) (y r)).ne')]
  have hterm : ∀ r : Fin d,
      log (gauss1 (lam r) (y r)) =
        -(1 / 2 : ℝ) * log (2 * π * lam r) - (1 / (2 * lam r)) * (y r) ^ 2 := by
    intro r
    have hr : 0 < lam r := hpos r
    have hsqrt_pos : 0 < √(2 * π * lam r) := Real.sqrt_pos.mpr (by positivity)
    unfold gauss1
    rw [log_mul (one_div_pos.mpr hsqrt_pos).ne' (exp_pos _).ne',
      one_div, log_inv, Real.log_sqrt (by positivity), log_exp]
    ring
  simp_rw [hterm]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
  ring

theorem mul_log_gaussProd_div_le {d : ℕ} {lam : Fin d → ℝ} {M : ℝ}
    (hpos : ∀ r, 0 < lam r) (hM : 0 < M) {fy : ℝ}
    (h0 : 0 ≤ fy) (hM_le : fy ≤ M) (y : EuclideanSpace ℝ (Fin d)) :
    fy * log (gaussProd lam y / M) ≤ gaussProd lam y - fy := by
  rcases eq_or_lt_of_le h0 with rfl | hfy
  · simp [(gaussProd_pos hpos y).le]
  · have hg : 0 < gaussProd lam y := gaussProd_pos hpos y
    have h1 : log (gaussProd lam y / M) ≤ log (gaussProd lam y / fy) :=
      Real.log_le_log (div_pos hg hM) (div_le_div_of_nonneg_left hg.le hfy hM_le)
    have h2 : log (gaussProd lam y / fy) ≤ gaussProd lam y / fy - 1 :=
      Real.log_le_sub_one_of_pos (div_pos hg hfy)
    have h3 := mul_le_mul_of_nonneg_left (h1.trans h2) hfy.le
    have h4 : fy * (gaussProd lam y / fy - 1) = gaussProd lam y - fy := by
      rw [mul_sub, mul_div_cancel₀ _ hfy.ne', mul_one]
    linarith

/-- Determinant bound from the Gaussian entropy inequality.
For any nonnegative probability density `f` on `ℝ^d` bounded above by `M > 0`
whose coordinate second moments are bounded by `lam r > 0`,
`-log (∏ r, 3 * lam r) ≤ 2 * log M + d * log (2 * π * e / 3)`. -/
theorem neg_log_prod_three_le_of_peak {d : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (lam : Fin d → ℝ) {M : ℝ}
    (hM : 0 < M) (hpos : ∀ r : Fin d, 0 < lam r)
    (hf_nn : ∀ y, 0 ≤ f y) (hf_le : ∀ y, f y ≤ M)
    (hf_int : Integrable f volume) (hf_mass : (∫ y, f y) = 1)
    (hf_sq_int : ∀ r : Fin d,
      Integrable (fun y : EuclideanSpace ℝ (Fin d) => (y r) ^ 2 * f y) volume)
    (hf_var : ∀ r : Fin d,
      (∫ y : EuclideanSpace ℝ (Fin d), (y r) ^ 2 * f y) ≤ lam r) :
    -log (∏ r : Fin d, (3 * lam r)) ≤
      2 * log M + (d : ℝ) * log (2 * π * exp 1 / 3) := by
  let c : ℝ := -log M - (1 / 2 : ℝ) * ∑ r : Fin d, log (2 * π * lam r)
  let lhs : EuclideanSpace ℝ (Fin d) → ℝ :=
    fun y => c * f y - ∑ r : Fin d, (1 / (2 * lam r)) * ((y r) ^ 2 * f y)
  let rhs : EuclideanSpace ℝ (Fin d) → ℝ := fun y => gaussProd lam y - f y
  have hlhs_eq : ∀ y, f y * log (gaussProd lam y / M) = lhs y := by
    intro y
    rw [log_gaussProd_div hpos hM y]
    simp only [lhs, c, sub_mul, mul_comm (f y), Finset.sum_mul, mul_assoc]
  have hlhs_int : Integrable lhs volume :=
    (hf_int.const_mul c).sub
      (integrable_finsetSum Finset.univ fun r _ => (hf_sq_int r).const_mul _)
  have hrhs_int : Integrable rhs volume :=
    (integrable_gaussProd hpos).sub hf_int
  have hmono : (∫ y, lhs y) ≤ ∫ y, rhs y :=
    integral_mono hlhs_int hrhs_int fun y => by
      rw [← hlhs_eq y]
      exact mul_log_gaussProd_div_le hpos hM (hf_nn y) (hf_le y) y
  have hrhs_val : (∫ y, rhs y) = 0 := by
    change (∫ y, (gaussProd lam y - f y)) = 0
    rw [integral_sub (integrable_gaussProd hpos) hf_int, integral_gaussProd hpos, hf_mass,
      sub_self]
  have hlhs_val :
      (∫ y, lhs y) =
        c - ∑ r : Fin d, (1 / (2 * lam r)) * (∫ y, (y r) ^ 2 * f y) := by
    change (∫ y, (c * f y - ∑ r : Fin d, (1 / (2 * lam r)) * ((y r) ^ 2 * f y))) = _
    rw [integral_sub (hf_int.const_mul c)
      (integrable_finsetSum Finset.univ fun r _ => (hf_sq_int r).const_mul _),
      integral_const_mul, hf_mass, mul_one,
      integral_finsetSum Finset.univ (fun r _ => (hf_sq_int r).const_mul _)]
    congr 1
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [integral_const_mul]
  have hvar_sum :
      ∑ r : Fin d, (1 / (2 * lam r)) * (∫ y, (y r) ^ 2 * f y) ≤ (d : ℝ) / 2 := by
    calc
      ∑ r : Fin d, (1 / (2 * lam r)) * (∫ y, (y r) ^ 2 * f y)
          ≤ ∑ r : Fin d, (1 / (2 * lam r)) * lam r :=
        Finset.sum_le_sum fun r _ =>
          mul_le_mul_of_nonneg_left (hf_var r) (by have := hpos r; positivity)
      _ = ∑ _r : Fin d, (1 / 2 : ℝ) := by
        refine Finset.sum_congr rfl fun r _ => ?_
        have hr : lam r ≠ 0 := (hpos r).ne'
        field_simp
      _ = (d : ℝ) / 2 := by simp; ring
  have hc_le : c - (d : ℝ) / 2 ≤ 0 := by linarith
  have hpi : 0 < π := pi_pos
  have hlog_split :
      ∑ r : Fin d, log (2 * π * lam r) =
        (d : ℝ) * log (2 * π / 3) + log (∏ r : Fin d, (3 * lam r)) := by
    rw [log_prod (fun r _ => (mul_pos (by norm_num : (0 : ℝ) < 3) (hpos r)).ne')]
    have hsplit : ∀ r : Fin d,
        log (2 * π * lam r) = log (2 * π / 3) + log (3 * lam r) := by
      intro r
      have hr : 0 < lam r := hpos r
      rw [show 2 * π * lam r = (2 * π / 3) * (3 * lam r) by ring,
        log_mul (by positivity) (by positivity)]
    simp_rw [hsplit]
    rw [Finset.sum_add_distrib]
    simp
  have hlog_const : log (2 * π * exp 1 / 3) = log (2 * π / 3) + 1 := by
    rw [show 2 * π * exp 1 / 3 = (2 * π / 3) * exp 1 by ring,
      log_mul (by positivity) (exp_pos 1).ne', log_exp]
  rw [hlog_const]
  dsimp only [c] at hc_le
  rw [hlog_split] at hc_le
  linarith

/-! ### Midpoint Prékopa–Leindler fiber peak and disintegration on `H = E ⊕⊥ (H ⊓ Eᗮ)` -/

/-- Midpoint Prékopa–Leindler inequality on Euclidean spaces (proved unconditionally in
`CubeSections.Brunn.prekopaLeindler_space` at `a = b = 1/2`). -/
def MidpointPrekopa : Prop :=
  ∀ (m : ℕ) (f g h : EuclideanSpace ℝ (Fin m) → ℝ≥0∞),
    Measurable f → Measurable g → Measurable h →
    (∀ x y, f x ^ (1 / 2 : ℝ) * g y ^ (1 / 2 : ℝ) ≤ h ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y)) →
    (∫⁻ x, f x) ^ (1 / 2 : ℝ) * (∫⁻ x, g x) ^ (1 / 2 : ℝ) ≤ ∫⁻ x, h x

/-- Translated cube fiber `{z ∈ W | e + z ∈ [-1, 1]^I}` in `stdOrthonormalBasis ℝ W` coordinates. -/
def fiberSection {N : ℕ} {I : Finset (Fin N)}
    (W : Submodule ℝ (EuclideanSpace ℝ I)) (e : EuclideanSpace ℝ I) :
    Set (EuclideanSpace ℝ (Fin (Module.finrank ℝ ↥W))) :=
  {z | e + ((stdOrthonormalBasis ℝ ↥W).repr.symm z : EuclideanSpace ℝ I) ∈ cubeOn I}

theorem fiberSection_zero {N : ℕ} {I : Finset (Fin N)}
    (W : Submodule ℝ (EuclideanSpace ℝ I)) :
    fiberSection W 0 = subSection W := by
  ext z
  simp [fiberSection, subSection]

theorem fiberSection_isClosed {N : ℕ} {I : Finset (Fin N)}
    (W : Submodule ℝ (EuclideanSpace ℝ I)) (e : EuclideanSpace ℝ I) :
    IsClosed (fiberSection W e) :=
  (cubeOn_isClosed I).preimage
    (continuous_const.add (continuous_subtypeVal.comp (stdOrthonormalBasis ℝ ↥W).repr.symm.continuous))

theorem fiberSection_neg_preimage {N : ℕ} {I : Finset (Fin N)}
    (W : Submodule ℝ (EuclideanSpace ℝ I)) (e : EuclideanSpace ℝ I) :
    (fun z => -z) ⁻¹' (fiberSection W e) = fiberSection W (-e) := by
  ext z
  simp only [Set.mem_preimage, fiberSection, cubeOn]
  constructor
  · intro h j
    have hj := h j
    have heq : (-e + ((stdOrthonormalBasis ℝ ↥W).repr.symm z : EuclideanSpace ℝ I)) j =
        -((e + ((stdOrthonormalBasis ℝ ↥W).repr.symm (-z) : EuclideanSpace ℝ I)) j) := by
      simp
      ring
    rw [heq, abs_neg]
    exact hj
  · intro h j
    have hj := h j
    have heq : (e + ((stdOrthonormalBasis ℝ ↥W).repr.symm (-z) : EuclideanSpace ℝ I)) j =
        -((-e + ((stdOrthonormalBasis ℝ ↥W).repr.symm z : EuclideanSpace ℝ I)) j) := by
      simp
      ring
    rw [heq, abs_neg]
    exact hj

theorem fiberSection_midpoint {N : ℕ} {I : Finset (Fin N)}
    (W : Submodule ℝ (EuclideanSpace ℝ I)) (e : EuclideanSpace ℝ I)
    {z₁ z₂ : EuclideanSpace ℝ (Fin (Module.finrank ℝ ↥W))}
    (h₁ : z₁ ∈ fiberSection W e) (h₂ : z₂ ∈ fiberSection W (-e)) :
    (1 / 2 : ℝ) • z₁ + (1 / 2 : ℝ) • z₂ ∈ subSection W := by
  intro j
  have hj₁ : |(e + ((stdOrthonormalBasis ℝ ↥W).repr.symm z₁ : EuclideanSpace ℝ I)) j| ≤ 1 := h₁ j
  have hj₂ : |(-e + ((stdOrthonormalBasis ℝ ↥W).repr.symm z₂ : EuclideanSpace ℝ I)) j| ≤ 1 := h₂ j
  have heq :
      (((stdOrthonormalBasis ℝ ↥W).repr.symm ((1 / 2 : ℝ) • z₁ + (1 / 2 : ℝ) • z₂) :
        EuclideanSpace ℝ I) j) =
      (1 / 2 : ℝ) * ((e + ((stdOrthonormalBasis ℝ ↥W).repr.symm z₁ : EuclideanSpace ℝ I)) j) +
      (1 / 2 : ℝ) * ((-e + ((stdOrthonormalBasis ℝ ↥W).repr.symm z₂ : EuclideanSpace ℝ I)) j) := by
    simp [map_add, map_smul]
    ring
  rw [heq]
  calc
    |(1 / 2 : ℝ) * ((e + ((stdOrthonormalBasis ℝ ↥W).repr.symm z₁ : EuclideanSpace ℝ I)) j) +
      (1 / 2 : ℝ) * ((-e + ((stdOrthonormalBasis ℝ ↥W).repr.symm z₂ : EuclideanSpace ℝ I)) j)|
        ≤ |(1 / 2 : ℝ) * ((e + ((stdOrthonormalBasis ℝ ↥W).repr.symm z₁ : EuclideanSpace ℝ I)) j)| +
          |(1 / 2 : ℝ) * ((-e + ((stdOrthonormalBasis ℝ ↥W).repr.symm z₂ : EuclideanSpace ℝ I)) j)| :=
      abs_add_le _ _
    _ = (1 / 2 : ℝ) * |((e + ((stdOrthonormalBasis ℝ ↥W).repr.symm z₁ : EuclideanSpace ℝ I)) j)| +
        (1 / 2 : ℝ) * |((-e + ((stdOrthonormalBasis ℝ ↥W).repr.symm z₂ : EuclideanSpace ℝ I)) j)| := by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    _ ≤ 1 := by linarith

/-- By symmetry and log concavity (`MidpointPrekopa`), every translated fiber of
`W` in the cube has volume at most the central fiber volume `subVol W`. -/
theorem fiberVol_le_subVol {N : ℕ} {I : Finset (Fin N)}
    (hpl : MidpointPrekopa)
    (W : Submodule ℝ (EuclideanSpace ℝ I)) (e : EuclideanSpace ℝ I) :
    volume.real (fiberSection W e) ≤ subVol W := by
  let m := Module.finrank ℝ ↥W
  let Spos := fiberSection W e
  let Sneg := fiberSection W (-e)
  let S0 := subSection W
  have hm_pos : MeasurableSet Spos := (fiberSection_isClosed W e).measurableSet
  have hm_neg : MeasurableSet Sneg := (fiberSection_isClosed W (-e)).measurableSet
  have hm_0 : MeasurableSet S0 := (subSection_isClosed W).measurableSet
  have hvol_neg : volume Sneg = volume Spos := by
    dsimp only [Spos, Sneg]
    rw [← fiberSection_neg_preimage W e]
    exact (Measure.measurePreserving_neg (volume : Measure (EuclideanSpace ℝ (Fin m)))).measure_preimage
      hm_pos.nullMeasurableSet
  have hineq := hpl m (Spos.indicator 1) (Sneg.indicator 1) (S0.indicator 1)
    (measurable_one.indicator hm_pos)
    (measurable_one.indicator hm_neg)
    (measurable_one.indicator hm_0)
    (fun x y => by
      by_cases hx : x ∈ Spos
      · by_cases hy : y ∈ Sneg
        · have hmid : (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y ∈ S0 :=
            fiberSection_midpoint W e hx hy
          rw [Set.indicator_of_mem hx, Set.indicator_of_mem hy, Set.indicator_of_mem hmid]
          simp
        · rw [Set.indicator_of_notMem hy,
            ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 1 / 2), mul_zero]
          exact zero_le
      · rw [Set.indicator_of_notMem hx,
          ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 1 / 2), zero_mul]
        exact zero_le)
  rw [lintegral_indicator_one hm_pos, lintegral_indicator_one hm_neg,
    lintegral_indicator_one hm_0, hvol_neg,
    ← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num),
    show (1 / 2 : ℝ) + (1 / 2 : ℝ) = 1 by norm_num, ENNReal.rpow_one] at hineq
  exact ENNReal.toReal_mono (subSection_isCompact W).measure_lt_top.ne hineq

/-- Equation `(eq:det-entropy)` proved directly from `MidpointPrekopa` for any
subspace `E ≤ H ≤ ℝ^I`, orthonormal basis `bE : OrthonormalBasis (Fin d) ℝ ↥E`, and positive
bounds `lam r` on the directional second moments of `H ∩ [-1, 1]^I` along `bE r`
(including `d = 0`). -/
theorem det_entropy_subspace_of_prekopa {N d : ℕ} {I : Finset (Fin N)}
    (hpl : MidpointPrekopa)
    (H E : Submodule ℝ (EuclideanSpace ℝ I)) (hEH : E ≤ H)
    (bE : OrthonormalBasis (Fin d) ℝ ↥E) (lam : Fin d → ℝ)
    (hpos : ∀ r : Fin d, 0 < lam r)
    (hvar : ∀ r : Fin d,
      (∫ x in subSection H,
        ⟪(bE r : EuclideanSpace ℝ I),
          (((stdOrthonormalBasis ℝ ↥H).repr.symm x : ↥H) : EuclideanSpace ℝ I)⟫ ^ 2) /
        subVol H ≤ lam r) :
    -log (∏ r : Fin d, (3 * lam r)) ≤
      2 * log (subVol (H ⊓ Eᗮ) / subVol H) + (d : ℝ) * log (2 * π * exp 1 / 3) := by
  let H' := H ⊓ Eᗮ
  let m' := Module.finrank ℝ ↥H'
  let n := Module.finrank ℝ ↥H
  let bH' := stdOrthonormalBasis ℝ ↥H'
  let bH := stdOrthonormalBasis ℝ ↥H
  have hd_eq : d = Module.finrank ℝ ↥E := by
    simpa [finrank_euclideanSpace_fin] using bE.repr.toLinearEquiv.finrank_eq.symm
  have hdim_add : d + m' = n := by
    dsimp only [m', H', n]
    have h := finrank_inf_orthogonal_add hEH
    omega
  let joinH (y : EuclideanSpace ℝ (Fin d)) (z : EuclideanSpace ℝ (Fin m')) : ↥H :=
    ⟨(bE.repr.symm y : EuclideanSpace ℝ I) + (bH'.repr.symm z : EuclideanSpace ℝ I),
      H.add_mem (hEH (bE.repr.symm y).2) (bH'.repr.symm z).2.1⟩
  have horth : ∀ (y : EuclideanSpace ℝ (Fin d)) (z : EuclideanSpace ℝ (Fin m')),
      ⟪(bE.repr.symm y : EuclideanSpace ℝ I), (bH'.repr.symm z : EuclideanSpace ℝ I)⟫ = 0 := by
    intro y z
    exact (Submodule.mem_orthogonal E (bH'.repr.symm z : EuclideanSpace ℝ I)).mp
      (bH'.repr.symm z).2.2 _ (bE.repr.symm y).2
  let joinLin : WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m')) →ₗ[ℝ] ↥H :=
    { toFun := fun p => joinH p.fst p.snd
      map_add' := fun p₁ p₂ => by
        apply Subtype.ext
        dsimp only [joinH]
        change (bE.repr.symm (p₁.fst + p₂.fst) : EuclideanSpace ℝ I) +
            (bH'.repr.symm (p₁.snd + p₂.snd) : EuclideanSpace ℝ I) =
          (bE.repr.symm p₁.fst : EuclideanSpace ℝ I) + (bH'.repr.symm p₁.snd : EuclideanSpace ℝ I) +
            ((bE.repr.symm p₂.fst : EuclideanSpace ℝ I) + (bH'.repr.symm p₂.snd : EuclideanSpace ℝ I))
        simp only [map_add, Submodule.coe_add]
        abel
      map_smul' := fun c p => by
        apply Subtype.ext
        dsimp only [joinH]
        change (bE.repr.symm (c • p.fst) : EuclideanSpace ℝ I) +
            (bH'.repr.symm (c • p.snd) : EuclideanSpace ℝ I) =
          c • ((bE.repr.symm p.fst : EuclideanSpace ℝ I) + (bH'.repr.symm p.snd : EuclideanSpace ℝ I))
        simp only [map_smul, Submodule.coe_smul, smul_add] }
  let joinIso : WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m')) →ₗᵢ[ℝ]
      EuclideanSpace ℝ (Fin n) :=
    { toLinearMap := bH.repr.toLinearEquiv.toLinearMap ∘ₗ joinLin
      norm_map' := fun p => by
        apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
        simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
          LinearIsometryEquiv.coe_toLinearEquiv, LinearIsometryEquiv.norm_map]
        rw [WithLp.prod_norm_sq_eq_of_L2]
        change ‖(bE.repr.symm p.fst : EuclideanSpace ℝ I) +
            (bH'.repr.symm p.snd : EuclideanSpace ℝ I)‖ ^ 2 = _
        rw [sq, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ (horth p.fst p.snd),
          Submodule.norm_coe, Submodule.norm_coe, LinearIsometryEquiv.norm_map,
          LinearIsometryEquiv.norm_map, sq, sq] }
  let joinEquiv : WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m')) ≃ₗᵢ[ℝ]
      EuclideanSpace ℝ (Fin n) :=
    joinIso.toLinearIsometryEquiv (by
      rw [(WithLp.linearEquiv 2 ℝ
          (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m'))).finrank_eq,
        Module.finrank_prod, finrank_euclideanSpace_fin, finrank_euclideanSpace_fin,
        finrank_euclideanSpace_fin]
      exact hdim_add)
  let Φ : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m')) ≃ᵐ
      EuclideanSpace ℝ (Fin n) :=
    (MeasurableEquiv.toLp 2 _).trans joinEquiv.toMeasurableEquiv
  have hmp : MeasurePreserving Φ volume volume :=
    joinEquiv.measurePreserving.comp
      (WithLp.volume_preserving_toLp (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin m')))
  have hemb : MeasurableEmbedding Φ := Φ.measurableEmbedding
  have hΦ_symm : ∀ (y : EuclideanSpace ℝ (Fin d)) (z : EuclideanSpace ℝ (Fin m')),
      bH.repr.symm (Φ (y, z)) = joinH y z := by
    intro y z
    exact bH.repr.symm_apply_apply (joinH y z)
  have hΦ_mem : ∀ (y : EuclideanSpace ℝ (Fin d)) (z : EuclideanSpace ℝ (Fin m')),
      Φ (y, z) ∈ subSection H ↔ z ∈ fiberSection H' (bE.repr.symm y : EuclideanSpace ℝ I) := by
    intro y z
    have hval : ((bH.repr.symm (Φ (y, z)) : ↥H) : EuclideanSpace ℝ I) =
        (bE.repr.symm y : EuclideanSpace ℝ I) + (bH'.repr.symm z : EuclideanSpace ℝ I) :=
      congrArg Subtype.val (hΦ_symm y z)
    change ((bH.repr.symm (Φ (y, z)) : ↥H) : EuclideanSpace ℝ I) ∈ cubeOn I ↔
      (bE.repr.symm y : EuclideanSpace ℝ I) + (bH'.repr.symm z : EuclideanSpace ℝ I) ∈ cubeOn I
    rw [hval]
  let f : EuclideanSpace ℝ (Fin d) → ℝ :=
    fun y => volume.real (fiberSection H' (bE.repr.symm y : EuclideanSpace ℝ I)) / subVol H
  let M : ℝ := subVol H' / subVol H
  have hvolH_pos : 0 < subVol H := subVol_pos H
  have hM_pos : 0 < M := div_pos (subVol_pos H') hvolH_pos
  have hf_nn : ∀ y, 0 ≤ f y := fun y =>
    div_nonneg ENNReal.toReal_nonneg hvolH_pos.le
  have hf_le : ∀ y, f y ≤ M := fun y =>
    div_le_div_of_nonneg_right (fiberVol_le_subVol hpl H' _) hvolH_pos.le
  -- Disintegration of `1` over `subSection H` proves integrability and unit mass of `f`.
  let ind1 : EuclideanSpace ℝ (Fin n) → ℝ := (subSection H).indicator 1
  have hind1_int : Integrable ind1 volume := by
    rw [integrable_indicator_iff (subSection_isClosed H).measurableSet]
    exact continuousOn_const.integrableOn_compact (subSection_isCompact H)
  have hpull1_int : Integrable (fun p => ind1 (Φ p)) volume :=
    (hmp.integrable_comp_emb hemb (g := ind1)).mpr hind1_int
  have hpull1_slice : ∀ y : EuclideanSpace ℝ (Fin d),
      (∫ z : EuclideanSpace ℝ (Fin m'), ind1 (Φ (y, z))) =
        volume.real (fiberSection H' (bE.repr.symm y : EuclideanSpace ℝ I)) := by
    intro y
    have hcongr : (fun z => ind1 (Φ (y, z))) =
        (fiberSection H' (bE.repr.symm y : EuclideanSpace ℝ I)).indicator 1 := by
      ext z
      by_cases hz : z ∈ fiberSection H' (bE.repr.symm y : EuclideanSpace ℝ I)
      · have hΦz : Φ (y, z) ∈ subSection H := (hΦ_mem y z).mpr hz
        simp [ind1, hz, hΦz]
      · have hΦz : Φ (y, z) ∉ subSection H := fun h => hz ((hΦ_mem y z).mp h)
        simp [ind1, hz, hΦz]
    rw [hcongr, integral_indicator_one (fiberSection_isClosed H' _).measurableSet]
  have hf_int : Integrable f volume := by
    have hint_num : Integrable (fun y => ∫ z, ind1 (Φ (y, z))) volume :=
      hpull1_int.integral_prod_left
    simp_rw [hpull1_slice] at hint_num
    exact hint_num.div_const (subVol H)
  have hf_mass : (∫ y, f y) = 1 := by
    dsimp only [f]
    rw [integral_div]
    have hnum :
        (∫ y, volume.real (fiberSection H' (bE.repr.symm y : EuclideanSpace ℝ I))) = subVol H := by
      simp_rw [← hpull1_slice]
      rw [← integral_prod _ hpull1_int, ← Measure.volume_eq_prod,
        hmp.integral_comp hemb ind1,
        integral_indicator_one (subSection_isClosed H).measurableSet]
      rfl
    rw [hnum, div_self hvolH_pos.ne']
  -- Disintegration of directional quadratic forms proves second-moment integrability and identity.
  have hf_sq : ∀ r : Fin d,
      Integrable (fun y : EuclideanSpace ℝ (Fin d) => (y r) ^ 2 * f y) volume ∧
      (∫ y : EuclideanSpace ℝ (Fin d), (y r) ^ 2 * f y) ≤ lam r := by
    intro r
    let qr : EuclideanSpace ℝ (Fin n) → ℝ := fun x =>
      ⟪(bE r : EuclideanSpace ℝ I), ((bH.repr.symm x : ↥H) : EuclideanSpace ℝ I)⟫ ^ 2
    have hqr_cont : Continuous qr := by
      unfold qr
      fun_prop
    let indq : EuclideanSpace ℝ (Fin n) → ℝ := (subSection H).indicator qr
    have hindq_int : Integrable indq volume := by
      rw [integrable_indicator_iff (subSection_isClosed H).measurableSet]
      exact hqr_cont.continuousOn.integrableOn_compact (subSection_isCompact H)
    have hpullq_int : Integrable (fun p => indq (Φ p)) volume :=
      (hmp.integrable_comp_emb hemb (g := indq)).mpr hindq_int
    have hqr_Φ : ∀ (y : EuclideanSpace ℝ (Fin d)) (z : EuclideanSpace ℝ (Fin m')),
        qr (Φ (y, z)) = (y r) ^ 2 := by
      intro y z
      simp only [qr, hΦ_symm]
      change ⟪(bE r : EuclideanSpace ℝ I),
        (bE.repr.symm y : EuclideanSpace ℝ I) + (bH'.repr.symm z : EuclideanSpace ℝ I)⟫ ^ 2 = _
      rw [inner_add_right]
      have h0 : ⟪(bE r : EuclideanSpace ℝ I), (bH'.repr.symm z : EuclideanSpace ℝ I)⟫ = 0 :=
        (Submodule.mem_orthogonal E (bH'.repr.symm z : EuclideanSpace ℝ I)).mp
          (bH'.repr.symm z).2.2 _ (bE r).2
      have h1 : ⟪(bE r : EuclideanSpace ℝ I), (bE.repr.symm y : EuclideanSpace ℝ I)⟫ = y r := by
        change ⟪bE r, bE.repr.symm y⟫ = y r
        rw [← bE.repr_apply_apply (bE.repr.symm y) r, bE.repr.apply_symm_apply]
      rw [h0, h1, add_zero]
    have hpullq_slice : ∀ y : EuclideanSpace ℝ (Fin d),
        (∫ z : EuclideanSpace ℝ (Fin m'), indq (Φ (y, z))) =
          (y r) ^ 2 * volume.real (fiberSection H' (bE.repr.symm y : EuclideanSpace ℝ I)) := by
      intro y
      have hcongr : (fun z => indq (Φ (y, z))) =
          fun z => (y r) ^ 2 *
            (fiberSection H' (bE.repr.symm y : EuclideanSpace ℝ I)).indicator 1 z := by
        ext z
        by_cases hz : z ∈ fiberSection H' (bE.repr.symm y : EuclideanSpace ℝ I)
        · have hΦz : Φ (y, z) ∈ subSection H := (hΦ_mem y z).mpr hz
          simp [indq, hz, hΦz, hqr_Φ]
        · have hΦz : Φ (y, z) ∉ subSection H := fun h => hz ((hΦ_mem y z).mp h)
          simp [indq, hz, hΦz]
      rw [hcongr, integral_const_mul, integral_indicator_one (fiberSection_isClosed H' _).measurableSet]
    have hint_q : Integrable (fun y : EuclideanSpace ℝ (Fin d) => (y r) ^ 2 * f y) volume := by
      have hint_num : Integrable (fun y => ∫ z, indq (Φ (y, z))) volume :=
        hpullq_int.integral_prod_left
      simp_rw [hpullq_slice] at hint_num
      simpa only [f, mul_div_assoc] using hint_num.div_const (subVol H)
    have hval_q :
        (∫ y : EuclideanSpace ℝ (Fin d), (y r) ^ 2 * f y) =
          (∫ x in subSection H, qr x) / subVol H := by
      simp_rw [show ∀ y, (y r) ^ 2 * f y =
        ((y r) ^ 2 * volume.real (fiberSection H' (bE.repr.symm y : EuclideanSpace ℝ I))) / subVol H
        from fun _ => by dsimp only [f]; ring]
      rw [integral_div]
      congr 1
      simp_rw [← hpullq_slice]
      rw [← integral_prod _ hpullq_int, ← Measure.volume_eq_prod,
        hmp.integral_comp hemb indq,
        integral_indicator (subSection_isClosed H).measurableSet]
    exact ⟨hint_q, hval_q.le.trans (hvar r)⟩
  exact neg_log_prod_three_le_of_peak f lam hM_pos hpos hf_nn hf_le hf_int hf_mass
    (fun r => (hf_sq r).1) (fun r => (hf_sq r).2)

/-- Complete `Proposition prop:remove` with `(eq:det-entropy)` ALSO discharged
from `MidpointPrekopa` via marginal fiber peak + Gaussian entropy! -/
theorem prop_remove_of_prekopa {N : ℕ}
    (hpl : MidpointPrekopa)
    (H E : Submodule ℝ (EuclideanSpace ℝ (Finset.univ : Finset (Fin N))))
    (hEH : E ≤ H) {n : ℕ} (hn : n = Module.finrank ℝ ↥H)
    (lam : Fin n → ℝ)
    (bE : OrthonormalBasis (Fin ((Finset.univ : Finset (Fin n)).filter (fun i => lam i < 1 / 6)).card) ℝ ↥E)
    {D_inertia m m₀ δ C₀ C_d C_R : ℝ}
    (hC₀ : 0 ≤ C₀) (hCd : 0 ≤ C_d)
    (hupper : UpperVolumeBound C₀)
    (hρm : ∀ i : Fin N, normalWeight H i ≤ m)
    (hm_m₀ : m ≤ m₀) (hm₀_1 : m₀ ≤ 1)
    (hδ_eq : ∑ i : Fin N, (normalWeight H i) ^ 2 = δ)
    (hpos : ∀ i : Fin n, 0 < lam i)
    (htrace : ∑ i : Fin n, (1 - 3 * lam i) = D_inertia - (Module.finrank ℝ ↥Hᗮ : ℝ))
    (heig_var :
      let small := (Finset.univ : Finset (Fin n)).filter (fun i => lam i < 1 / 6)
      let eSmall : Fin small.card ≃ ↥small :=
        (Fintype.equivFinOfCardEq (Fintype.card_coe small)).symm
      ∀ r : Fin small.card,
        (∫ x in subSection H,
          ⟪(bE r : EuclideanSpace ℝ (Finset.univ : Finset (Fin N))),
            (((stdOrthonormalBasis ℝ ↥H).repr.symm x : ↥H) :
              EuclideanSpace ℝ (Finset.univ : Finset (Fin N)))⟫ ^ 2) /
          subVol H ≤ lam (eSmall r).1)
    (hd_bound : (Module.finrank ℝ ↥E : ℝ) ≤ C_d * (m * δ))
    (hR : ∑ i ∈ (Finset.univ : Finset (Fin n)).filter (fun i => 1 / 6 ≤ lam i),
        eigLoss (lam i) ≤ C_R * δ) :
    2 * log (subVol H / (2 : ℝ) ^ n) -
      log (∏ i : Fin n, (3 * lam i)) ≤
      (Module.finrank ℝ ↥Hᗮ : ℝ) * log (6 / π) + D_inertia - (Module.finrank ℝ ↥Hᗮ : ℝ) +
        ((delConst C₀ C_d + C_d / 2) * m₀ + C_R) * δ := by
  let small := (Finset.univ : Finset (Fin n)).filter (fun i => lam i < 1 / 6)
  let eSmall : Fin small.card ≃ ↥small :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe small)).symm
  have hcard_E : small.card = Module.finrank ℝ ↥E := by
    rw [← finrank_euclideanSpace_fin (𝕜 := ℝ) (n := small.card)]
    exact bE.repr.toLinearEquiv.finrank_eq.symm
  have hentropy_fin := det_entropy_subspace_of_prekopa hpl H E hEH bE
    (fun r => lam (eSmall r).1) (fun r => hpos (eSmall r).1) heig_var
  have hprod_eq :
      ∏ r : Fin small.card, (3 * lam (eSmall r).1) = ∏ i ∈ small, (3 * lam i) := by
    rw [eSmall.prod_comp (fun u : ↥small => 3 * lam u.1)]
    have huniv : (Finset.univ : Finset ↥small) = small.attach := by ext ⟨x, hx⟩; simp
    change ∏ u ∈ (Finset.univ : Finset ↥small), (3 * lam u.1) = _
    rw [huniv, Finset.prod_attach small (fun i => 3 * lam i)]
  rw [hprod_eq, hcard_E] at hentropy_fin
  rw [show (2 : ℝ) ^ n = (2 : ℝ) ^ (Module.finrank ℝ ↥H) by rw [hn]]
  exact prop_remove_subspace H E hEH Finset.univ lam hC₀ hCd hupper hρm hm_m₀ hm₀_1 hδ_eq
    (fun i _ => hpos i) htrace hcard_E hentropy_fin hd_bound hR

/-- Complete `Theorem th:det` with `(eq:det-entropy)` ALSO discharged
from `MidpointPrekopa` via marginal fiber peak + Gaussian entropy! -/
theorem thm_det_of_prekopa {N : ℕ}
    (hpl : MidpointPrekopa)
    (H E : Submodule ℝ (EuclideanSpace ℝ (Finset.univ : Finset (Fin N))))
    (hEH : E ≤ H) {n : ℕ} (_hn : n = Module.finrank ℝ ↥H)
    (lam : Fin n → ℝ)
    (bE : OrthonormalBasis (Fin ((Finset.univ : Finset (Fin n)).filter (fun i => lam i < 1 / 6)).card) ℝ ↥E)
    {D_inertia m δ C₀ C_vol C_d C_rem : ℝ}
    (hC₀ : 0 ≤ C₀) (hCd : 0 ≤ C_d)
    (hupper : UpperVolumeBound C₀)
    (hρm : ∀ i : Fin N, normalWeight H i ≤ m)
    (hm0 : 0 ≤ m) (hm1 : m ≤ 1)
    (hδ_eq : ∑ i : Fin N, (normalWeight H i) ^ 2 = δ)
    (hpos : ∀ i : Fin n, 0 < lam i)
    (htrace : ∑ i : Fin n, (1 - 3 * lam i) = D_inertia - (Module.finrank ℝ ↥Hᗮ : ℝ))
    (heig_var :
      let small := (Finset.univ : Finset (Fin n)).filter (fun i => lam i < 1 / 6)
      let eSmall : Fin small.card ≃ ↥small :=
        (Fintype.equivFinOfCardEq (Fintype.card_coe small)).symm
      ∀ r : Fin small.card,
        (∫ x in subSection H,
          ⟪(bE r : EuclideanSpace ℝ (Finset.univ : Finset (Fin N))),
            (((stdOrthonormalBasis ℝ ↥H).repr.symm x : ↥H) :
              EuclideanSpace ℝ (Finset.univ : Finset (Fin N)))⟫ ^ 2) /
          subVol H ≤ lam (eSmall r).1)
    (hvol : |volCorrection (subVol H) (Module.finrank ℝ ↥H) (Module.finrank ℝ ↥Hᗮ) -
        (-(0.3 : ℝ) * δ)| ≤ C_vol * (√m * δ))
    (hd_bound : (Module.finrank ℝ ↥E : ℝ) ≤ C_d * (m * δ))
    (hrem : |(∑ i ∈ (Finset.univ : Finset (Fin n)).filter (fun i => 1 / 6 ≤ lam i),
        eigLoss (lam i)) - (0.18 : ℝ) * δ| ≤ C_rem * (√m * δ)) :
    |-log (∏ i : Fin n, (3 * lam i)) -
        (D_inertia - (Module.finrank ℝ ↥Hᗮ : ℝ) + (0.18 : ℝ) * δ)| ≤
      (delConst C₀ C_d + C_vol + C_d / 2 + C_rem) * (√m * δ) := by
  let small := (Finset.univ : Finset (Fin n)).filter (fun i => lam i < 1 / 6)
  let eSmall : Fin small.card ≃ ↥small :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe small)).symm
  have hcard_E : small.card = Module.finrank ℝ ↥E := by
    rw [← finrank_euclideanSpace_fin (𝕜 := ℝ) (n := small.card)]
    exact bE.repr.toLinearEquiv.finrank_eq.symm
  have hentropy_fin := det_entropy_subspace_of_prekopa hpl H E hEH bE
    (fun r => lam (eSmall r).1) (fun r => hpos (eSmall r).1) heig_var
  have hprod_eq :
      ∏ r : Fin small.card, (3 * lam (eSmall r).1) = ∏ i ∈ small, (3 * lam i) := by
    rw [eSmall.prod_comp (fun u : ↥small => 3 * lam u.1)]
    have huniv : (Finset.univ : Finset ↥small) = small.attach := by ext ⟨x, hx⟩; simp
    change ∏ u ∈ (Finset.univ : Finset ↥small), (3 * lam u.1) = _
    rw [huniv, Finset.prod_attach small (fun i => 3 * lam i)]
  rw [hprod_eq, hcard_E] at hentropy_fin
  exact thm_det_subspace H E hEH Finset.univ lam hC₀ hCd hupper hρm hm0 hm1 hδ_eq
    (fun i _ => hpos i) htrace hcard_E hentropy_fin hvol hd_bound hrem

end EntropyAndFiberPeak

/-! ## Direct matrix-section bridge (`A * Aᵀ = 1`, `coord : ℝ^{N-k} ≃ₗᵢ ker A`) -/

section MatrixSectionBridge

/-- Cube section `{x ∈ ℝ^{N-k} | ∀ i, |(coord x)_i| ≤ 1}` in kernel coordinates. -/
def matSectionSet {N k : ℕ} (A : Matrix (Fin k) (Fin N) ℝ)
    (coord : EuclideanSpace ℝ (Fin (N - k)) ≃ₗᵢ[ℝ] LinearMap.ker A.toEuclideanLin) :
    Set (EuclideanSpace ℝ (Fin (N - k))) :=
  {x | ∀ i : Fin N, |(coord x : EuclideanSpace ℝ (Fin N)) i| ≤ 1}

/-- Intrinsic `(N - k)`-dimensional volume of `matSectionSet A coord`. -/
def matSectionVol {N k : ℕ} (A : Matrix (Fin k) (Fin N) ℝ)
    (coord : EuclideanSpace ℝ (Fin (N - k)) ≃ₗᵢ[ℝ] LinearMap.ker A.toEuclideanLin) : ℝ :=
  volume.real (matSectionSet A coord)

/-- Intrinsic `(N - k) × (N - k)` covariance matrix of a uniform point in `matSectionSet A coord`. -/
def matSectionCov {N k : ℕ} (A : Matrix (Fin k) (Fin N) ℝ)
    (coord : EuclideanSpace ℝ (Fin (N - k)) ≃ₗᵢ[ℝ] LinearMap.ker A.toEuclideanLin) :
    Matrix (Fin (N - k)) (Fin (N - k)) ℝ :=
  Matrix.of (fun i j => (∫ x in matSectionSet A coord, x i * x j) / matSectionVol A coord)

/-- Canonical linear isometry `EuclideanSpace ℝ (Fin N) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Finset.univ)`. -/
def univIso (N : ℕ) :
    EuclideanSpace ℝ (Fin N) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Finset.univ : Finset (Fin N)) where
  toFun z := WithLp.toLp 2 (fun j => z j.1)
  invFun u := WithLp.toLp 2 (fun i => u ⟨i, Finset.mem_univ i⟩)
  left_inv z := by ext i; rfl
  right_inv u := by ext ⟨i, _⟩; rfl
  map_add' _ _ := by ext j; rfl
  map_smul' _ _ := by ext j; rfl
  norm_map' z := by
    let e : Fin N ≃ ↥(Finset.univ : Finset (Fin N)) :=
      ⟨fun i => ⟨i, Finset.mem_univ i⟩, fun j => j.1, fun _ => rfl, fun ⟨_, _⟩ => rfl⟩
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
    exact e.symm.sum_comp (fun i : Fin N => (z i) ^ 2)

/-- Kernel subspace `ker A` transported into `EuclideanSpace ℝ (Finset.univ)`. -/
def kerSubspace {N k : ℕ} (A : Matrix (Fin k) (Fin N) ℝ) :
    Submodule ℝ (EuclideanSpace ℝ (Finset.univ : Finset (Fin N))) :=
  (LinearMap.ker A.toEuclideanLin).map (univIso N).toLinearEquiv.toLinearMap

/-- Coordinate isometry `ℝ^{N-k} ≃ₗᵢ[ℝ] kerSubspace A`. -/
def coordKerEquiv {N k : ℕ} (A : Matrix (Fin k) (Fin N) ℝ)
    (coord : EuclideanSpace ℝ (Fin (N - k)) ≃ₗᵢ[ℝ] LinearMap.ker A.toEuclideanLin) :
    EuclideanSpace ℝ (Fin (N - k)) ≃ₗᵢ[ℝ] ↥(kerSubspace A) where
  toLinearEquiv :=
    coord.toLinearEquiv.trans
      ((univIso N).toLinearEquiv.submoduleMap (LinearMap.ker A.toEuclideanLin))
  norm_map' x := by
    change ‖univIso N (coord x : EuclideanSpace ℝ (Fin N))‖ = ‖x‖
    rw [(univIso N).norm_map, Submodule.norm_coe, coord.norm_map]

theorem finrank_kerSubspace {N k : ℕ} (A : Matrix (Fin k) (Fin N) ℝ)
    (coord : EuclideanSpace ℝ (Fin (N - k)) ≃ₗᵢ[ℝ] LinearMap.ker A.toEuclideanLin) :
    Module.finrank ℝ ↥(kerSubspace A) = N - k := by
  rw [← finrank_euclideanSpace_fin (𝕜 := ℝ) (n := N - k)]
  exact (coordKerEquiv A coord).toLinearEquiv.finrank_eq.symm

theorem finrank_orthogonal_kerSubspace {N k : ℕ} (hdim : k ≤ N)
    (A : Matrix (Fin k) (Fin N) ℝ)
    (coord : EuclideanSpace ℝ (Fin (N - k)) ≃ₗᵢ[ℝ] LinearMap.ker A.toEuclideanLin) :
    Module.finrank ℝ ↥(kerSubspace A)ᗮ = k := by
  have hsum : Module.finrank ℝ ↥(kerSubspace A) + Module.finrank ℝ ↥(kerSubspace A)ᗮ = N := by
    simpa [finrank_euclideanSpace] using Submodule.finrank_add_finrank_orthogonal (kerSubspace A)
  have hker := finrank_kerSubspace A coord
  omega

theorem subVol_kerSubspace {N k : ℕ} (A : Matrix (Fin k) (Fin N) ℝ)
    (coord : EuclideanSpace ℝ (Fin (N - k)) ≃ₗᵢ[ℝ] LinearMap.ker A.toEuclideanLin) :
    subVol (kerSubspace A) = matSectionVol A coord := by
  have heq := subVol_eq_of_fin_isometry (kerSubspace A) (coordKerEquiv A coord)
  have hset :
      {x : EuclideanSpace ℝ (Fin (N - k)) |
        ((coordKerEquiv A coord x : ↥(kerSubspace A)) :
          EuclideanSpace ℝ (Finset.univ : Finset (Fin N))) ∈
          cubeOn (Finset.univ : Finset (Fin N))} =
      matSectionSet A coord := by
    ext x
    simp only [cubeOn, matSectionSet]
    constructor
    · intro h i
      exact h ⟨i, Finset.mem_univ i⟩
    · intro h ⟨i, _⟩
      exact h i
  rw [hset] at heq
  exact heq.symm

theorem matSectionSet_isCompact {N k : ℕ} (A : Matrix (Fin k) (Fin N) ℝ)
    (coord : EuclideanSpace ℝ (Fin (N - k)) ≃ₗᵢ[ℝ] LinearMap.ker A.toEuclideanLin) :
    IsCompact (matSectionSet A coord) := by
  let φ := (coordKerEquiv A coord).trans (stdOrthonormalBasis ℝ ↥(kerSubspace A)).repr
  have hpre : matSectionSet A coord = φ ⁻¹' (subSection (kerSubspace A)) := by
    ext x
    have hsymm : (stdOrthonormalBasis ℝ ↥(kerSubspace A)).repr.symm (φ x) =
        coordKerEquiv A coord x :=
      (stdOrthonormalBasis ℝ ↥(kerSubspace A)).repr.symm_apply_apply _
    change (∀ i : Fin N, |(coord x : EuclideanSpace ℝ (Fin N)) i| ≤ 1) ↔
      ∀ j : ↥(Finset.univ : Finset (Fin N)),
        |(((stdOrthonormalBasis ℝ ↥(kerSubspace A)).repr.symm (φ x) : ↥(kerSubspace A)) :
          EuclideanSpace ℝ (Finset.univ : Finset (Fin N))) j| ≤ 1
    rw [hsymm]
    constructor
    · intro h ⟨i, _⟩
      exact h i
    · intro h i
      exact h ⟨i, Finset.mem_univ i⟩
  rw [hpre]
  exact φ.toHomeomorph.isCompact_preimage.mpr (subSection_isCompact (kerSubspace A))

theorem normalWeight_kerSubspace {N k : ℕ} (hdim : k ≤ N)
    (A : Matrix (Fin k) (Fin N) ℝ) (hrows : A * Aᵀ = 1)
    (coord : EuclideanSpace ℝ (Fin (N - k)) ≃ₗᵢ[ℝ] LinearMap.ker A.toEuclideanLin)
    (i : Fin N) :
    normalWeight (kerSubspace A) i = (Aᵀ * A) i i := by
  have hA_AT : ∀ y : EuclideanSpace ℝ (Fin k),
      A.toEuclideanLin (Aᵀ.toEuclideanLin y) = y := by
    intro y
    change ((Matrix.toLpLin 2 2 A).comp (Matrix.toLpLin 2 2 Aᵀ)) y = y
    rw [← Matrix.toLpLin_mul, hrows, Matrix.toLpLin_one, LinearMap.id_apply]
  have hinner_AT : ∀ (z : EuclideanSpace ℝ (Fin N)) (y : EuclideanSpace ℝ (Fin k)),
      ⟪z, Aᵀ.toEuclideanLin y⟫ = ⟪A.toEuclideanLin z, y⟫ := by
    intro z y
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right]
  have hmem_perp : ∀ y : EuclideanSpace ℝ (Fin k),
      univIso N (Aᵀ.toEuclideanLin y) ∈ (kerSubspace A)ᗮ := by
    intro y
    rw [Submodule.mem_orthogonal]
    rintro _ ⟨z, hz, rfl⟩
    change ⟪univIso N z, univIso N (Aᵀ.toEuclideanLin y)⟫ = 0
    rw [(univIso N).inner_map_map, hinner_AT, LinearMap.mem_ker.mp hz, inner_zero_left]
  let liftLin : EuclideanSpace ℝ (Fin k) →ₗ[ℝ] ↥(kerSubspace A)ᗮ :=
    ((univIso N).toLinearEquiv.toLinearMap.comp Aᵀ.toEuclideanLin).codRestrict
      (kerSubspace A)ᗮ hmem_perp
  let liftIso : EuclideanSpace ℝ (Fin k) →ₗᵢ[ℝ] ↥(kerSubspace A)ᗮ :=
    { toLinearMap := liftLin
      norm_map' := fun y => by
        apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
        change ‖univIso N (Aᵀ.toEuclideanLin y)‖ ^ 2 = ‖y‖ ^ 2
        rw [(univIso N).norm_map, ← real_inner_self_eq_norm_sq, hinner_AT, hA_AT,
          real_inner_self_eq_norm_sq] }
  have hcodim := finrank_orthogonal_kerSubspace hdim A coord
  let liftEquiv : EuclideanSpace ℝ (Fin k) ≃ₗᵢ[ℝ] ↥(kerSubspace A)ᗮ :=
    liftIso.toLinearIsometryEquiv (by rw [finrank_euclideanSpace_fin, hcodim])
  let b_perp : OrthonormalBasis (Fin k) ℝ ↥(kerSubspace A)ᗮ :=
    OrthonormalBasis.ofRepr liftEquiv.symm
  let j : ↥(Finset.univ : Finset (Fin N)) := ⟨i, Finset.mem_univ i⟩
  let ej : EuclideanSpace ℝ (Finset.univ : Finset (Fin N)) := EuclideanSpace.single j (1 : ℝ)
  have hnw : normalWeight (kerSubspace A) i =
      ‖(kerSubspace A)ᗮ.orthogonalProjectionOnto ej‖ ^ 2 := by
    simp only [normalWeight, projWeight, Finset.mem_univ, ↓reduceDIte]
    rw [← Submodule.norm_coe ((kerSubspace A)ᗮ.orthogonalProjectionOnto ej),
      Submodule.coe_orthogonalProjectionOnto_apply]
  rw [hnw, ← b_perp.sum_sq_norm_inner_right ((kerSubspace A)ᗮ.orthogonalProjectionOnto ej)]
  rw [Matrix.mul_apply]
  refine Finset.sum_congr rfl fun r _ => ?_
  have hbr : (b_perp r : EuclideanSpace ℝ (Finset.univ : Finset (Fin N))) =
      univIso N (Aᵀ.toEuclideanLin (EuclideanSpace.single r (1 : ℝ))) := by
    simp [b_perp, OrthonormalBasis.coe_ofRepr, liftEquiv, liftIso, liftLin]
  have hin : ⟪b_perp r, (kerSubspace A)ᗮ.orthogonalProjectionOnto ej⟫ = A r i := by
    have h0 : ⟪ej - (kerSubspace A)ᗮ.starProjection ej,
        (b_perp r : EuclideanSpace ℝ (Finset.univ : Finset (Fin N)))⟫ = 0 :=
      (kerSubspace A)ᗮ.starProjection_inner_eq_zero ej (b_perp r) (b_perp r).2
    rw [inner_sub_left] at h0
    have heq_in :
        ⟪(b_perp r : EuclideanSpace ℝ (Finset.univ : Finset (Fin N))),
          (kerSubspace A)ᗮ.starProjection ej⟫ =
        ⟪(b_perp r : EuclideanSpace ℝ (Finset.univ : Finset (Fin N))), ej⟫ := by
      rw [real_inner_comm ((kerSubspace A)ᗮ.starProjection ej), real_inner_comm ej]
      linarith
    calc
      ⟪b_perp r, (kerSubspace A)ᗮ.orthogonalProjectionOnto ej⟫
          = ⟪(b_perp r : EuclideanSpace ℝ (Finset.univ : Finset (Fin N))), ej⟫ := heq_in
      _ = (b_perp r : EuclideanSpace ℝ (Finset.univ : Finset (Fin N))) j := by
          rw [EuclideanSpace.inner_single_right]
          simp
      _ = (Aᵀ.toEuclideanLin (EuclideanSpace.single r (1 : ℝ))) i := by
          rw [hbr]
          rfl
      _ = A r i := by
          simp [Matrix.toLpLin_apply]
  rw [hin, Real.norm_eq_abs, sq_abs, Matrix.transpose_apply, sq]

/-- Quadratic form identity `vᵀ cov v = (∫_K ⟪v, x⟫^2) / vol` for `matSectionCov`. -/
theorem matSectionCov_quadratic {N k : ℕ} (A : Matrix (Fin k) (Fin N) ℝ)
    (coord : EuclideanSpace ℝ (Fin (N - k)) ≃ₗᵢ[ℝ] LinearMap.ker A.toEuclideanLin)
    (v : EuclideanSpace ℝ (Fin (N - k))) :
    star v.ofLp ⬝ᵥ (matSectionCov A coord *ᵥ v.ofLp) =
      (∫ x in matSectionSet A coord, ⟪v, x⟫ ^ 2) / matSectionVol A coord := by
  let K := matSectionSet A coord
  have hK : IsCompact K := matSectionSet_isCompact A coord
  let f (a b : Fin (N - k)) (x : EuclideanSpace ℝ (Fin (N - k))) : ℝ :=
    v a * (x a * x b) * v b
  have hf (a b : Fin (N - k)) : IntegrableOn (f a b) K :=
    (show Continuous (f a b) by unfold f; fun_prop).continuousOn.integrableOn_compact hK
  have he (x : EuclideanSpace ℝ (Fin (N - k))) :
      ⟪v, x⟫ ^ 2 = ∑ a : Fin (N - k), ∑ b : Fin (N - k), f a b x := by
    have hin : ⟪v, x⟫ = ∑ a : Fin (N - k), v a * x a := by
      rw [PiLp.inner_apply]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Real.inner_apply, mul_comm]
    rw [hin, sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => by unfold f; ring
  simp_rw [he]
  rw [integral_finsetSum _ (fun a _ => integrable_finsetSum _ fun b _ => hf a b)]
  simp only [dotProduct, mulVec, Pi.star_apply, star_trivial, matSectionCov, Matrix.of_apply,
    Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [integral_finsetSum _ (fun b _ => hf a b), Finset.sum_div]
  refine Finset.sum_congr rfl fun b _ => ?_
  unfold f K
  rw [integral_mul_const, integral_const_mul]
  ring

/-- Internal construction of the small eigenspace `E ≤ kerSubspace A` (spanned by eigenvectors of
`matSectionCov A coord` with eigenvalue `< 1/6`) and proof of `(eq:det-entropy)` on `E` from
`MidpointPrekopa`. -/
theorem exists_small_eigenspace_matrix {N k : ℕ} (hpl : MidpointPrekopa)
    (A : Matrix (Fin k) (Fin N) ℝ)
    (coord : EuclideanSpace ℝ (Fin (N - k)) ≃ₗᵢ[ℝ] LinearMap.ker A.toEuclideanLin)
    (hcov : (matSectionCov A coord).PosDef) :
    let small := (Finset.univ : Finset (Fin (N - k))).filter
      (fun i => hcov.isHermitian.eigenvalues i < 1 / 6)
    ∃ E : Submodule ℝ (EuclideanSpace ℝ (Finset.univ : Finset (Fin N))),
      E ≤ kerSubspace A ∧
      Module.finrank ℝ ↥E = small.card ∧
      -log (∏ i ∈ small, (3 * hcov.isHermitian.eigenvalues i)) ≤
        2 * log (subVol (kerSubspace A ⊓ Eᗮ) / matSectionVol A coord) +
          (small.card : ℝ) * log (2 * π * exp 1 / 3) := by
  let n := N - k
  let lam : Fin n → ℝ := hcov.isHermitian.eigenvalues
  let u_eig : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)) :=
    hcov.isHermitian.eigenvectorBasis
  let small := (Finset.univ : Finset (Fin n)).filter (fun i => lam i < 1 / 6)
  let d := small.card
  let eSmall : Fin d ≃ ↥small := (Fintype.equivFinOfCardEq (Fintype.card_coe small)).symm
  let H := kerSubspace A
  let coordH := coordKerEquiv A coord
  let extLin : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    { toFun := fun y => WithLp.toLp 2
        (fun i : Fin n => if hi : i ∈ small then y (eSmall.symm ⟨i, hi⟩) else 0)
      map_add' := fun _ _ => by
        ext i
        change (if hi : i ∈ small then _ else (0 : ℝ)) =
          (if hi : i ∈ small then _ else 0) + (if hi : i ∈ small then _ else 0)
        split_ifs <;> simp
      map_smul' := fun _ _ => by
        ext i
        change (if hi : i ∈ small then _ else (0 : ℝ)) =
          _ * (if hi : i ∈ small then _ else 0)
        split_ifs <;> simp }
  let extIso : EuclideanSpace ℝ (Fin d) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) :=
    { toLinearMap := extLin
      norm_map' := fun y => by
        apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
        rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
        have hsub :
            (∑ i : Fin n, ((extLin y) i) ^ 2) = ∑ i ∈ small, ((extLin y) i) ^ 2 := by
          refine (Finset.sum_subset (Finset.subset_univ small) ?_).symm
          intro i _ hi
          change (if h : i ∈ small then y (eSmall.symm ⟨i, h⟩) else 0) ^ 2 = 0
          simp [hi]
        rw [hsub, ← Finset.sum_attach small (fun i => ((extLin y) i) ^ 2)]
        have huniv : small.attach = (Finset.univ : Finset ↥small) := by ext ⟨x, hx⟩; simp
        rw [huniv]
        have hsimp : ∀ u : ↥small, ((extLin y) u.1) ^ 2 = (y (eSmall.symm u)) ^ 2 := by
          intro u
          change (if h : u.1 ∈ small then y (eSmall.symm ⟨u.1, h⟩) else 0) ^ 2 = _
          simp [u.2]
        simp_rw [hsimp]
        exact eSmall.symm.sum_comp (fun r : Fin d => (y r) ^ 2) }
  let embE : EuclideanSpace ℝ (Fin d) →ₗᵢ[ℝ]
      EuclideanSpace ℝ (Finset.univ : Finset (Fin N)) :=
    H.subtypeₗᵢ.comp (coordH.toLinearIsometry.comp (u_eig.repr.symm.toLinearIsometry.comp extIso))
  let E : Submodule ℝ (EuclideanSpace ℝ (Finset.univ : Finset (Fin N))) :=
    LinearMap.range embE.toLinearMap
  have hEH : E ≤ H := by
    rintro _ ⟨y, rfl⟩
    exact (coordH _).2
  let embEquiv : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] ↥E :=
    { toLinearEquiv := LinearEquiv.ofInjective embE.toLinearMap embE.injective
      norm_map' := fun y => embE.norm_map y }
  let bE : OrthonormalBasis (Fin d) ℝ ↥E := OrthonormalBasis.ofRepr embEquiv.symm
  have hbE_apply : ∀ r : Fin d,
      (bE r : EuclideanSpace ℝ (Finset.univ : Finset (Fin N))) =
        (coordH (u_eig (eSmall r).1) : EuclideanSpace ℝ (Finset.univ : Finset (Fin N))) := by
    intro r
    have hsingle : extIso (EuclideanSpace.single r (1 : ℝ)) =
        EuclideanSpace.single (eSmall r).1 (1 : ℝ) := by
      ext i
      change (if hi : i ∈ small then (EuclideanSpace.single r (1 : ℝ)) (eSmall.symm ⟨i, hi⟩)
        else 0) = (EuclideanSpace.single (eSmall r).1 (1 : ℝ)) i
      by_cases hi : i ∈ small
      · simp only [hi, ↓reduceDIte, PiLp.single_apply]
        have heq_iff : eSmall.symm ⟨i, hi⟩ = r ↔ i = (eSmall r).1 := by
          constructor
          · intro h
            have h1 := congrArg eSmall h
            rw [eSmall.apply_symm_apply] at h1
            exact congrArg Subtype.val h1
          · intro h
            subst h
            exact eSmall.symm_apply_apply r
        by_cases hr : eSmall.symm ⟨i, hi⟩ = r
        · have hi_eq : i = (eSmall r).1 := heq_iff.mp hr
          simp [hi_eq]
        · have hi_ne : i ≠ (eSmall r).1 := fun h => hr (heq_iff.mpr h)
          simp [hr, hi_ne]
      · have hne : i ≠ (eSmall r).1 := fun h => hi (h ▸ (eSmall r).2)
        simp [hi, hne]
    have hbE_coe : (bE r : EuclideanSpace ℝ (Finset.univ : Finset (Fin N))) =
        embE (EuclideanSpace.single r (1 : ℝ)) := by
      have hbr_eq : bE r = embEquiv (EuclideanSpace.single r (1 : ℝ)) := by
        simp [bE, OrthonormalBasis.coe_ofRepr]
      rw [hbr_eq]
      rfl
    rw [hbE_coe]
    change (coordH (u_eig.repr.symm (extIso (EuclideanSpace.single r (1 : ℝ)))) :
      EuclideanSpace ℝ (Finset.univ : Finset (Fin N))) = _
    rw [hsingle, u_eig.repr_symm_single]
  have hvar : ∀ r : Fin d,
      (∫ x in subSection H,
        ⟪(bE r : EuclideanSpace ℝ (Finset.univ : Finset (Fin N))),
          (((stdOrthonormalBasis ℝ ↥H).repr.symm x : ↥H) :
            EuclideanSpace ℝ (Finset.univ : Finset (Fin N)))⟫ ^ 2) /
        subVol H ≤ lam (eSmall r).1 := by
    intro r
    let φ := coordH.trans (stdOrthonormalBasis ℝ ↥H).repr
    have hpre : φ ⁻¹' (subSection H) = matSectionSet A coord := by
      ext w
      have hsymm : (stdOrthonormalBasis ℝ ↥H).repr.symm (φ w) = coordH w :=
        (stdOrthonormalBasis ℝ ↥H).repr.symm_apply_apply (coordH w)
      change (∀ j : ↥(Finset.univ : Finset (Fin N)),
          |(((stdOrthonormalBasis ℝ ↥H).repr.symm (φ w) : ↥H) :
            EuclideanSpace ℝ (Finset.univ : Finset (Fin N))) j| ≤ 1) ↔
        ∀ i : Fin N, |(coord w : EuclideanSpace ℝ (Fin N)) i| ≤ 1
      rw [hsymm]
      constructor
      · intro h i
        exact h ⟨i, Finset.mem_univ i⟩
      · intro h ⟨i, _⟩
        exact h i
    let g : EuclideanSpace ℝ (Fin (Module.finrank ℝ ↥H)) → ℝ := fun x =>
      ⟪(bE r : EuclideanSpace ℝ (Finset.univ : Finset (Fin N))),
        (((stdOrthonormalBasis ℝ ↥H).repr.symm x : ↥H) :
          EuclideanSpace ℝ (Finset.univ : Finset (Fin N)))⟫ ^ 2
    have hpull := (φ.measurePreserving.setIntegral_preimage_emb
      φ.toMeasurableEquiv.measurableEmbedding g (subSection H)).symm
    rw [hpre] at hpull
    have hgφ : ∀ w : EuclideanSpace ℝ (Fin n), g (φ w) = ⟪u_eig (eSmall r).1, w⟫ ^ 2 := by
      intro w
      dsimp only [g]
      have hsymm : (stdOrthonormalBasis ℝ ↥H).repr.symm (φ w) = coordH w :=
        (stdOrthonormalBasis ℝ ↥H).repr.symm_apply_apply (coordH w)
      rw [hsymm, hbE_apply r]
      change ⟪coordH (u_eig (eSmall r).1), coordH w⟫ ^ 2 = _
      rw [coordH.inner_map_map]
    simp_rw [hgφ] at hpull
    change (∫ x in subSection H, g x) / subVol H ≤ _
    rw [hpull, subVol_kerSubspace A coord, ← matSectionCov_quadratic A coord (u_eig (eSmall r).1)]
    have heig := hcov.isHermitian.eigenvalues_eq (eSmall r).1
    simpa [lam, u_eig] using heig.symm.le
  have hentropy := det_entropy_subspace_of_prekopa hpl H E hEH bE
    (fun r => lam (eSmall r).1) (fun r => hcov.eigenvalues_pos (eSmall r).1) hvar
  have hprod_eq :
      ∏ r : Fin d, (3 * lam (eSmall r).1) = ∏ i ∈ small, (3 * lam i) := by
    rw [eSmall.prod_comp (fun u : ↥small => 3 * lam u.1)]
    have huniv : (Finset.univ : Finset ↥small) = small.attach := by ext ⟨x, hx⟩; simp
    change ∏ u ∈ (Finset.univ : Finset ↥small), (3 * lam u.1) = _
    rw [huniv, Finset.prod_attach small (fun i => 3 * lam i)]
  rw [hprod_eq, subVol_kerSubspace A coord] at hentropy
  have hdim_E : Module.finrank ℝ ↥E = d := by
    rw [← finrank_euclideanSpace_fin (𝕜 := ℝ) (n := d)]
    exact embEquiv.toLinearEquiv.finrank_eq.symm
  exact ⟨E, hEH, hdim_E, hentropy⟩

/-- Lower-tail bound in the exact `Determinant.SpectralEstimates.lowerTail` form directly for any
matrix section `A * Aᵀ = 1` (`k ≤ N`), constructing the small eigenspace `E ≤ ker A` internally:
`-log(∏_{λ < 1/6} 3λ) ≤ (delConst C₀ C_d + C_vol) * (√m * δ) + d`. -/
theorem lowerTail_matrix {N k : ℕ} (hpl : MidpointPrekopa) (hdim : k ≤ N)
    (A : Matrix (Fin k) (Fin N) ℝ) (hrows : A * Aᵀ = 1)
    (coord : EuclideanSpace ℝ (Fin (N - k)) ≃ₗᵢ[ℝ] LinearMap.ker A.toEuclideanLin)
    (hcov : (matSectionCov A coord).PosDef)
    {m δ C₀ C_d C_vol : ℝ}
    (hC₀ : 0 ≤ C₀) (hCd : 0 ≤ C_d)
    (hupper : UpperVolumeBound C₀)
    (hρm : ∀ i : Fin N, (Aᵀ * A) i i ≤ m)
    (hm0 : 0 ≤ m) (hm1 : m ≤ 1)
    (hδ_eq : ∑ i : Fin N, ((Aᵀ * A) i i) ^ 2 = δ)
    (hd_bound :
      (((Finset.univ : Finset (Fin (N - k))).filter
        (fun i => hcov.isHermitian.eigenvalues i < 1 / 6)).card : ℝ) ≤ C_d * (m * δ))
    (hvol : |volCorrection (matSectionVol A coord) (N - k) k - (-(0.3 : ℝ) * δ)| ≤
      C_vol * (√m * δ)) :
    -log (∏ i ∈ (Finset.univ : Finset (Fin (N - k))).filter
        (fun i => hcov.isHermitian.eigenvalues i < 1 / 6),
        (3 * hcov.isHermitian.eigenvalues i)) ≤
      (delConst C₀ C_d + C_vol) * (√m * δ) +
        (((Finset.univ : Finset (Fin (N - k))).filter
          (fun i => hcov.isHermitian.eigenvalues i < 1 / 6)).card : ℝ) := by
  obtain ⟨E, hEH, hdim_E, hentropy⟩ := exists_small_eigenspace_matrix hpl A coord hcov
  let H := kerSubspace A
  have hdim_H : Module.finrank ℝ ↥H = N - k := finrank_kerSubspace A coord
  have hcodim_H : Module.finrank ℝ ↥Hᗮ = k := finrank_orthogonal_kerSubspace hdim A coord
  have hnw_H : ∀ i : Fin N, normalWeight H i = (Aᵀ * A) i i :=
    normalWeight_kerSubspace hdim A hrows coord
  have hρm_H : ∀ i : Fin N, normalWeight H i ≤ m := fun i => by rw [hnw_H i]; exact hρm i
  have hδ_H : ∑ i : Fin N, (normalWeight H i) ^ 2 = δ := by simp_rw [hnw_H]; exact hδ_eq
  have hd_bound_E : (Module.finrank ℝ ↥E : ℝ) ≤ C_d * (m * δ) := by
    rw [hdim_E]
    exact hd_bound
  have hdel := det_deletion_subspace H E hEH hC₀ hupper hρm_H hm1 hδ_H hd_bound_E
  rw [hdim_H, hcodim_H, hdim_E] at hdel
  have hd_le_n : ((Finset.univ : Finset (Fin (N - k))).filter
      (fun i => hcov.isHermitian.eigenvalues i < 1 / 6)).card ≤ N - k := by
    have h := finrank_inf_orthogonal_add hEH
    rw [hdim_H, hdim_E] at h
    omega
  have hδ_nn : 0 ≤ δ := by
    rw [← hδ_eq]
    exact Finset.sum_nonneg fun i _ => sq_nonneg _
  exact lowerTail_of_deletion_and_volume hm0 hm1 hδ_nn (delConst_nonneg hC₀ hCd)
    (by rw [← subVol_kerSubspace A coord]; exact subVol_pos H)
    (subVol_pos (H ⊓ Eᗮ)) hd_le_n hentropy hdel hvol

/-- Direct `Proposition prop:remove` for any matrix section `A * Aᵀ = 1`
(`k ≤ N`), requiring NO manual subspace construction of `E` or `bE` and NO external entropy
library (only `MidpointPrekopa` and `UpperVolumeBound C₀`). -/
theorem prop_remove_matrix {N k : ℕ} (hpl : MidpointPrekopa) (hdim : k ≤ N)
    (A : Matrix (Fin k) (Fin N) ℝ) (hrows : A * Aᵀ = 1)
    (coord : EuclideanSpace ℝ (Fin (N - k)) ≃ₗᵢ[ℝ] LinearMap.ker A.toEuclideanLin)
    (hcov : (matSectionCov A coord).PosDef)
    {D_inertia m m₀ δ C₀ C_d C_R : ℝ}
    (hC₀ : 0 ≤ C₀) (hCd : 0 ≤ C_d)
    (hupper : UpperVolumeBound C₀)
    (hρm : ∀ i : Fin N, (Aᵀ * A) i i ≤ m)
    (hm_m₀ : m ≤ m₀) (hm₀_1 : m₀ ≤ 1)
    (hδ_eq : ∑ i : Fin N, ((Aᵀ * A) i i) ^ 2 = δ)
    (htrace : ∑ i : Fin (N - k), (1 - 3 * hcov.isHermitian.eigenvalues i) =
      D_inertia - (k : ℝ))
    (hd_bound :
      (((Finset.univ : Finset (Fin (N - k))).filter
        (fun i => hcov.isHermitian.eigenvalues i < 1 / 6)).card : ℝ) ≤ C_d * (m * δ))
    (hR : ∑ i ∈ (Finset.univ : Finset (Fin (N - k))).filter
        (fun i => 1 / 6 ≤ hcov.isHermitian.eigenvalues i),
        eigLoss (hcov.isHermitian.eigenvalues i) ≤ C_R * δ) :
    2 * log (matSectionVol A coord / (2 : ℝ) ^ (N - k)) -
      log (((3 : ℝ) • matSectionCov A coord).det) ≤
      (k : ℝ) * log (6 / π) + D_inertia - (k : ℝ) +
        ((delConst C₀ C_d + C_d / 2) * m₀ + C_R) * δ := by
  obtain ⟨E, hEH, hdim_E, hentropy⟩ := exists_small_eigenspace_matrix hpl A coord hcov
  let H := kerSubspace A
  have hdim_H : Module.finrank ℝ ↥H = N - k := finrank_kerSubspace A coord
  have hcodim_H : Module.finrank ℝ ↥Hᗮ = k := finrank_orthogonal_kerSubspace hdim A coord
  have hnw_H : ∀ i : Fin N, normalWeight H i = (Aᵀ * A) i i :=
    normalWeight_kerSubspace hdim A hrows coord
  have hρm_H : ∀ i : Fin N, normalWeight H i ≤ m := fun i => by rw [hnw_H i]; exact hρm i
  have hδ_H : ∑ i : Fin N, (normalWeight H i) ^ 2 = δ := by simp_rw [hnw_H]; exact hδ_eq
  have htrace_H : ∑ i ∈ (Finset.univ : Finset (Fin (N - k))),
      (1 - 3 * hcov.isHermitian.eigenvalues i) = D_inertia - (Module.finrank ℝ ↥Hᗮ : ℝ) := by
    rw [hcodim_H]
    exact htrace
  have hd_bound_E : (Module.finrank ℝ ↥E : ℝ) ≤ C_d * (m * δ) := by
    rw [hdim_E]
    exact hd_bound
  have hentropy_H :
      -log (∏ i ∈ (Finset.univ : Finset (Fin (N - k))).filter
          (fun i => hcov.isHermitian.eigenvalues i < 1 / 6),
          (3 * hcov.isHermitian.eigenvalues i)) ≤
        2 * log (subVol (H ⊓ Eᗮ) / subVol H) +
          (Module.finrank ℝ ↥E : ℝ) * log (2 * π * exp 1 / 3) := by
    rwa [subVol_kerSubspace A coord, hdim_E]
  have hdet_id : ((3 : ℝ) • matSectionCov A coord).det =
      ∏ i ∈ (Finset.univ : Finset (Fin (N - k))), (3 * hcov.isHermitian.eigenvalues i) := by
    rw [Matrix.det_smul, hcov.isHermitian.det_eq_prod_eigenvalues, Finset.prod_mul_distrib]
    simp
  have hmain := prop_remove_subspace H E hEH Finset.univ hcov.isHermitian.eigenvalues
    hC₀ hCd hupper hρm_H hm_m₀ hm₀_1 hδ_H (fun i _ => hcov.eigenvalues_pos i)
    htrace_H hdim_E.symm hentropy_H hd_bound_E hR
  rwa [subVol_kerSubspace A coord, hdim_H, hcodim_H, ← hdet_id] at hmain

/-- Direct `Theorem th:det` for any matrix section `A * Aᵀ = 1` (`k ≤ N`). -/
theorem thm_det_matrix {N k : ℕ} (hpl : MidpointPrekopa) (hdim : k ≤ N)
    (A : Matrix (Fin k) (Fin N) ℝ) (hrows : A * Aᵀ = 1)
    (coord : EuclideanSpace ℝ (Fin (N - k)) ≃ₗᵢ[ℝ] LinearMap.ker A.toEuclideanLin)
    (hcov : (matSectionCov A coord).PosDef)
    {D_inertia m δ C₀ C_vol C_d C_rem : ℝ}
    (hC₀ : 0 ≤ C₀) (hCd : 0 ≤ C_d)
    (hupper : UpperVolumeBound C₀)
    (hρm : ∀ i : Fin N, (Aᵀ * A) i i ≤ m)
    (hm0 : 0 ≤ m) (hm1 : m ≤ 1)
    (hδ_eq : ∑ i : Fin N, ((Aᵀ * A) i i) ^ 2 = δ)
    (htrace : ∑ i : Fin (N - k), (1 - 3 * hcov.isHermitian.eigenvalues i) =
      D_inertia - (k : ℝ))
    (hvol : |volCorrection (matSectionVol A coord) (N - k) k - (-(0.3 : ℝ) * δ)| ≤
      C_vol * (√m * δ))
    (hd_bound :
      (((Finset.univ : Finset (Fin (N - k))).filter
        (fun i => hcov.isHermitian.eigenvalues i < 1 / 6)).card : ℝ) ≤ C_d * (m * δ))
    (hrem : |(∑ i ∈ (Finset.univ : Finset (Fin (N - k))).filter
        (fun i => 1 / 6 ≤ hcov.isHermitian.eigenvalues i),
        eigLoss (hcov.isHermitian.eigenvalues i)) - (0.18 : ℝ) * δ| ≤ C_rem * (√m * δ)) :
    |-log (((3 : ℝ) • matSectionCov A coord).det) -
        (D_inertia - (k : ℝ) + (0.18 : ℝ) * δ)| ≤
      (delConst C₀ C_d + C_vol + C_d / 2 + C_rem) * (√m * δ) := by
  obtain ⟨E, hEH, hdim_E, hentropy⟩ := exists_small_eigenspace_matrix hpl A coord hcov
  let H := kerSubspace A
  have hdim_H : Module.finrank ℝ ↥H = N - k := finrank_kerSubspace A coord
  have hcodim_H : Module.finrank ℝ ↥Hᗮ = k := finrank_orthogonal_kerSubspace hdim A coord
  have hnw_H : ∀ i : Fin N, normalWeight H i = (Aᵀ * A) i i :=
    normalWeight_kerSubspace hdim A hrows coord
  have hρm_H : ∀ i : Fin N, normalWeight H i ≤ m := fun i => by rw [hnw_H i]; exact hρm i
  have hδ_H : ∑ i : Fin N, (normalWeight H i) ^ 2 = δ := by simp_rw [hnw_H]; exact hδ_eq
  have htrace_H : ∑ i ∈ (Finset.univ : Finset (Fin (N - k))),
      (1 - 3 * hcov.isHermitian.eigenvalues i) = D_inertia - (Module.finrank ℝ ↥Hᗮ : ℝ) := by
    rw [hcodim_H]
    exact htrace
  have hvol_H : |volCorrection (subVol H) (Module.finrank ℝ ↥H) (Module.finrank ℝ ↥Hᗮ) -
      (-(0.3 : ℝ) * δ)| ≤ C_vol * (√m * δ) := by
    rwa [subVol_kerSubspace A coord, hdim_H, hcodim_H]
  have hd_bound_E : (Module.finrank ℝ ↥E : ℝ) ≤ C_d * (m * δ) := by
    rw [hdim_E]
    exact hd_bound
  have hentropy_H :
      -log (∏ i ∈ (Finset.univ : Finset (Fin (N - k))).filter
          (fun i => hcov.isHermitian.eigenvalues i < 1 / 6),
          (3 * hcov.isHermitian.eigenvalues i)) ≤
        2 * log (subVol (H ⊓ Eᗮ) / subVol H) +
          (Module.finrank ℝ ↥E : ℝ) * log (2 * π * exp 1 / 3) := by
    rwa [subVol_kerSubspace A coord, hdim_E]
  have hdet_id : ((3 : ℝ) • matSectionCov A coord).det =
      ∏ i ∈ (Finset.univ : Finset (Fin (N - k))), (3 * hcov.isHermitian.eigenvalues i) := by
    rw [Matrix.det_smul, hcov.isHermitian.det_eq_prod_eigenvalues, Finset.prod_mul_distrib]
    simp
  have hmain := thm_det_subspace H E hEH Finset.univ hcov.isHermitian.eigenvalues
    hC₀ hCd hupper hρm_H hm0 hm1 hδ_H (fun i _ => hcov.eigenvalues_pos i)
    htrace_H hdim_E.symm hentropy_H hvol_H hd_bound_E hrem
  rwa [hcodim_H, ← hdet_id] at hmain

end MatrixSectionBridge

end CubeSections.Removal
