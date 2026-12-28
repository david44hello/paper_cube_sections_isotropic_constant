-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeSections.Geometry
@[expose] public section
noncomputable section
open Real Matrix MeasureTheory Set
namespace CubeSections

theorem logdet_upper {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hp : M.PosDef) :
    log M.det ≤ M.trace - (n:ℝ) := by
  rw [hp.isHermitian.det_eq_prod_eigenvalues, hp.isHermitian.trace_eq_sum_eigenvalues]
  change log (∏ i, hp.isHermitian.eigenvalues i) ≤ (∑ i, hp.isHermitian.eigenvalues i) - n
  rw [Real.log_prod fun i _ => (hp.eigenvalues_pos i).ne']
  simpa [Finset.sum_sub_distrib] using Finset.sum_le_sum
    (s := Finset.univ) (fun i _ => Real.log_le_sub_one_of_pos (hp.eigenvalues_pos i))

namespace Section
variable {N k : ℕ} (S : Section N k)

theorem mem_neg (x : E (N-k)) : -x ∈ S.K ↔ x ∈ S.K := by
  simp [K, embed, cube]

theorem centered (i : Fin (N-k)) : (∫ x in S.K, x i) = 0 := by
  let f : E (N-k) → ℝ := S.K.indicator (fun x => x i)
  have odd : ∀ x, f (-x) = -f x := by
    intro x
    by_cases h : x ∈ S.K <;> simp [f, S.mem_neg, h]
  have h := integral_neg_eq_self f volume
  simp only [odd, integral_neg] at h
  rw [← integral_indicator S.compact.measurableSet]
  change (∫ x, f x) = 0
  linarith

theorem cov_quadratic (v : Fin (N-k) → ℝ) :
    star v ⬝ᵥ S.cov *ᵥ v = (∫ x in S.K, (∑ i, v i * x i)^2) / S.vol := by
  let f (i j : Fin (N-k)) (x : E (N-k)) := v i * (x i * x j) * v j
  have hf (i j) : IntegrableOn (f i j) S.K :=
    (show Continuous (f i j) by unfold f; fun_prop).continuousOn.integrableOn_compact S.compact
  have he (x : E (N-k)) : (∑ i, v i * x i)^2 = ∑ i, ∑ j, f i j x := by
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by unfold f; ring
  simp_rw [he]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => hf i j)]
  simp only [dotProduct, mulVec, Pi.star_apply, star_trivial, cov, Matrix.of_apply,
    Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ (fun j _ => hf i j), Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold f
  rw [integral_mul_const, integral_const_mul]
  ring

theorem cov_posDef : S.cov.PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  constructor
  · ext i j
    simp [cov, Matrix.conjTranspose_apply, mul_comm]
  intro v hv
  rw [S.cov_quadratic]
  refine div_pos ?_ S.vol_pos
  let g (x : E (N-k)) := (∑ i, v i * x i)^2
  have hc : Continuous g := by unfold g; fun_prop
  refine (setIntegral_pos_iff_support_of_nonneg_ae (f := g)
    (Filter.Eventually.of_forall (fun _ => sq_nonneg _))
    (hc.continuousOn.integrableOn_compact S.compact)).mpr ?_
  have ho : IsOpen (Function.support g) := hc.isOpen_support
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp isOpen_interior _ S.zero_interior
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
  have hi' : v i ≠ 0 := hi
  let x : E (N-k) := PiLp.single 2 i (r/2)
  have hx : x ∈ interior S.K := hsub (by
    rw [Metric.mem_ball, dist_zero_right]
    simp only [x, PiLp.norm_single, Real.norm_eq_abs, abs_of_pos (half_pos hr)]
    linarith)
  have hn : g x ≠ 0 := by
    unfold g
    rw [Finset.sum_eq_single i]
    · simpa [x] using pow_ne_zero 2 (mul_ne_zero hi' (half_pos hr).ne')
    · intro j _ hj
      simp [x, hj]
    · simp
  exact ((ho.inter isOpen_interior).measure_pos volume ⟨x, hn, hx⟩).trans_le
    (measure_mono (inter_subset_inter_right _ interior_subset))

theorem trace_bound : S.logVol + S.D - k ≤ S.G := by
  have h := logdet_upper (S.cov_posDef.smul (by norm_num : (0:ℝ) < 3))
  rw [Matrix.trace_smul, smul_eq_mul, Nat.cast_sub S.hdim.le] at h
  unfold G D negLogDet
  linarith

theorem gap_isotropic :
    S.G = 2 * ((N-k:ℕ):ℝ) * log (1 / (√12 * S.isotropic)) := by
  have hd := S.cov_posDef.det_pos
  have hv := S.vol_pos
  have hn : 0 < ((N-k:ℕ):ℝ) := by exact_mod_cast Nat.sub_pos_of_lt S.hdim
  have hi : 0 < S.isotropic := by unfold isotropic; positivity
  have h12 : log 12 = 2 * log 2 + log 3 := by
    rw [show (12:ℝ) = 2^2*3 by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    norm_num
  rw [G, logVol, negLogDet, Matrix.det_smul, Fintype.card_fin, Real.log_div hv.ne' (by positivity),
    Real.log_pow, Real.log_mul (by positivity) hd.ne', Real.log_pow, one_div, Real.log_inv,
    Real.log_mul (by positivity) hi.ne', Real.log_sqrt (by norm_num), h12, isotropic,
    Real.log_rpow (by positivity), Real.log_div hd.ne' (by positivity), Real.log_pow]
  push_cast
  field_simp
  ring

end Section
end CubeSections
