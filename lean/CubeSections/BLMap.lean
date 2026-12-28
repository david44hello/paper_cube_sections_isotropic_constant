-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeSections.Inputs.Published
@[expose] public section
noncomputable section
open Real MeasureTheory
open scoped InnerProductSpace
namespace CubeSections.BL

/-- Expanding the weighted squares of the errors in the frame coordinates
shows that synthesis is a contraction for the weighted Euclidean norm. -/
private theorem synthesis_bound {d r : ℕ} (v : Fin r → E d) (c : Fin r → ℝ)
    (hc : ∀ i, 0 < c i)
    (hres : ∀ y : E d, ∑ i, (c i * ⟪v i, y⟫_ℝ) • v i = y) (b : Fin r → ℝ) :
    ‖∑ i, (c i * b i) • v i‖ ^ 2 ≤ ∑ i, c i * (b i) ^ 2 := by
  let z := ∑ i, (c i * b i) • v i
  have hcross : ∑ i, c i * b i * ⟪v i, z⟫_ℝ = ‖z‖ ^ 2 := by
    simpa only [z, sum_inner, real_inner_smul_left] using real_inner_self_eq_norm_sq z
  have hsq : ∑ i, c i * ⟪v i, z⟫_ℝ * ⟪v i, z⟫_ℝ = ‖z‖ ^ 2 := by
    simpa only [sum_inner, real_inner_smul_left, real_inner_self_eq_norm_sq] using
      congrArg (fun w : E d => ⟪w, z⟫_ℝ) (hres z)
  have hle : 2 * (∑ i, c i * b i * ⟪v i, z⟫_ℝ) ≤
      (∑ i, c i * (b i) ^ 2) + ∑ i, c i * ⟪v i, z⟫_ℝ * ⟪v i, z⟫_ℝ := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    linarith only [mul_nonneg (hc i).le (sq_nonneg (b i - ⟪v i, z⟫_ℝ))]
  rw [hcross, hsq] at hle
  change ‖z‖ ^ 2 ≤ _
  linarith only [hle]

/-- The pairing of the transport difference with the input difference
is a sum of nonnegative terms, each vanishing only at equal coordinates. -/
private theorem transport_injective {d r : ℕ} (v : Fin r → E d) (c : Fin r → ℝ)
    (hc : ∀ i, 0 < c i)
    (hres : ∀ y : E d, ∑ i, (c i * ⟪v i, y⟫_ℝ) • v i = y)
    (T : Fin r → ℝ → ℝ) (hmono : ∀ i, StrictMono (T i)) :
    Function.Injective (fun x : E d => ∑ i, (c i * T i ⟪v i, x⟫_ℝ) • v i) := by
  intro x y hxy
  let b (i : Fin r) (t : ℝ) := c i * T i t
  have hb (i : Fin r) : StrictMono (b i) := (hmono i).const_mul (hc i)
  let q (i : Fin r) := (b i ⟪v i, x⟫_ℝ - b i ⟪v i, y⟫_ℝ) *
    (⟪v i, x⟫_ℝ - ⟪v i, y⟫_ℝ)
  have hq (i : Fin r) : 0 ≤ q i := by
    rcases le_total ⟪v i, y⟫_ℝ ⟪v i, x⟫_ℝ with h | h
    · exact mul_nonneg (sub_nonneg.mpr ((hb i).monotone h)) (sub_nonneg.mpr h)
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr ((hb i).monotone h))
        (sub_nonpos.mpr h)
  have hsum : ∑ i, q i = 0 := by
    have h := congrArg (fun w : E d => ⟪w, x - y⟫_ℝ) (sub_eq_zero.mpr hxy)
    simp only [← Finset.sum_sub_distrib, ← sub_smul, sum_inner, real_inner_smul_left,
      inner_zero_left] at h
    simpa only [inner_sub_right] using h
  have hcoord (i : Fin r) : ⟪v i, x⟫_ℝ = ⟪v i, y⟫_ℝ := by
    have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hq i)).mp hsum i (Finset.mem_univ i)
    rcases mul_eq_zero.mp hi with h | h
    · exact (hb i).injective (sub_eq_zero.mp h)
    · exact sub_eq_zero.mp h
  rw [← hres x, ← hres y]
  simp_rw [hcoord]

/-- Transport in each frame coordinate followed by weighted synthesis. -/
theorem transportMap {d r : ℕ} (v : Fin r → E d) (c : Fin r → ℝ)
    (_hv : ∀ i, ‖v i‖ = 1) (hc : ∀ i, 0 < c i)
    (hres : ∀ y : E d, ∑ i, (c i * ⟪v i, y⟫_ℝ) • v i = y)
    (T a : Fin r → ℝ → ℝ) (hmono : ∀ i, StrictMono (T i))
    (hder : ∀ i t, HasDerivAt (T i) (a i t) t) :
    ∃ (F : E d → E d) (L : E d → E d →L[ℝ] E d), Function.Injective F ∧
      (∀ x, HasFDerivAt F (L x) x) ∧
      (∀ x y, L x y = ∑ i, (c i * (a i ⟪v i, x⟫_ℝ * ⟪v i, y⟫_ℝ)) • v i) ∧
      (∀ x, ‖F x‖ ^ 2 ≤ ∑ i, c i * (T i ⟪v i, x⟫_ℝ) ^ 2) := by
  let F (x : E d) := ∑ i, (c i * T i ⟪v i, x⟫_ℝ) • v i
  let L (x : E d) := ∑ i, (c i • (a i ⟪v i, x⟫_ℝ • innerSL ℝ (v i))).smulRight (v i)
  refine ⟨F, L, transport_injective v c hc hres T hmono, ?_, ?_, ?_⟩
  · intro x
    refine HasFDerivAt.fun_sum (fun i _ => ?_)
    have hi := (hder i ⟪v i, x⟫_ℝ).comp_hasFDerivAt x (innerSL ℝ (v i)).hasFDerivAt
    exact (hi.const_mul (c i)).smul_const (v i)
  · intro x y
    unfold L
    rw [sum_apply]
    rfl
  · intro x
    exact synthesis_bound v c hc hres (fun i => T i ⟪v i, x⟫_ℝ)

end CubeSections.BL
