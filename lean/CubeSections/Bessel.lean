-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib.MeasureTheory.Function.L2Space
public import CubeSections.Geometry
@[expose] public section
noncomputable section
namespace CubeSections.Bessel

open MeasureTheory Matrix Finset
open scoped Matrix

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {N d p : ℕ}

/-- Coordinates along the columns of a frame. In §8 take X to be the section point. -/
def forms (U : Matrix (Fin N) (Fin d) ℝ) (X : Ω → Fin N → ℝ) (z : Ω) (i : Fin d) : ℝ :=
  ∑ r, U r i * X z r

/-- The error matrix in frame coordinates, with Y the intrinsic linear forms. -/
def C (μ : Measure Ω) (U : Matrix (Fin N) (Fin d) ℝ) (b : Ω → Fin N → ℝ)
    (Y : Ω → Fin p → ℝ) : Matrix (Fin d) (Fin p) ℝ :=
  Matrix.of fun i j => ∫ z, forms U b z i * Y z j ∂μ

variable {U : Matrix (Fin N) (Fin d) ℝ} {b X : Ω → Fin N → ℝ}

/-- A finite bilinear expansion requires only integrability of the mixed products. -/
lemma integrable_forms_mul_forms (u v : Fin N → ℝ)
    (h : ∀ r s, Integrable (fun z => b z r * X z s) μ) :
    Integrable (fun z => (∑ r, u r * b z r) * (∑ s, v s * X z s)) μ := by
  simp only [Finset.sum_mul]
  simp only [Finset.mul_sum, mul_mul_mul_comm (u _) (b _ _) (v _) (X _ _)]
  exact integrable_finsetSum _ fun r _ => integrable_finsetSum _ fun s _ =>
    (h r s).const_mul _

lemma integral_forms_mul_forms (u v : Fin N → ℝ)
    (h : ∀ r s, Integrable (fun z => b z r * X z s) μ) :
    (∫ z, (∑ r, u r * b z r) * (∑ s, v s * X z s) ∂μ) =
      ∑ r, ∑ s, u r * v s * ∫ z, b z r * X z s ∂μ := by
  simp only [Finset.sum_mul]
  simp only [Finset.mul_sum, mul_mul_mul_comm (u _) (b _ _) (v _) (X _ _)]
  rw [integral_finsetSum _ (fun r _ => integrable_finsetSum _ fun s _ =>
    (h r s).const_mul (u r * v s))]
  apply sum_congr rfl
  intro r _
  rw [integral_finsetSum _ (fun s _ => (h r s).const_mul (u r * v s))]
  simp only [integral_const_mul]

theorem C_eq_of_frames (U : Matrix (Fin N) (Fin d) ℝ) (V : Matrix (Fin N) (Fin p) ℝ)
    (hbX : ∀ r s, Integrable (fun z => b z r * X z s) μ) :
    C μ U b (forms V X) =
      Uᵀ * (Matrix.of fun r s => ∫ z, b z r * X z s ∂μ) * V := by
  ext i j
  rw [C, of_apply]
  change (∫ z, (∑ r, U r i * b z r) * (∑ s, V s j * X z s) ∂μ) = _
  rw [integral_forms_mul_forms (fun r => U r i) (fun s => V s j) hbX, sum_comm]
  simp only [Matrix.mul_apply, transpose_apply, of_apply, Finset.sum_mul]
  exact sum_congr rfl fun s _ => sum_congr rfl fun r _ => by ring

/-- Expectation and compression commute entrywise. -/
theorem C_eq (U : Matrix (Fin N) (Fin d) ℝ)
    (hbX : ∀ r s, Integrable (fun z => b z r * X z s) μ) :
    C μ U b (forms U X) =
      Uᵀ * (Matrix.of fun r s => ∫ z, b z r * X z s ∂μ) * U :=
  C_eq_of_frames U U hbX

/-- Completion of the square against an arbitrary vector of test coefficients. -/
lemma frame_le (hU : Uᵀ * U = 1) (x : Fin N → ℝ) (v : Fin d → ℝ) :
    ∑ i, (2 * ((∑ r, U r i * x r) * v i) - v i ^ 2) ≤ ∑ r, x r ^ 2 := by
  have hv : (U *ᵥ v) ⬝ᵥ (U *ᵥ v) = v ⬝ᵥ v := by
    rw [← vecMul_transpose U v, ← dotProduct_mulVec, vecMul_transpose, mulVec_mulVec, hU, one_mulVec]
  rw [sum_sub_distrib, ← Finset.mul_sum]
  simp only [sq]
  change 2 * ((Uᵀ *ᵥ x) ⬝ᵥ v) - v ⬝ᵥ v ≤ x ⬝ᵥ x
  rw [dotProduct_comm _ v, dotProduct_transpose_mulVec, ← hv]
  simp only [dotProduct, Finset.mul_sum, ← sum_sub_distrib]
  exact sum_le_sum fun r _ => by nlinarith [sq_nonneg (x r - (U *ᵥ v) r)]

/- When a mixed product is not integrable its Bochner integral vanishes,
so the corresponding term in the test function drops out. -/
private lemma integrable_scaled (μ : Measure Ω) (f g : Ω → ℝ) (l : ℝ) :
    Integrable (fun z => ((∫ w, f w * g w ∂μ) / l) * (f z * g z)) μ := by
  by_cases h : Integrable (fun z => f z * g z) μ
  · exact h.const_mul _
  · simp [integral_undef h]

section Rectangular
variable {Y : Ω → Fin p → ℝ} {lam : Fin p → ℝ}

/-- For measurable linear forms the positive diagonal moments already imply
integrability of all pairwise products. -/
lemma integrable_products
    (hY : ∀ j, AEStronglyMeasurable (fun z => Y z j) μ)
    (hdiag : ∀ j k, (∫ z, Y z j * Y z k ∂μ) = diagonal lam j k)
    (hlam : ∀ j, 0 < lam j) (j k : Fin p) :
    Integrable (fun z => Y z j * Y z k) μ := by
  have hm (i : Fin p) : MemLp (fun z => Y z i) 2 μ := by
    apply (memLp_two_iff_integrable_sq (hY i)).mpr
    simp only [sq]
    by_contra h
    have he := hdiag i i
    rw [integral_undef h, diagonal_apply_eq] at he
    exact (hlam i).ne he
  exact (hm j).integrable_mul (hm k)

private lemma integral_test_sq
    (hYY : ∀ j k, Integrable (fun z => Y z j * Y z k) μ)
    (hdiag : ∀ j k, (∫ z, Y z j * Y z k ∂μ) = diagonal lam j k)
    (hlam : ∀ j, 0 < lam j) (c : Fin p → ℝ) :
    (∫ z, (∑ j, c j / lam j * Y z j) ^ 2 ∂μ) = ∑ j, c j ^ 2 / lam j := by
  simp only [sq]
  rw [integral_forms_mul_forms (fun j => c j / lam j) (fun j => c j / lam j) hYY]
  apply sum_congr rfl
  intro j _
  rw [sum_eq_single j, hdiag, diagonal_apply_eq]
  · have := (hlam j).ne'
    field_simp
  · intro k _ hk
    rw [hdiag, diagonal_apply_ne _ hk.symm, mul_zero]
  · simp

/-- Weighted Bessel inequality in the orthonormal frame. The residual square
is taken in ambient coordinates, so b need not lie in the range of U. -/
theorem weighted (hU : Uᵀ * U = 1)
    (hb : ∀ r, Integrable (fun z => b z r ^ 2) μ)
    (hYY : ∀ j k, Integrable (fun z => Y z j * Y z k) μ)
    (hdiag : ∀ j k, (∫ z, Y z j * Y z k ∂μ) = diagonal lam j k)
    (hlam : ∀ j, 0 < lam j) :
    ∑ i, ∑ j, C μ U b Y i j ^ 2 / lam j ≤ ∑ r, ∫ z, b z r ^ 2 ∂μ := by
  let a (i : Fin d) (j : Fin p) := C μ U b Y i j / lam j
  let v (z : Ω) (i : Fin d) := ∑ j, a i j * Y z j
  have ht (i : Fin d) (j : Fin p) : Integrable (fun z => a i j * (forms U b z i * Y z j)) μ :=
    integrable_scaled μ (fun z => forms U b z i) (fun z => Y z j) (lam j)
  have hp (i : Fin d) : Integrable (fun z => forms U b z i * v z i) μ := by
    simp only [v, Finset.mul_sum, mul_left_comm (forms U b _ _) (a _ _) (Y _ _)]
    exact integrable_finsetSum _ fun j _ => ht i j
  have hq (i : Fin d) : Integrable (fun z => v z i ^ 2) μ := by
    simp only [sq]
    exact integrable_forms_mul_forms (a i) (a i) hYY
  have hrow (i : Fin d) : (∫ z, 2 * (forms U b z i * v z i) - v z i ^ 2 ∂μ) =
      ∑ j, C μ U b Y i j ^ 2 / lam j := by
    have hcross : (∫ z, forms U b z i * v z i ∂μ) = ∑ j, C μ U b Y i j ^ 2 / lam j := by
      simp only [v, Finset.mul_sum, mul_left_comm (forms U b _ _) (a _ _) (Y _ _)]
      rw [integral_finsetSum _ (fun j _ => ht i j)]
      apply sum_congr rfl
      intro j _
      rw [integral_const_mul]
      change C μ U b Y i j / lam j * C μ U b Y i j = _
      ring
    have hs : (∫ z, v z i ^ 2 ∂μ) = ∑ j, C μ U b Y i j ^ 2 / lam j :=
      integral_test_sq hYY hdiag hlam (C μ U b Y i)
    rw [integral_sub ((hp i).const_mul 2) (hq i), integral_const_mul, hcross, hs]
    ring
  have hi (i : Fin d) : Integrable (fun z => 2 * (forms U b z i * v z i) - v z i ^ 2) μ :=
    ((hp i).const_mul 2).sub (hq i)
  simp_rw [← hrow]
  rw [← integral_finsetSum _ (fun i _ => hi i),
    ← integral_finsetSum _ (fun r _ => hb r)]
  exact integral_mono
    (integrable_finsetSum _ fun i _ => hi i)
    (integrable_finsetSum _ fun r _ => hb r) (fun z => frame_le hU (b z) (v z))

/-- On a column block where the eigenvalues are at most one the weights
can be discarded. The row and column sets can be chosen independently. -/
lemma block_le_weighted (A : Matrix (Fin d) (Fin p) ℝ) (s : Finset (Fin d)) (t : Finset (Fin p))
    (hlam : ∀ j, 0 < lam j) (ht : ∀ j ∈ t, lam j ≤ 1) :
    ∑ i ∈ s, ∑ j ∈ t, A i j ^ 2 ≤ ∑ i, ∑ j, A i j ^ 2 / lam j := by
  have hn (i : Fin d) (j : Fin p) : 0 ≤ A i j ^ 2 / lam j :=
    div_nonneg (sq_nonneg _) (hlam j).le
  calc
    _ ≤ ∑ i ∈ s, ∑ j, A i j ^ 2 / lam j := by
      apply sum_le_sum
      intro i _
      refine le_trans (b := ∑ j ∈ t, A i j ^ 2 / lam j) ?_ ?_
      · exact sum_le_sum fun j hj => le_div_self (sq_nonneg _) (hlam j) (ht j hj)
      · exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun j _ _ => hn i j
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ =>
      sum_nonneg fun j _ => hn i j

end Rectangular

variable {Y : Ω → Fin d → ℝ} {lam : Fin d → ℝ}

lemma diag_le_weighted (A : Matrix (Fin d) (Fin d) ℝ) (t : Finset (Fin d))
    (hlam : ∀ j, 0 < lam j) :
    ∑ i ∈ t, A i i ^ 2 / lam i ≤ ∑ i, ∑ j, A i j ^ 2 / lam j := by
  have hn (i j : Fin d) : 0 ≤ A i j ^ 2 / lam j :=
    div_nonneg (sq_nonneg _) (hlam j).le
  calc
    _ ≤ ∑ i, A i i ^ 2 / lam i :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ => hn i i
    _ ≤ _ := sum_le_sum fun i _ => single_le_sum (fun j _ => hn i j) (mem_univ i)

/-- The compressed error on the low eigenspace in (det-low). -/
theorem block (hU : Uᵀ * U = 1)
    (hb : ∀ r, Integrable (fun z => b z r ^ 2) μ)
    (hYY : ∀ j k, Integrable (fun z => Y z j * Y z k) μ)
    (hdiag : ∀ j k, (∫ z, Y z j * Y z k ∂μ) = diagonal lam j k)
    (hlam : ∀ j, 0 < lam j) (s : Finset (Fin d)) (hs : ∀ j ∈ s, lam j ≤ 1) :
    ∑ i ∈ s, ∑ j ∈ s, C μ U b Y i j ^ 2 ≤ ∑ r, ∫ z, b z r ^ 2 ∂μ :=
  (block_le_weighted _ s s hlam hs).trans (weighted hU hb hYY hdiag hlam)

/-- Weighted diagonal control, in particular on the upper tail in (det-low). -/
theorem diag (hU : Uᵀ * U = 1)
    (hb : ∀ r, Integrable (fun z => b z r ^ 2) μ)
    (hYY : ∀ j k, Integrable (fun z => Y z j * Y z k) μ)
    (hdiag : ∀ j k, (∫ z, Y z j * Y z k ∂μ) = diagonal lam j k)
    (hlam : ∀ j, 0 < lam j) (t : Finset (Fin d)) :
    ∑ i ∈ t, C μ U b Y i i ^ 2 / lam i ≤ ∑ r, ∫ z, b z r ^ 2 ∂μ :=
  (diag_le_weighted _ t hlam).trans (weighted hU hb hYY hdiag hlam)

section MatrixForm

variable (hU : Uᵀ * U = 1)
  (hb : ∀ r, Integrable (fun z => b z r ^ 2) μ)
  (hbX : ∀ r s, Integrable (fun z => b z r * X z s) μ)
  (hXX : ∀ r s, Integrable (fun z => X z r * X z s) μ)
  (hdiag : ∀ i j, (∫ z, (∑ r, U r i * X z r) * (∑ r, U r j * X z r) ∂μ) =
    diagonal lam i j)
  (hlam : ∀ j, 0 < lam j)

include hb hbX hXX hdiag hlam

/-- Before the left compression, the paper bounds the whole ambient-by-low
block. This only needs orthogonality of the linear forms in L². -/
theorem right_block_matrix (s : Finset (Fin d)) (hs : ∀ j ∈ s, lam j ≤ 1) :
    ∑ i, ∑ j ∈ s, ((Matrix.of fun r t => ∫ z, b z r * X z t ∂μ) * U) i j ^ 2 ≤
      ∑ r, ∫ z, b z r ^ 2 ∂μ := by
  have h := weighted (U := (1 : Matrix (Fin N) (Fin N) ℝ)) (Y := forms U X)
    (by simp) hb (fun i j => integrable_forms_mul_forms (fun r => U r i)
      (fun r => U r j) hXX) hdiag hlam
  rw [C_eq_of_frames _ _ hbX, transpose_one, Matrix.one_mul] at h
  exact (block_le_weighted _ univ s hlam hs).trans h

include hU

/-- Direct matrix version for use with the intrinsic moment identity in §8. -/
theorem weighted_matrix :
    ∑ i, ∑ j, (Uᵀ * (Matrix.of fun r s => ∫ z, b z r * X z s ∂μ) * U) i j ^ 2 / lam j ≤
      ∑ r, ∫ z, b z r ^ 2 ∂μ := by
  rw [← C_eq U hbX]
  exact weighted (Y := forms U X) hU hb
    (fun i j => integrable_forms_mul_forms (fun r => U r i) (fun r => U r j) hXX) hdiag hlam

theorem block_matrix (s : Finset (Fin d)) (hs : ∀ j ∈ s, lam j ≤ 1) :
    ∑ i ∈ s, ∑ j ∈ s, (Uᵀ * (Matrix.of fun r t => ∫ z, b z r * X z t ∂μ) * U) i j ^ 2 ≤
      ∑ r, ∫ z, b z r ^ 2 ∂μ :=
  (block_le_weighted _ s s hlam hs).trans (weighted_matrix hU hb hbX hXX hdiag hlam)

theorem diag_matrix (t : Finset (Fin d)) :
    ∑ i ∈ t, (Uᵀ * (Matrix.of fun r s => ∫ z, b z r * X z s ∂μ) * U) i i ^ 2 / lam i ≤
      ∑ r, ∫ z, b z r ^ 2 ∂μ :=
  (diag_le_weighted _ t hlam).trans (weighted_matrix hU hb hbX hXX hdiag hlam)

end MatrixForm

end CubeSections.Bessel
