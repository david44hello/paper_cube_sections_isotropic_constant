-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import CubeSections.Geometry
public import CubeSections.TestExtension
public import CubeSections.InverseWeight
public import CubeSections.LinearIdentity
public import CubeSections.Weighted

@[expose] public section

noncomputable section

namespace CubeSections.Polycoordinate

open MeasureTheory Set Matrix Tangent
open scoped Matrix ContDiff
open Primitives (I quotient quotient_c1 quotient_diagonal abs_quotient_le)

/-! §5, (polycoordinate). Use the C¹ cutoff identity on the field with
components uᵢ(xᵢ)(Fz)ᵢ, where zᵢ = pᵢ(xᵢ) and (w uᵢ)' = pᵢ. -/

theorem abs_weight_deriv_quotient {p : ℝ → ℝ} (hc : ContDiffOn ℝ 1 p I)
    (hm : mean p = 0) (hb : ∀ t ∈ I, |p t| ≤ 1) {t : ℝ} (ht : t ∈ I) :
    |Primitives.w t * derivWithin (quotient p) I t| ≤ 3 := by
  rw [sub_eq_iff_eq_add.mp (quotient_diagonal hc hm ht)]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
  have hu := abs_quotient_le hb ht
  have hx : |t| ≤ 1 := abs_le.mpr ht
  have htu := mul_le_of_le_one_right (abs_nonneg t) hu
  linarith only [hb t ht, hx, htu]

variable {N k : ℕ} {A : Matrix (Fin k) (Fin N) ℝ} {x : Fin N → ℝ}
variable {u p : Fin N → ℝ → ℝ} {du dp : Fin N → ℝ}
variable (F : Matrix (Fin N) (Fin N) ℝ)

def eval (p : Fin N → ℝ → ℝ) (x : Fin N → ℝ) : Fin N → ℝ := fun i => p i (x i)

def slope (p : Fin N → ℝ → ℝ) (x : Fin N → ℝ) : Fin N → ℝ :=
  fun i => derivWithin (p i) I (x i)

def test (u p : Fin N → ℝ → ℝ) (x : Fin N → ℝ) : Fin N → ℝ :=
  eval u x * (F *ᵥ eval p x)

/-- Row i records the derivatives along coordinate i. -/
def jac (a da z dz : Fin N → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j => diagonal (fun b => da b * (F *ᵥ z) b) i j + a j * (F j i * dz i)

theorem test_c1 (hu : ∀ i, ContDiff ℝ 1 (u i)) (hp : ∀ i, ContDiff ℝ 1 (p i)) :
    ContDiff ℝ 1 (test F u p) := by
  apply contDiff_pi.mpr
  intro i
  simp only [test, eval, Pi.mul_apply, mulVec, dotProduct]
  refine ((hu i).comp (contDiff_apply ℝ (fun _ : Fin N => ℝ) i)).mul ?_
  exact ContDiff.sum fun j _ => contDiff_const.mul
    ((hp j).comp (contDiff_apply ℝ (fun _ : Fin N => ℝ) j))

theorem hasDerivAt_mulVec_eval (hp : ∀ i, HasDerivAt (p i) (dp i) (x i)) (i j : Fin N) :
    HasDerivAt (fun t => (F *ᵥ eval p (coordLine x i t)) j) (F j i * dp i) 0 := by
  have hd : HasDerivAt (fun t => ∑ b, F j b * p b (coordLine x i t b))
      (∑ b, F j b * (dp b * (1 : Matrix (Fin N) (Fin N) ℝ) i b)) 0 := by
    refine HasDerivAt.fun_sum fun b _ => ?_
    exact ((hp b).comp_of_eq 0 (hasDerivAt_coordLine x i b) (by simp)).const_mul _
  simpa only [mulVec, dotProduct, eval, Matrix.one_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true] using hd

theorem hasDerivAt_test (hu : ∀ i, HasDerivAt (u i) (du i) (x i))
    (hp : ∀ i, HasDerivAt (p i) (dp i) (x i)) (i j : Fin N) :
    HasDerivAt (fun t => test F u p (coordLine x i t) j)
      (jac F (eval u x) du (eval p x) dp i j) 0 := by
  have ha := (hu j).comp_of_eq 0 (hasDerivAt_coordLine x i j) (by simp)
  apply (ha.mul (hasDerivAt_mulVec_eval F hp i j)).congr_deriv
  by_cases hij : i = j
  · subst j
    simp [jac, eval]
  · simp [jac, eval, hij]

theorem L_action (A : Matrix (Fin k) (Fin N) ℝ) (w x : Fin N → ℝ) :
    L A w *ᵥ x = (P A w).diag * x := by
  funext i
  rw [L, mulVec_diagonal]
  rfl

theorem cross_action (A : Matrix (Fin k) (Fin N) ℝ) (w x v : Fin N → ℝ) :
    (L A w *ᵥ x) ⬝ᵥ (B A w *ᵥ v) = (B A w *ᵥ (L A w *ᵥ x)) ⬝ᵥ v := by
  rw [dotProduct_mulVec, ← mulVec_transpose, LinearIdentity.B_symm]

theorem contract_jac (A : Matrix (Fin k) (Fin N) ℝ) (w a da z dz : Fin N → ℝ) :
    (∑ i, ∑ j, B A w i j * jac F a da z dz i j) =
      (∑ i, B A w i i * (da i * (F *ᵥ z) i)) +
      ∑ i, ∑ j, B A w i j * F i j * a i * dz j := by
  simp only [jac, of_apply, mul_add, Finset.sum_add_distrib, diagonal_apply,
    mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have he : B A w j i = B A w i j :=
    congrArg (fun M : Matrix (Fin N) (Fin N) ℝ => M i j) (LinearIdentity.B_symm A w)
  rw [he]
  ring

theorem fieldDiv_polyDiv (hk : A *ᵥ x = 0) (w a da z dz : Fin N → ℝ) :
    fieldDiv A w x (a * (F *ᵥ z)) (jac F a da z dz) =
      Weighted.polyDiv w x a da z dz (P A w) F := by
  rw [fieldDiv_eq hk, cross_action, L_action, contract_jac]
  dsimp only [Weighted.polyDiv]
  rw [show Weighted.tangent w (P A w) = B A w from rfl, ← add_assoc]
  congr 1
  simp only [dotProduct, Pi.mul_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

theorem coordDiv_test (h : IsUnit (U A (weight x))) (hk : A *ᵥ x = 0)
    (hu : ∀ i, HasDerivAt (u i) (du i) (x i)) (hp : ∀ i, HasDerivAt (p i) (dp i) (x i)) :
    coordDiv (field A (test F u p)) x =
      Weighted.polyDiv (weight x) x (eval u x) du (eval p x) dp (P A (weight x)) F := by
  rw [coordDiv_field h (hasDerivAt_test F hu hp)]
  exact fieldDiv_polyDiv F hk _ _ _ _ _

variable (S : Section N k)

private theorem inv_volume_ne_top : (volume S.K)⁻¹ ≠ ⊤ :=
  ENNReal.inv_ne_top.mpr
    ((measureReal_ne_zero_iff S.compact.measure_lt_top.ne).mp S.vol_pos.ne')

/-- Functions continuous only on the test interval are essentially bounded
under each section marginal. Their values outside the interval are irrelevant. -/
theorem top_coord (i : Fin N) {f : ℝ → ℝ} (hf : ContinuousOn f I) :
    MemLp (fun y => f (S.X y i)) ⊤ S.law := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn hf
  have hi : Integrable (fun y => f (S.X y i)) S.law :=
    (Primitives.coord_integrable S.frame i hf).smul_measure (inv_volume_ne_top S)
  apply memLp_top_of_bound hi.aestronglyMeasurable C
  exact S.ae_open.mono fun _ hx => hC _ (abs_le.mp (hx i).le)

theorem top_eval (hp : ∀ i, ContinuousOn (p i) I) (i : Fin N) :
    MemLp (fun y => eval p (S.X y) i) ⊤ S.law :=
  top_coord S i (hp i)

theorem top_slope (hp : ∀ i, ContDiffOn ℝ 1 (p i) I) (i : Fin N) :
    MemLp (fun y => slope p (S.X y) i) ⊤ S.law :=
  top_coord S i ((contDiffOn_one_iff_derivWithin
    (uniqueDiffOn_Icc (by norm_num : (-1:ℝ) < 1))).mp (hp i)).2

theorem top_mulVec_eval (hp : ∀ i, ContinuousOn (p i) I) (i : Fin N) :
    MemLp (fun y => (F *ᵥ eval p (S.X y)) i) ⊤ S.law := by
  simp only [mulVec, dotProduct]
  exact memLp_finsetSum _ fun j _ => (top_eval S hp j).const_mul (F i j)

theorem integrable_quadratic (hp : ∀ i, ContinuousOn (p i) I) :
    Integrable (fun y => eval p (S.X y) ⬝ᵥ (F *ᵥ eval p (S.X y))) S.law := by
  unfold dotProduct
  exact integrable_finsetSum _ fun i _ =>
    ((top_eval S hp i).integrable le_top).mul_of_top_left (top_mulVec_eval F S hp i)

/-- Specialize the coordinatewise mixed term to a constant basis vector.
This step works on every section, without a smallness assumption on m. -/
theorem integrable_r (i : Fin N) :
    Integrable (fun y => LinearIdentity.r S.A (S.X y) i) S.law := by
  let q := fun j : Fin N => fun _ : ℝ => (Pi.single i 1 : Fin N → ℝ) j
  have hi := Primitives.mixedField_integrable S.A S.frame (q := q) (fun _ => continuousOn_const)
  refine (hi.smul_measure (inv_volume_ne_top S)).congr ?_
  filter_upwards with y
  have hL : L S.A (weight (S.X y)) *ᵥ S.X y =
      (fun j => Primitives.ell S.A (S.frame y) j * S.X y j) := by
    funext j
    rw [L, mulVec_diagonal]
    rfl
  change (fun j => Primitives.ell S.A (S.frame y) j * S.X y j) ⬝ᵥ
    (B S.A (weight (S.X y)) *ᵥ Pi.single i 1) = _
  rw [← hL, cross_action, dotProduct_single_one]

theorem integrable_cross (hu : ∀ i, ContinuousOn (u i) I)
    (hp : ∀ i, ContinuousOn (p i) I) :
    Integrable (fun y => Cutoff.cross S.A (test F u p) (S.X y)) S.law := by
  simp only [Cutoff.cross, Cutoff.first, field, cross_action]
  unfold dotProduct
  exact integrable_finsetSum _ fun i _ => (integrable_r S i).mul_of_top_left
    ((top_eval S hu i).mul (top_mulVec_eval F S hp i))

/-- Integrability precedes cutoff removal and requires no uniform test bounds. -/
theorem integrable_polyDiv (hu : ∀ i, ContDiffOn ℝ 1 (u i) I)
    (hp : ∀ i, ContDiffOn ℝ 1 (p i) I) :
    Integrable (fun y => Weighted.polyDiv (weight (S.X y)) (S.X y)
      (eval u (S.X y)) (slope u (S.X y)) (eval p (S.X y)) (slope p (S.X y))
      (P S.A (weight (S.X y))) F) S.law := by
  have ha := top_eval S (fun i => (hu i).continuousOn)
  have hz := top_mulVec_eval F S (fun i => (hp i).continuousOn)
  have hx (i : Fin N) : Integrable (fun y => S.X y i) S.law :=
    (top_coord S i continuousOn_id).integrable le_top
  have hB := LinearIdentity.integrable_B S
  have ht (w : Fin N → ℝ) : Weighted.tangent w (P S.A w) = B S.A w := rfl
  simp only [Weighted.polyDiv, ht, ← L_action]
  apply Integrable.add
  · exact integrable_finsetSum _ fun i _ =>
      ((((hB i i).mul_of_top_left (top_slope S hu i)).sub
        (((hx i).const_mul 2).mul_of_top_left (ha i))).add
          (((integrable_r S i).const_mul 2).mul_of_top_left (ha i))).mul_of_top_left (hz i)
  · exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
      (((hB i j).mul_const (F i j)).mul_of_top_left (ha i)).mul_of_top_left (top_slope S hp j)

/-- The integrated divergence identity. Both coordinate families may be arbitrary
C¹ tests on the interval and the deterministic matrix need not be symmetric. -/
theorem integral_polyDiv (hu : ∀ i, ContDiffOn ℝ 1 (u i) I)
    (hp : ∀ i, ContDiffOn ℝ 1 (p i) I) :
    (∫ y, Weighted.polyDiv (weight (S.X y)) (S.X y)
      (eval u (S.X y)) (slope u (S.X y)) (eval p (S.X y)) (slope p (S.X y))
      (P S.A (weight (S.X y))) F ∂S.law) = 0 := by
  choose a ha ea da using fun i => extend_interval (hu i)
  choose b hb eb db using fun i => extend_interval (hp i)
  have hv : ∀ x, IsUnit (U S.A (weight x)) → ContDiffAt ℝ 1 (test F a b) x :=
    fun _ _ => (test_c1 F ha hb).contDiffAt
  have he {g f : Fin N → ℝ → ℝ} (h : ∀ i, EqOn (g i) (f i) I)
      {x : Fin N → ℝ} (hx : ∀ i, |x i| < 1) : eval g x = eval f x :=
    funext fun i => h i (abs_le.mp (hx i).le)
  apply COne.integral_div_of_test S hv (integrable_polyDiv F S hu hp)
    (integrable_cross F S (fun i => (hu i).continuousOn) (fun i => (hp i).continuousOn))
  · filter_upwards [S.ae_open] with y hx
    rw [coordDiv_test F (open_cube_posDef S.rows hx).isUnit (S.X_ker y)
      (du := slope u (S.X y)) (dp := slope p (S.X y))
      (fun i => da i _ (abs_le.mp (hx i).le)) (fun i => db i _ (abs_le.mp (hx i).le)),
      he ea hx, he eb hx]
  · filter_upwards [S.ae_open] with y hx
    rw [Cutoff.cross, Cutoff.cross, field, field, test, test, he ea hx, he eb hx]

variable {F}

/-- Section form of (polycoordinate) with a supplied bound on the inverse moment. -/
theorem polycoordinate_of_M {M : ℝ}
    (hi : Integrable (fun y => Mstar S.A (weight (S.X y))) S.law) (hM : S.M ≤ M * S.δ)
    (hF : F.PosSemidef) (hp : ∀ i, ContDiffOn ℝ 1 (p i) I)
    (hmean : ∀ i, mean (p i) = 0) (hb : ∀ i, ∀ t ∈ I, |p i t| ≤ 1)
    (hd : ∀ i, ∀ t ∈ I, |derivWithin (p i) I t| ≤ 1) :
    (∫ y, eval p (S.X y) ⬝ᵥ (F *ᵥ eval p (S.X y)) ∂S.law) ≤
      2 * F.trace + 25 * M * S.δ * Weighted.opNorm F := by
  let q := fun i => quotient (p i)
  have hq : ∀ i, ContDiffOn ℝ 1 (q i) I := fun i => quotient_c1 (hp i)
  have hI : ∀ᵐ y ∂S.law, ∀ i, S.X y i ∈ I :=
    S.ae_open.mono fun _ hx i => abs_le.mp (hx i).le
  exact Weighted.polycoordinate (μ := S.law) (ρ := S.ρ) (M := M)
    (W := fun y => weight (S.X y)) (X := S.X) (A := fun y => P S.A (weight (S.X y)))
    (V := fun y => eval q (S.X y)) (dV := fun y => slope q (S.X y))
    (Z := fun y => eval p (S.X y)) (dZ := fun y => slope p (S.X y)) hF
    (Filter.Eventually.of_forall fun _ => P_symm _ _)
    ((LinearIdentity.ae_unit S).mono fun _ hu => PWP hu)
    (S.ae_open.mono fun _ hx => weight_nonneg (Cutoff.cube_sq hx))
    (Filter.Eventually.of_forall fun _ => weight_le_one _)
    (S.ae_open.mono fun _ hx i => (hx i).le)
    (hI.mono fun _ hx i => quotient_diagonal (hp i) (hmean i) (hx i))
    (hI.mono fun _ hx i => abs_quotient_le (hb i) (hx i))
    (hI.mono fun _ hx i => abs_weight_deriv_quotient (hp i) (hmean i) (hb i) (hx i))
    (hI.mono fun _ hx i => hd i _ (hx i))
    hi hM (integrable_polyDiv F S hq hp) (integral_polyDiv F S hq hp)

/-- Equation (polycoordinate), with a constant uniform in the section, the
dimension, the positive semidefinite matrix and the normalized C¹ tests. -/
theorem polycoordinate {m₀ : ℝ} (hm : S.m ≤ m₀) (hm₀ : m₀ < 1/2)
    (hF : F.PosSemidef) (hp : ∀ i, ContDiffOn ℝ 1 (p i) I)
    (hmean : ∀ i, mean (p i) = 0) (hb : ∀ i, ∀ t ∈ I, |p i t| ≤ 1)
    (hd : ∀ i, ∀ t ∈ I, |derivWithin (p i) I t| ≤ 1) :
    (∫ y, eval p (S.X y) ⬝ᵥ (F *ᵥ eval p (S.X y)) ∂S.law) ≤
      2 * F.trace + 25 * (2 / (1 - Real.sqrt (2*m₀)))^2 * S.δ * Weighted.opNorm F :=
  polycoordinate_of_M S (S.M_integrable (hm.trans_lt hm₀))
    (S.M_le_uniform hm hm₀ (LinearIdentity.sum_Dcoord_sq_le S (hm.trans_lt hm₀)))
    hF hp hmean hb hd

/-- Smooth-test version with the family explicit, for callers using the
smooth formulation of the variable-test estimates. -/
theorem polycoordinate_smooth {m₀ : ℝ} (hm : S.m ≤ m₀) (hm₀ : m₀ < 1/2)
    (hF : F.PosSemidef) (p : Fin N → ℝ → ℝ) (hp : ∀ i, ContDiffOn ℝ ∞ (p i) I)
    (hmean : ∀ i, mean (p i) = 0) (hb : ∀ i, ∀ t ∈ I, |p i t| ≤ 1)
    (hd : ∀ i, ∀ t ∈ I, |derivWithin (p i) I t| ≤ 1) :
    (∫ y, eval p (S.X y) ⬝ᵥ (F *ᵥ eval p (S.X y)) ∂S.law) ≤
      2 * F.trace + 25 * (2 / (1 - Real.sqrt (2*m₀)))^2 * S.δ * Weighted.opNorm F :=
  polycoordinate S hm hm₀ hF (fun i => (hp i).of_le (by simp)) hmean hb hd

end CubeSections.Polycoordinate
