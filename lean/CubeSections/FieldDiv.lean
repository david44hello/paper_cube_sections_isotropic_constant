-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import CubeSections.Geometry
public import CubeSections.TestExtension
public import CubeSections.Inertia

@[expose] public section

noncomputable section

namespace CubeSections.FieldDiv

open Matrix MeasureTheory Tangent Cutoff
open scoped ContDiff

/-! §5. Exact divergences for coordinate tests. The two families need no parity
or normalization for these identities. We use the same weighted derivative
as Primitives and the same orientation of the cubic sums as Inertia.

* `coordDiv_odd` and `coordDiv_even` assume a cube point in the kernel,
  invertible U and coordinate derivatives at that point.
* `integral_oddField` and `integral_evenField` take global C¹ tests and
  `TraceIntegrable s`, supplied by `s.trace_integrable hm` for `hm : s.m < 1/2`.
  The proofs establish integrability of every term, including the cutoff flux.
* `primitives_odd` and `primitives_even` transfer these identities to the
  original interval tests given a global C¹ extension equal on [-1,1].
* `inertia_odd`, `inertia_even` and `inertia_main` supply the three identities
  in `Inertia.inertia_of_divergences`. `inertia_residual` uses the same
  polynomial tests with the general formulas.

For the bounds in §5 it remains to estimate the expectations of
`oddTest` (uniform mean zero by `avg_oddScalar`), `oddCross` and `oddCubic`.
For `even_residual` the terms are `evenCross`, `evenSquare`, the gap between
the expectation of `evenTest` and `evenLeading`, `lambdaY`, `diagCorrection`
and `evenCubic`. The last cubic uses Λᵀ. No bound on any of these terms
is a hypothesis of the identities. -/

variable {N k : ℕ} {A : Matrix (Fin k) (Fin N) ℝ} {x w : Fin N → ℝ}

abbrev Tests (N : ℕ) := Fin N → ℝ → ℝ

def val (g : Tests N) (x : Fin N → ℝ) (i : Fin N) := g i (x i)
def weightedDeriv (g : Tests N) (x : Fin N → ℝ) (i : Fin N) :=
  Primitives.fieldDeriv (g i) (x i)

def Vy (A : Matrix (Fin k) (Fin N) ℝ) (g : Tests N) (x : Fin N → ℝ) (i : Fin N) :=
  val g x i * Y A x i

def Λ (A : Matrix (Fin k) (Fin N) ℝ) (w v : Fin N → ℝ) :=
  (1 - R A w) * diagonal v * R A w

def cubic (A : Matrix (Fin k) (Fin N) ℝ) (x b : Fin N → ℝ)
    (Z : Matrix (Fin N) (Fin N) ℝ) :=
  ∑ i, ∑ j, x i * b j * Real.sqrt (weight x i * weight x j) * P A (weight x) i j ^ 2 * Z i j

theorem weightedDeriv_eq {g : Tests N} {dg : Fin N → ℝ}
    (hx : ∀ i, |x i| ≤ 1) (hg : ∀ i, HasDerivAt (g i) (dg i) (x i)) (i : Fin N) :
    weightedDeriv g x i = weight x i * dg i - 2 * x i * val g x i := by
  have hi : x i ∈ Primitives.I := abs_le.mp (hx i)
  have hd := (Primitives.hasDerivAt_w (x i)).fun_mul (hg i)
  rw [weightedDeriv, Primitives.fieldDeriv, hd.hasDerivWithinAt.derivWithin
    (uniqueDiffOn_Icc (by norm_num : (-1 : ℝ) < 1) _ hi)]
  unfold val weight Primitives.w
  ring

theorem smooth_val {g : Tests N} (hg : ∀ i, ContDiff ℝ 1 (g i)) (x : Fin N → ℝ) :
    ContDiffAt ℝ 1 (val g) x :=
  contDiffAt_pi.mpr fun i => (hg i).contDiffAt.comp x (contDiffAt_apply ℝ _ i x)

theorem smooth_Lg {g : Tests N} (hg : ∀ i, ContDiff ℝ 1 (g i))
    (x : Fin N → ℝ) (hu : IsUnit (U A (weight x))) :
    ContDiffAt ℝ 1 (Lg A g) x := by
  apply contDiffAt_pi.mpr
  intro i
  simp only [Lg, L, mulVec_diagonal]
  exact ((smooth_entry (smooth_P hu) i i).of_le (by simp)).mul
    (contDiffAt_pi.mp (smooth_val hg x) i)

theorem smooth_Y (hu : IsUnit (U A (weight x))) : ContDiffAt ℝ ∞ (Y A) x :=
  smooth_mulVec (smooth_P hu) (smooth_third x hu)

theorem smooth_Vy {g : Tests N} (hg : ∀ i, ContDiff ℝ 1 (g i))
    (x : Fin N → ℝ) (hu : IsUnit (U A (weight x))) :
    ContDiffAt ℝ 1 (Vy A g) x :=
  contDiffAt_pi.mpr fun i => (contDiffAt_pi.mp (smooth_val hg x) i).mul
    ((contDiffAt_pi.mp (smooth_Y hu) i).of_le (by simp))

theorem cross_eq (A : Matrix (Fin k) (Fin N) ℝ) (x b : Fin N → ℝ) :
    (L A (weight x) *ᵥ x) ⬝ᵥ (B A (weight x) *ᵥ b) =
      (∑ i, weight x i * l A (weight x) i * x i * b i) -
      ∑ i, Y A x i * weight x i * b i := by
  have he : (L A (weight x) *ᵥ x) ᵥ* (W (weight x) * P A (weight x) * W (weight x)) =
      W (weight x) *ᵥ Y A x := by
    rw [← mulVec_transpose, transpose_mul, transpose_mul, P_symm, W, diagonal_transpose,
      ← mulVec_mulVec, ← mulVec_mulVec]
    rfl
  rw [B, sub_mulVec, dotProduct_sub, dotProduct_mulVec _ (W _ * P _ _ * W _), he]
  simp only [dotProduct, L, W, mulVec_diagonal]
  congr 1 <;> exact Finset.sum_congr rfl fun i _ => by ring

/-! BLh. Separate the diagonal contribution to J from the cubic term. -/

def oddField (A : Matrix (Fin k) (Fin N) ℝ) (g : Tests N) (x : Fin N → ℝ) :=
  ∑ i, l A (weight x) i * weightedDeriv g x i

def oddTest (A : Matrix (Fin k) (Fin N) ℝ) (g : Tests N) (x : Fin N → ℝ) :=
  ∑ i, weight x i * l A (weight x) i ^ 2 * (weightedDeriv g x i - 2 * x i * val g x i)

def oddCross (A : Matrix (Fin k) (Fin N) ℝ) (g : Tests N) (x : Fin N → ℝ) :=
  ∑ i, Y A x i * weight x i * l A (weight x) i * val g x i

def oddCubic (A : Matrix (Fin k) (Fin N) ℝ) (g : Tests N) (x : Fin N → ℝ) :=
  cubic A x (val g x) (R A (weight x))

theorem sqrt_mul_R (A : Matrix (Fin k) (Fin N) ℝ) (hw : ∀ i, 0 ≤ w i) (i j : Fin N) :
    Real.sqrt (w i * w j) * R A w i j = w i * P A w i j * w j := by
  rw [Real.sqrt_mul (hw i), R, rootW, mul_diagonal, diagonal_mul]
  calc
    _ = Real.sqrt (w i) ^ 2 * P A w i j * Real.sqrt (w j) ^ 2 := by ring
    _ = _ := by rw [Real.sq_sqrt (hw i), Real.sq_sqrt (hw j)]

theorem J_eq (A : Matrix (Fin k) (Fin N) ℝ) (hw : ∀ i, 0 ≤ weight x i) (b : Fin N → ℝ) :
    x ⬝ᵥ (J A (weight x) *ᵥ b) =
      (∑ i, weight x i * l A (weight x) i ^ 2 * x i * b i) -
        cubic A x b (R A (weight x)) := by
  unfold cubic
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Tangent.J, B, W, mulVec, dotProduct, hadamard_apply, Matrix.sub_apply, mul_diagonal,
    diagonal_mul, sub_mul, Finset.sum_sub_distrib, mul_sub]
  congr 1
  · simp [diagonal_apply, l]
    ring
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_right_comm _ (_ ^ 2), mul_assoc _ (Real.sqrt _), sqrt_mul_R A hw]
    ring

theorem coordDiv_odd {g : Tests N} {dg : Fin N → ℝ}
    (hu : IsUnit (U A (weight x))) (hk : A *ᵥ x = 0) (hx : ∀ i, |x i| ≤ 1)
    (hg : ∀ i, HasDerivAt (g i) (dg i) (x i)) :
    coordDiv (field A (Lg A g)) x =
      oddField A g x - (oddTest A g x + 2 * oddCross A g x + 2 * oddCubic A g x) := by
  have hw : ∀ i, 0 ≤ weight x i := fun i => Inertia.w_nonneg (hx i)
  rw [coordDiv_Lg hu hg, Lg, fieldDiv_Lg hk, cross_eq, J_eq A hw]
  change _ + (_ + 2 * (_ - oddCubic A g x)) = _
  rw [mul_sub 2 _ (oddCubic A g x), ← add_sub_assoc, ← add_sub_assoc, ← sub_sub]
  congr 1
  simp only [oddField, oddTest, oddCross, dotProduct, Finset.mul_sum, L, mulVec_diagonal,
    ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [weightedDeriv_eq hx hg]
  unfold val
  ring

/-! BVy. Differentiate PWLx directly, with the differentiation index first. -/

def block (A : Matrix (Fin k) (Fin N) ℝ) (x : Fin N → ℝ) (i : Fin N) :=
  2 * x i * Y A x i + (3 * weight x i - 2) * l A (weight x) i

def dY (A : Matrix (Fin k) (Fin N) ℝ) (x : Fin N → ℝ) (i j : Fin N) :=
  P A (weight x) j i * block A x i +
    ∑ a, P A (weight x) j a * (2 * x i * weight x a * x a * P A (weight x) a i ^ 2)

def dVy (A : Matrix (Fin k) (Fin N) ℝ) (x v dv : Fin N → ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j => diagonal (fun a => dv a * Y A x a) i j + v j * dY A x i j

private theorem third_Lg (A : Matrix (Fin k) (Fin N) ℝ) :
    third A = Lg A (fun _ t => (1 - t ^ 2) * t) := by
  funext x i
  simp only [third, first, Lg, L, W, mulVec_diagonal, weight]
  ring

theorem hasDerivAt_Y (hu : IsUnit (U A (weight x))) (i j : Fin N) :
    HasDerivAt (fun t => Y A (coordLine x i t) j) (dY A x i j) 0 := by
  let b := fun a => weight x a * x a
  let db := fun a => 1 - 3 * x a ^ 2
  have hd (a : Fin N) : HasDerivAt (fun t => third A (coordLine x i t) a)
      (dLg A (weight x) x b db i a) 0 := by
    rw [third_Lg]
    exact hasDerivAt_Lg (dg := db) hu (fun a => hasDerivAt_weight_mul (x a)) i a
  have he : HasDerivAt (fun t => Y A (coordLine x i t) j)
      (∑ a, (dP A (weight x) x i j a * third A x a +
        P A (weight x) j a * dLg A (weight x) x b db i a)) 0 := by
    change HasDerivAt (fun t => ∑ a, P A (weight (coordLine x i t)) j a *
      third A (coordLine x i t) a) _ _
    apply HasDerivAt.fun_sum
    intro a _
    simpa only [coordLine_zero] using (hasDerivAt_P_entry hu i j a).fun_mul (hd a)
  apply he.congr_deriv
  simp only [dLg, of_apply, mul_add, Finset.sum_add_distrib, dY, block]
  have hdiag : (∑ a, P A (weight x) j a *
      diagonal (fun a => l A (weight x) a * db a) i a) =
      P A (weight x) j i * ((3 * weight x i - 2) * l A (weight x) i) := by
    simp [diagonal_apply, db, weight]
    ring_nf
    simp
  rw [hdiag, add_comm (∑ a, P A (weight x) j a * (dP A (weight x) x i a a * b a)), ← add_assoc]
  congr 1
  · congr 1
    change _ = P A (weight x) j i * (2 * x i *
      ∑ a, P A (weight x) i a * third A x a)
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by
      unfold dP
      ring
  · refine Finset.sum_congr rfl fun a _ => ?_
    have hs : P A (weight x) i a = P A (weight x) a i :=
      congrArg (fun M => M a i) (P_symm A (weight x))
    simp only [dP, hs, b]
    ring

theorem hasDerivAt_Vy (hu : IsUnit (U A (weight x))) {g : Tests N} {dg : Fin N → ℝ}
    (hg : ∀ i, HasDerivAt (g i) (dg i) (x i)) (i j : Fin N) :
    HasDerivAt (fun t => Vy A g (coordLine x i t) j) (dVy A x (val g x) dg i j) 0 := by
  have hv := (hg j).comp_of_eq 0 (hasDerivAt_coordLine x i j) (by simp)
  apply (hv.mul (hasDerivAt_Y hu i j)).congr_deriv
  by_cases hij : i = j
  · subst j
    simp [dVy, val]
  · simp [dVy, val, hij]

/-- Factor both BVP and Λ through the same matrix, without dividing by
weights. The resulting equalities hold even if some weights vanish. -/
def kernel (A : Matrix (Fin k) (Fin N) ℝ) (w v : Fin N → ℝ) :=
  (1 - P A w * W w) * diagonal v * P A w

theorem BVP (A : Matrix (Fin k) (Fin N) ℝ) (w v : Fin N → ℝ) :
    B A w * diagonal v * P A w = W w * kernel A w v := by
  rw [kernel, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_sub, Matrix.mul_one,
    ← Matrix.mul_assoc, B]

theorem Λ_factor (A : Matrix (Fin k) (Fin N) ℝ) (hw : ∀ i, 0 ≤ w i) (v : Fin N → ℝ) :
    Λ A w v = rootW w * kernel A w v * rootW w := by
  have hcomm : rootW w * diagonal v = diagonal v * rootW w := by
    rw [rootW, diagonal_mul_diagonal, diagonal_mul_diagonal]
    congr 1
    exact funext fun i => mul_comm _ _
  have he : rootW w * (1 - P A w * W w) = (1 - R A w) * rootW w := by
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, Matrix.one_mul, R,
      Matrix.mul_assoc _ (rootW w), rootW_sq hw, Matrix.mul_assoc]
  rw [kernel, ← Matrix.mul_assoc, ← Matrix.mul_assoc, he, Matrix.mul_assoc _ _ (diagonal v),
    hcomm, ← Matrix.mul_assoc, Matrix.mul_assoc _ (rootW w), Matrix.mul_assoc _ _ (rootW w), Λ]
  rfl

theorem BVP_diag (A : Matrix (Fin k) (Fin N) ℝ) (hw : ∀ i, 0 ≤ w i) (v : Fin N → ℝ)
    (i : Fin N) : (B A w * diagonal v * P A w) i i = Λ A w v i i := by
  rw [BVP, Λ_factor A hw, W, rootW, mul_diagonal, diagonal_mul, diagonal_mul,
    mul_right_comm, Real.mul_self_sqrt (hw i)]

theorem BVP_weight (A : Matrix (Fin k) (Fin N) ℝ) (hw : ∀ i, 0 ≤ w i) (v : Fin N → ℝ)
    (i j : Fin N) : (B A w * diagonal v * P A w) i j * w j =
      Real.sqrt (w j * w i) * Λ A w v i j := by
  rw [BVP, Λ_factor A hw, W, rootW, mul_diagonal, diagonal_mul, diagonal_mul,
    Real.sqrt_mul (hw j)]
  calc
    _ = Real.sqrt (w i) ^ 2 * kernel A w v i j * Real.sqrt (w j) ^ 2 := by
      rw [Real.sq_sqrt (hw i), Real.sq_sqrt (hw j)]
    _ = _ := by ring

def evenField (A : Matrix (Fin k) (Fin N) ℝ) (g : Tests N) (x : Fin N → ℝ) :=
  ∑ i, Y A x i * weightedDeriv g x i

def evenCross (A : Matrix (Fin k) (Fin N) ℝ) (g : Tests N) (x : Fin N → ℝ) :=
  ∑ i, weight x i * l A (weight x) i * Y A x i * weightedDeriv g x i

def evenSquare (A : Matrix (Fin k) (Fin N) ℝ) (g : Tests N) (x : Fin N → ℝ) :=
  ∑ i, weight x i * val g x i * Y A x i ^ 2

def lambdaBlock (A : Matrix (Fin k) (Fin N) ℝ) (g : Tests N) (x : Fin N → ℝ) :=
  ∑ i, Λ A (weight x) (val g x) i i * block A x i

def evenCubic (A : Matrix (Fin k) (Fin N) ℝ) (g : Tests N) (x : Fin N → ℝ) :=
  cubic A x x (Λ A (weight x) (val g x))ᵀ

theorem contract_dY_row (A : Matrix (Fin k) (Fin N) ℝ) (x v : Fin N → ℝ) (i : Fin N) :
    ∑ j, B A (weight x) i j * (v j * dY A x i j) =
      (B A (weight x) * diagonal v * P A (weight x)) i i * block A x i +
      ∑ a, (B A (weight x) * diagonal v * P A (weight x)) i a *
        (2 * x i * weight x a * x a * P A (weight x) a i ^ 2) := by
  have he (a : Fin N) : (B A (weight x) * diagonal v * P A (weight x)) i a =
      ∑ j, B A (weight x) i j * v j * P A (weight x) j a := by
    rw [Matrix.mul_apply]
    simp only [mul_diagonal]
  simp only [dY, mul_add, Finset.sum_add_distrib, Finset.mul_sum, he, Finset.sum_mul]
  congr 1
  · exact Finset.sum_congr rfl fun j _ => by ring
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    exact Finset.sum_congr rfl fun j _ => by ring

theorem contract_dY (A : Matrix (Fin k) (Fin N) ℝ) (hw : ∀ i, 0 ≤ weight x i) (g : Tests N) :
    ∑ i, ∑ j, B A (weight x) i j * (val g x j * dY A x i j) =
      lambdaBlock A g x + 2 * evenCubic A g x := by
  simp only [contract_dY_row, BVP_diag A hw, Finset.sum_add_distrib, lambdaBlock]
  congr 1
  rw [Finset.sum_comm]
  unfold evenCubic cubic
  simp only [Finset.mul_sum, transpose_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_right_comm _ (_ ^ 2), mul_assoc _ (Real.sqrt _), ← BVP_weight A hw]
  ring

theorem contract_dVy (A : Matrix (Fin k) (Fin N) ℝ) (hw : ∀ i, 0 ≤ weight x i)
    (g : Tests N) (dg : Fin N → ℝ) :
    ∑ i, ∑ j, B A (weight x) i j * dVy A x (val g x) dg i j =
      (∑ i, weight x i * (1 - weight x i * l A (weight x) i) * (dg i * Y A x i)) +
      (lambdaBlock A g x + 2 * evenCubic A g x) := by
  simp only [dVy, of_apply, mul_add, Finset.sum_add_distrib, contract_dY A hw g]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by simp [diagonal_apply, B_diag]

theorem coordDiv_even {g : Tests N} {dg : Fin N → ℝ}
    (hu : IsUnit (U A (weight x))) (hk : A *ᵥ x = 0) (hx : ∀ i, |x i| ≤ 1)
    (hg : ∀ i, HasDerivAt (g i) (dg i) (x i)) :
    coordDiv (field A (Vy A g)) x =
      evenField A g x - (evenCross A g x + 2 * evenSquare A g x) +
      (lambdaBlock A g x + 2 * evenCubic A g x) := by
  have hw : ∀ i, 0 ≤ weight x i := fun i => Inertia.w_nonneg (hx i)
  rw [coordDiv_field hu (hasDerivAt_Vy hu hg), fieldDiv_eq hk, cross_eq,
    contract_dVy A hw, ← add_assoc]
  congr 1
  simp only [evenField, evenCross, evenSquare, dotProduct, Finset.mul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [weightedDeriv_eq hx hg, Vy]
  ring

section Smooth

variable {g : Tests N}

theorem deriv_val (hg : ∀ i, ContDiff ℝ 1 (g i)) (x : Fin N → ℝ) (i : Fin N) :
    HasDerivAt (g i) (deriv (g i) (x i)) (x i) :=
  ((hg i).differentiable (by simp) (x i)).hasDerivAt

theorem coordDiv_cut_odd (hu : IsUnit (U A (weight x))) (hk : A *ᵥ x = 0)
    (hx : ∀ i, |x i| ≤ 1) (hg : ∀ i, ContDiff ℝ 1 (g i))
    {φ : ℝ → ℝ} {d : ℝ} (hφ : HasDerivAt φ d (logDet A x)) :
    coordDiv (cutField A φ (Lg A g)) x = φ (logDet A x) *
      (oddField A g x - (oddTest A g x + 2 * oddCross A g x + 2 * oddCubic A g x)) -
      2 * d * cross A (Lg A g) x := by
  rw [COne.coordDiv_cutField hu hφ (smooth_Lg hg x hu),
    coordDiv_odd (dg := fun i => deriv (g i) (x i)) hu hk hx (deriv_val hg x)]
  rfl

theorem coordDiv_cut_even (hu : IsUnit (U A (weight x))) (hk : A *ᵥ x = 0)
    (hx : ∀ i, |x i| ≤ 1) (hg : ∀ i, ContDiff ℝ 1 (g i))
    {φ : ℝ → ℝ} {d : ℝ} (hφ : HasDerivAt φ d (logDet A x)) :
    coordDiv (cutField A φ (Vy A g)) x = φ (logDet A x) *
      (evenField A g x - (evenCross A g x + 2 * evenSquare A g x) +
        (lambdaBlock A g x + 2 * evenCubic A g x)) -
      2 * d * cross A (Vy A g) x := by
  rw [COne.coordDiv_cutField hu hφ (smooth_Vy hg x hu),
    coordDiv_even (dg := fun i => deriv (g i) (x i)) hu hk hx (deriv_val hg x)]
  rfl

end Smooth

/-! Integrability for each fixed section. A finite inverse trace suffices.
All uses of boundedness in this file concern L¹ membership only. -/

theorem Y_eq_yField (A : Matrix (Fin k) (Fin N) ℝ) (z : E N) :
    Y A z.ofLp = Primitives.yField A z := by
  unfold Y first Primitives.yField
  change P A (weight z.ofLp) *ᵥ _ = P A (weight z.ofLp) *ᵥ _
  congr 1
  funext i
  rw [W, mulVec_diagonal, L, mulVec_diagonal]
  rfl

theorem R_entry (A : Matrix (Fin k) (Fin N) ℝ) (hw : ∀ i, 0 ≤ w i) (i j : Fin N) :
    R A w i j = Real.sqrt (w i * w j) * P A w i j := by
  rw [R, rootW, mul_diagonal, diagonal_mul, Real.sqrt_mul (hw i)]
  ring

theorem abs_R_le_one (hu : IsUnit (U A w)) (hw : ∀ i, 0 ≤ w i) (i j : Fin N) :
    |R A w i j| ≤ 1 := by
  have hs : (R A w).PosSemidef := by
    simpa only [R, rootW, conjTranspose_eq_transpose_of_trivial, diagonal_transpose] using
      (P_psd A hw).mul_mul_conjTranspose_same (rootW w)
  have hb (a : Fin N) : Pi.single a (1 : ℝ) ⬝ᵥ (R A w *ᵥ Pi.single a 1) ≤ 1 := by
    simp only [single_dotProduct, one_mul, mulVec, dotProduct_single, mul_one]
    rw [R_entry A hw, Real.sqrt_mul (hw a), Real.mul_self_sqrt (hw a)]
    exact wl_le_one hu hw a
  simpa [mulVec] using mixed_abs_le hs (hb i) (hb j)

theorem abs_P_le_trace (hA : A * Aᵀ = 1) (hw : ∀ i, 0 ≤ w i) (i j : Fin N) :
    |P A w i j| ≤ (T A w).trace := by
  have hb (a : Fin N) : Pi.single a (1 : ℝ) ⬝ᵥ (P A w *ᵥ Pi.single a 1) ≤ (T A w).trace := by
    simp only [single_dotProduct, one_mul, mulVec, dotProduct_single, mul_one]
    rw [← sum_l hA]
    exact Finset.single_le_sum (f := l A w) (fun b _ => l_nonneg A hw b) (Finset.mem_univ a)
  simpa [mulVec, Real.mul_self_sqrt (T_psd A hw).trace_nonneg] using
    mixed_abs_le (P_psd A hw) (hb i) (hb j)

variable (s : Section N k)

abbrev TraceIntegrable :=
  Integrable (fun z => (T s.A (weight (s.X z))).trace) s.law

theorem measurable_P (i j : Fin N) :
    Measurable (fun z => P s.A (weight (s.X z)) i j) :=
  (Primitives.measurable_proj_entry s.A i j).comp s.continuous_embed.measurable

theorem measurable_l : Measurable (fun z => l s.A (weight (s.X z))) :=
  Measurable.of_eval fun i => measurable_P s i i

theorem measurable_Y : Measurable (fun z => Y s.A (s.X z)) := by
  apply Measurable.of_eval
  intro i
  simp only [Section.X, Y_eq_yField]
  exact (Primitives.measurable_y_entry s.A i).comp s.continuous_embed.measurable

theorem integrable_P (ht : TraceIntegrable s) (i j : Fin N) :
    Integrable (fun z => P s.A (weight (s.X z)) i j) s.law := by
  apply ht.mono' (measurable_P s i j).aestronglyMeasurable
  filter_upwards [s.ae_open] with z hz
  rw [Real.norm_eq_abs]
  exact abs_P_le_trace s.rows (weight_nonneg (cube_sq hz)) i j

theorem integrable_l (ht : TraceIntegrable s) (i : Fin N) :
    Integrable (fun z => l s.A (weight (s.X z)) i) s.law := integrable_P s ht i i

theorem top_coord (i : Fin N) {f : ℝ → ℝ} (hf : Continuous f) :
    MemLp (fun z => f (s.X z i)) ⊤ s.law := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hf.continuousOn
  apply memLp_top_of_bound
    (hf.measurable.comp ((measurable_pi_apply i).comp s.measurable_X)).aestronglyMeasurable C
  exact s.ae_open.mono fun z hz => hC _ (abs_le.mp (hz i).le)

theorem top_X (i : Fin N) : MemLp (fun z => s.X z i) ⊤ s.law :=
  top_coord s i continuous_id

theorem top_wl (i : Fin N) :
    MemLp (fun z => weight (s.X z) i * l s.A (weight (s.X z)) i) ⊤ s.law := by
  have hw := top_coord s i Primitives.w_cont
  apply memLp_top_of_bound (hw.aestronglyMeasurable.mul (measurable_P s i i).aestronglyMeasurable) 1
  filter_upwards [s.ae_open] with z hz
  have hn := weight_nonneg (cube_sq hz)
  change ‖weight (s.X z) i * l s.A (weight (s.X z)) i‖ ≤ 1
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hn i) (l_nonneg s.A hn i))]
  exact wl_le_one (open_cube_posDef s.rows hz).isUnit hn i

theorem top_wY (i : Fin N) :
    MemLp (fun z => weight (s.X z) i * Y s.A (s.X z) i) ⊤ s.law := by
  obtain ⟨C, hC⟩ := Primitives.weighted_y_bound s.A i
  have hw := top_coord s i Primitives.w_cont
  have hy := (measurable_pi_apply i).comp (measurable_Y s)
  apply memLp_top_of_bound (hw.aestronglyMeasurable.mul hy.aestronglyMeasurable) C
  filter_upwards [s.ae_open] with z hz
  change ‖weight (s.X z) i * Y s.A (s.X z) i‖ ≤ C
  rw [Real.norm_eq_abs, Section.X, Y_eq_yField]
  exact hC (s.embed z) (fun j => abs_le.mp (hz j).le)

theorem measurable_R (i j : Fin N) :
    Measurable (fun z => R s.A (weight (s.X z)) i j) := by
  have hw (a : Fin N) : Measurable (fun z => weight (s.X z) a) :=
    Primitives.w_cont.measurable.comp ((measurable_pi_apply a).comp s.measurable_X)
  simp only [R, rootW, mul_diagonal, diagonal_mul]
  exact ((hw i).sqrt.mul (measurable_P s i j)).mul (hw j).sqrt

theorem top_R (i j : Fin N) :
    MemLp (fun z => R s.A (weight (s.X z)) i j) ⊤ s.law := by
  apply memLp_top_of_bound (measurable_R s i j).aestronglyMeasurable 1
  filter_upwards [s.ae_open] with z hz
  rw [Real.norm_eq_abs]
  exact abs_R_le_one (open_cube_posDef s.rows hz).isUnit (weight_nonneg (cube_sq hz)) i j

private theorem top_mul {f g : E (N-k) → ℝ} (hf : MemLp f ⊤ s.law)
    (hg : MemLp g ⊤ s.law) : MemLp (fun z => f z * g z) ⊤ s.law :=
  hf.mul hg

theorem integrable_Y (ht : TraceIntegrable s) (i : Fin N) :
    Integrable (fun z => Y s.A (s.X z) i) s.law := by
  have hi (a : Fin N) := (integrable_P s ht i a).mul_of_top_left
    (top_mul s (top_wl s a) (top_X s a))
  refine (integrable_finsetSum Finset.univ (fun a _ => hi a)).congr ?_
  exact Filter.Eventually.of_forall fun z => by
    change _ = ∑ a, P s.A (weight (s.X z)) i a * (W (weight (s.X z)) *ᵥ first s.A (s.X z)) a
    simp only [first, W, L, mulVec_diagonal, Pi.mul_apply, mul_assoc]

variable {g : Tests N}

theorem integrable_weightedSq_Y (ht : TraceIntegrable s) :
    Integrable (fun z => Inertia.weightedSq (s.X z) (Y s.A (s.X z))) s.law := by
  simp only [Inertia.weightedSq, sq, ← mul_assoc]
  exact integrable_finsetSum _ fun i _ =>
    (integrable_Y s ht i).mul_of_top_right (top_wY s i)

theorem top_val (hg : ∀ i, Continuous (g i)) (i : Fin N) :
    MemLp (fun z => val g (s.X z) i) ⊤ s.law := top_coord s i (hg i)

theorem top_weightedDeriv (hg : ∀ i, ContDiff ℝ 1 (g i)) (i : Fin N) :
    MemLp (fun z => weightedDeriv g (s.X z) i) ⊤ s.law := by
  have hw : ContDiff ℝ 1 Primitives.w := Primitives.w_smooth.of_le (by simp)
  have hc := (hw.mul (hg i)).continuous_deriv le_rfl
  refine (memLp_congr_ae ?_).mp (top_coord s i hc)
  filter_upwards [s.ae_open] with z hz
  have hi : s.X z i ∈ Primitives.I := abs_le.mp (hz i).le
  have hd := ((hw.mul (hg i)).differentiable one_ne_zero (s.X z i)).hasDerivAt
  exact (hd.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc (by norm_num : (-1 : ℝ) < 1) _ hi)).symm

theorem Λ_apply (A : Matrix (Fin k) (Fin N) ℝ) (w v : Fin N → ℝ) (i j : Fin N) :
    Λ A w v i j =
      ∑ a, ((1 : Matrix (Fin N) (Fin N) ℝ) i a - R A w i a) * v a * R A w a j := by
  rw [Λ, Matrix.mul_apply]
  simp only [mul_diagonal, Matrix.sub_apply]

theorem measurable_Λ (hg : ∀ i, Continuous (g i)) (i j : Fin N) :
    Measurable (fun z => Λ s.A (weight (s.X z)) (val g (s.X z)) i j) := by
  simp only [Λ_apply]
  apply Finset.measurable_fun_sum
  intro a _
  have hv : Measurable (fun z => val g (s.X z) a) :=
    (hg a).measurable.comp ((measurable_pi_apply a).comp s.measurable_X)
  exact ((measurable_const.sub (measurable_R s i a)).mul hv).mul (measurable_R s a j)

theorem top_Λ (hg : ∀ i, Continuous (g i)) (i j : Fin N) :
    MemLp (fun z => Λ s.A (weight (s.X z)) (val g (s.X z)) i j) ⊤ s.law := by
  simp only [Λ_apply]
  exact memLp_finsetSum _ fun a _ => top_mul s (top_mul s
    ((memLp_top_const _).sub (top_R s i a)) (top_val s hg a)) (top_R s a j)

theorem integrable_cubic (ht : TraceIntegrable s) {b : (Fin N → ℝ) → Fin N → ℝ}
    {Z : (Fin N → ℝ) → Matrix (Fin N) (Fin N) ℝ}
    (hb : ∀ j, MemLp (fun z => b (s.X z) j) ⊤ s.law)
    (hZ : ∀ i j, MemLp (fun z => Z (s.X z) i j) ⊤ s.law) :
    Integrable (fun z => cubic s.A (s.X z) (b (s.X z)) (Z (s.X z))) s.law := by
  unfold cubic
  apply integrable_finsetSum
  intro i _
  apply integrable_finsetSum
  intro j _
  have hc := top_mul s (top_mul s (top_X s i) (hb j)) (top_mul s (top_R s i j) (hZ i j))
  refine ((integrable_P s ht i j).mul_of_top_left hc).congr ?_
  filter_upwards [s.ae_open] with z hz
  rw [Pi.mul_apply, R_entry s.A (weight_nonneg (cube_sq hz))]
  ring

theorem integrable_oddCubic (ht : TraceIntegrable s) (hg : ∀ i, Continuous (g i)) :
    Integrable (fun z => oddCubic s.A g (s.X z)) s.law :=
  integrable_cubic s ht (b := val g) (Z := fun x => R s.A (weight x))
    (top_val s hg) (top_R s)

theorem integrable_evenCubic (ht : TraceIntegrable s) (hg : ∀ i, Continuous (g i)) :
    Integrable (fun z => evenCubic s.A g (s.X z)) s.law :=
  integrable_cubic s ht (b := id) (Z := fun x => (Λ s.A (weight x) (val g x))ᵀ)
    (top_X s) (fun i j => top_Λ s hg j i)

theorem integrable_oddField (ht : TraceIntegrable s) (hg : ∀ i, ContDiff ℝ 1 (g i)) :
    Integrable (fun z => oddField s.A g (s.X z)) s.law := by
  unfold oddField
  exact integrable_finsetSum _ fun i _ =>
    (integrable_l s ht i).mul_of_top_left (top_weightedDeriv s hg i)

theorem integrable_oddTest (ht : TraceIntegrable s) (hg : ∀ i, ContDiff ℝ 1 (g i)) :
    Integrable (fun z => oddTest s.A g (s.X z)) s.law := by
  unfold oddTest
  apply integrable_finsetSum
  intro i _
  have hb := (top_weightedDeriv s hg i).sub
    (top_mul s ((top_X s i).const_mul 2) (top_val s (fun j => (hg j).continuous) i))
  have hi := (integrable_l s ht i).mul_of_top_right (top_wl s i)
  simp only [sq, ← mul_assoc]
  exact hi.mul_of_top_left hb

theorem integrable_oddCross (ht : TraceIntegrable s) (hg : ∀ i, Continuous (g i)) :
    Integrable (fun z => oddCross s.A g (s.X z)) s.law := by
  unfold oddCross
  apply integrable_finsetSum
  intro i _
  simp only [mul_assoc (Y _ _ _) (weight _ _) (l _ _ _)]
  exact ((integrable_Y s ht i).mul_of_top_left (top_wl s i)).mul_of_top_left (top_val s hg i)

theorem integrable_evenField (ht : TraceIntegrable s) (hg : ∀ i, ContDiff ℝ 1 (g i)) :
    Integrable (fun z => evenField s.A g (s.X z)) s.law := by
  unfold evenField
  exact integrable_finsetSum _ fun i _ =>
    (integrable_Y s ht i).mul_of_top_left (top_weightedDeriv s hg i)

theorem integrable_evenCross (ht : TraceIntegrable s) (hg : ∀ i, ContDiff ℝ 1 (g i)) :
    Integrable (fun z => evenCross s.A g (s.X z)) s.law := by
  unfold evenCross
  exact integrable_finsetSum _ fun i _ =>
    ((integrable_Y s ht i).mul_of_top_right (top_wl s i)).mul_of_top_left
      (top_weightedDeriv s hg i)

theorem integrable_evenSquare (ht : TraceIntegrable s) (hg : ∀ i, Continuous (g i)) :
    Integrable (fun z => evenSquare s.A g (s.X z)) s.law := by
  unfold evenSquare
  apply integrable_finsetSum
  intro i _
  have h := (integrable_Y s ht i).mul_of_top_right (top_wY s i)
  refine (h.mul_of_top_left (top_val s hg i)).congr ?_
  exact Filter.Eventually.of_forall fun z => by
    simp only [Pi.mul_apply]
    ring

theorem integrable_lambdaBlock (ht : TraceIntegrable s) (hg : ∀ i, Continuous (g i)) :
    Integrable (fun z => lambdaBlock s.A g (s.X z)) s.law := by
  unfold lambdaBlock
  apply integrable_finsetSum
  intro i _
  have hf := top_coord s i (f := fun t => 3 * Primitives.w t - 2)
    ((continuous_const.mul Primitives.w_cont).sub continuous_const)
  have h₁ := (integrable_Y s ht i).mul_of_top_right ((top_X s i).const_mul 2)
  have h₂ := (integrable_l s ht i).mul_of_top_right hf
  exact (h₁.add h₂).mul_of_top_right (top_Λ s hg i i)

theorem integrable_cross {u : (Fin N → ℝ) → Fin N → ℝ}
    (hu : ∀ i, Integrable (fun z => u (s.X z) i) s.law) :
    Integrable (fun z => cross s.A u (s.X z)) s.law := by
  simp only [cross, first, field, cross_eq]
  apply Integrable.sub'
  · exact integrable_finsetSum _ fun i _ =>
      (hu i).mul_of_top_right (top_mul s (top_wl s i) (top_X s i))
  · simp only [mul_comm (Y _ _ _) (weight _ _)]
    exact integrable_finsetSum _ fun i _ => (hu i).mul_of_top_right (top_wY s i)

theorem integrable_cross_Lg (ht : TraceIntegrable s) (hg : ∀ i, Continuous (g i)) :
    Integrable (fun z => cross s.A (Lg s.A g) (s.X z)) s.law := by
  apply integrable_cross
  intro i
  simp only [Lg, L, mulVec_diagonal]
  exact (integrable_l s ht i).mul_of_top_left (top_val s hg i)

theorem integrable_cross_Vy (ht : TraceIntegrable s) (hg : ∀ i, Continuous (g i)) :
    Integrable (fun z => cross s.A (Vy s.A g) (s.X z)) s.law :=
  integrable_cross s fun i => (integrable_Y s ht i).mul_of_top_right (top_val s hg i)

/-! Uncut, integrated forms of the two evaluations. -/

theorem integral_zero_of_div {u : (Fin N → ℝ) → Fin N → ℝ}
    (hu : ∀ x, IsUnit (U s.A (weight x)) → ContDiffAt ℝ 1 u x)
    (hc : Integrable (fun z => cross s.A u (s.X z)) s.law)
    {F : E (N - k) → ℝ} (hf : Integrable F s.law)
    (he : ∀ᵐ z ∂s.law, coordDiv (field s.A u) (s.X z) = F z) :
    (∫ z, F z ∂s.law) = 0 :=
  COne.integral_div_of_test s hu hf hc he (Filter.Eventually.of_forall fun _ => rfl)

/-- The exact identity for odd tests, for arbitrary C¹ coordinate tests. -/
theorem integral_oddField (ht : TraceIntegrable s) (hg : ∀ i, ContDiff ℝ 1 (g i)) :
    (∫ z, oddField s.A g (s.X z) ∂s.law) =
      (∫ z, oddTest s.A g (s.X z) ∂s.law) +
      2 * (∫ z, oddCross s.A g (s.X z) ∂s.law) +
      2 * ∫ z, oddCubic s.A g (s.X z) ∂s.law := by
  have hc := fun i => (hg i).continuous
  have h₀ := integrable_oddField s ht hg
  have h₁ := integrable_oddTest s ht hg
  have h₂ := (integrable_oddCross s ht hc).const_mul 2
  have h₃ := (integrable_oddCubic s ht hc).const_mul 2
  have hd := h₀.sub' ((h₁.fun_add h₂).fun_add h₃)
  have he := integral_zero_of_div s (smooth_Lg hg) (integrable_cross_Lg s ht hc) hd
    (s.ae_open.mono fun z hz => coordDiv_odd (dg := fun i => deriv (g i) (s.X z i))
      (open_cube_posDef s.rows hz).isUnit (s.X_ker z) (fun i => (hz i).le) (deriv_val hg _))
  rw [integral_sub h₀ ((h₁.fun_add h₂).fun_add h₃), integral_add (h₁.fun_add h₂) h₃,
    integral_add h₁ h₂, integral_const_mul, integral_const_mul] at he
  exact sub_eq_zero.mp he

/-- The exact identity for even tests. The last sum uses Λ transposed. -/
theorem integral_evenField (ht : TraceIntegrable s) (hg : ∀ i, ContDiff ℝ 1 (g i)) :
    (∫ z, evenField s.A g (s.X z) ∂s.law) =
      (∫ z, evenCross s.A g (s.X z) ∂s.law) +
      2 * (∫ z, evenSquare s.A g (s.X z) ∂s.law) -
      (∫ z, lambdaBlock s.A g (s.X z) ∂s.law) -
      2 * ∫ z, evenCubic s.A g (s.X z) ∂s.law := by
  have hc := fun i => (hg i).continuous
  have h₀ := integrable_evenField s ht hg
  have h₁ := integrable_evenCross s ht hg
  have h₂ := (integrable_evenSquare s ht hc).const_mul 2
  have h₃ := integrable_lambdaBlock s ht hc
  have h₄ := (integrable_evenCubic s ht hc).const_mul 2
  have hd := (h₀.sub' (h₁.fun_add h₂)).fun_add (h₃.fun_add h₄)
  have he := integral_zero_of_div s (smooth_Vy hg) (integrable_cross_Vy s ht hc) hd
    (s.ae_open.mono fun z hz => coordDiv_even (dg := fun i => deriv (g i) (s.X z i))
      (open_cube_posDef s.rows hz).isUnit (s.X_ker z) (fun i => (hz i).le) (deriv_val hg _))
  rw [integral_add (h₀.sub' (h₁.fun_add h₂)) (h₃.fun_add h₄), integral_sub h₀ (h₁.fun_add h₂),
    integral_add h₁ h₂, integral_add h₃ h₄, integral_const_mul, integral_const_mul] at he
  linarith only [he]

/-! The two polynomial tests for the inertia estimate. These statements match
the arguments hodd and heven of Inertia.inertia_of_divergences. -/

def inertiaΛ (z : E (N-k)) :=
  Λ s.A (weight (s.X z)) (val (fun _ => Inertia.v) (s.X z))

theorem measurable_inertia_diag :
    Measurable (fun z i => inertiaΛ s z i i) := by
  have hc : Continuous Inertia.v := Primitives.w_cont
  exact Measurable.of_eval fun i =>
    measurable_Λ s (g := fun _ => Inertia.v) (fun _ => hc) i i

theorem weightedDeriv_h (hx : ∀ i, |x i| ≤ 1) (i : Fin N) :
    weightedDeriv (fun _ => Inertia.h) x i = Inertia.dh (x i) :=
  (Inertia.wh_deriv (x i)).hasDerivWithinAt.derivWithin
    (uniqueDiffOn_Icc (by norm_num : (-1 : ℝ) < 1) _ (abs_le.mp (hx i)))

theorem weightedDeriv_v (hx : ∀ i, |x i| ≤ 1) (i : Fin N) :
    weightedDeriv (fun _ => Inertia.v) x i = Inertia.dv (x i) :=
  (Inertia.wv_deriv (x i)).hasDerivWithinAt.derivWithin
    (uniqueDiffOn_Icc (by norm_num : (-1 : ℝ) < 1) _ (abs_le.mp (hx i)))

theorem inertia_odd_lhs :
    (∫ z, Inertia.oddField (s.X z) (l s.A (weight (s.X z))) ∂s.law) =
      ∫ z, oddField s.A (fun _ => Inertia.h) (s.X z) ∂s.law := by
  apply integral_congr_ae
  filter_upwards [s.ae_open] with z hz
  simp only [oddField, weightedDeriv_h (x := s.X z) (fun i => (hz i).le), Inertia.oddField]

theorem inertia_odd (hm : s.m < 1/2) :
    (∫ z, Inertia.oddField (s.X z) (l s.A (weight (s.X z))) ∂s.law) =
      (∫ z, Inertia.weightedTest Inertia.oddTest (s.X z) (l s.A (weight (s.X z))) ∂s.law) +
      2 * (∫ z, Inertia.oddCross (s.X z) (l s.A (weight (s.X z))) (Y s.A (s.X z)) ∂s.law) +
      2 * ∫ z, Inertia.cubic (s.X z) Inertia.h (P s.A (weight (s.X z)))
        (R s.A (weight (s.X z))) ∂s.law := by
  have hg : ∀ _i : Fin N, ContDiff ℝ 1 Inertia.h := by
    intro i
    unfold Inertia.h Inertia.w
    fun_prop
  rw [inertia_odd_lhs s, integral_oddField s (g := fun _ => Inertia.h) (s.trace_integrable hm) hg]
  congr 2
  apply integral_congr_ae
  filter_upwards [s.ae_open] with z hz
  simp only [oddTest, weightedDeriv_h (x := s.X z) (fun i => (hz i).le)]
  rfl

theorem inertia_even_lhs :
    (∫ z, Inertia.evenField (s.X z) (Y s.A (s.X z)) ∂s.law) =
      ∫ z, evenField s.A (fun _ => Inertia.v) (s.X z) ∂s.law := by
  apply integral_congr_ae
  filter_upwards [s.ae_open] with z hz
  simp only [evenField, weightedDeriv_v (x := s.X z) (fun i => (hz i).le), Inertia.evenField]

theorem inertia_even (hm : s.m < 1/2) :
    (∫ z, Inertia.evenField (s.X z) (Y s.A (s.X z)) ∂s.law) =
      (∫ z, Inertia.evenCross (s.X z) (l s.A (weight (s.X z))) (Y s.A (s.X z)) ∂s.law) +
      2 * (∫ z, Inertia.evenSquare (s.X z) (Y s.A (s.X z)) ∂s.law) -
      (∫ z, Inertia.lambdaBlock (s.X z) (l s.A (weight (s.X z))) (Y s.A (s.X z))
        (fun i => inertiaΛ s z i i) ∂s.law) -
      2 * ∫ z, Inertia.cubic (s.X z) id (P s.A (weight (s.X z)))
        (fun i j => inertiaΛ s z j i) ∂s.law := by
  have hg : ∀ _i : Fin N, ContDiff ℝ 1 Inertia.v := by
    intro i
    unfold Inertia.v Inertia.w
    fun_prop
  rw [inertia_even_lhs s, integral_evenField s (g := fun _ => Inertia.v) (s.trace_integrable hm) hg]
  congr 3
  apply integral_congr_ae
  filter_upwards [s.ae_open] with z hz
  simp only [evenCross, weightedDeriv_v (x := s.X z) (fun i => (hz i).le)]
  rfl

theorem inertia_main (hm : s.m < 1/2) :
    s.D = (∫ z, Inertia.diagonal (s.X z) (l s.A (weight (s.X z))) ∂s.law) +
      2 * ∫ z, Inertia.mixed (s.X z) (Y s.A (s.X z)) ∂s.law := by
  rw [s.D_identity]
  exact Cutoff.inertia_main_sums s.rows s.ρ_le_m hm s.measurable_X s.ae_open s.ae_ker
    s.flux_first s.flux_id

/-! Primitives uses EuclideanSpace and a normalized set integral. On the section
these are exactly the two left sides above. All values and weighted derivatives
can be transferred from a global extension by equality on the closed interval. -/

theorem expect_oddField (q : Tests N) :
    Primitives.expect s.frame (Primitives.oddField s.A q) =
      ∫ z, oddField s.A q (s.X z) ∂s.law := by
  rw [s.law_integral]
  rfl

theorem expect_evenField (q : Tests N) :
    Primitives.expect s.frame (Primitives.evenField s.A q) =
      ∫ z, evenField s.A q (s.X z) ∂s.law := by
  rw [s.law_integral]
  change _ = (∫ z in s.K, ∑ i, Y s.A (s.embed z).ofLp i *
    Primitives.fieldDeriv (q i) (s.embed z i)) / s.vol
  simp only [Y_eq_yField]
  rfl

variable {q : Tests N}

theorem val_congr (he : ∀ i, Set.EqOn (g i) (q i) Primitives.I)
    (hx : ∀ i, |x i| ≤ 1) : val g x = val q x :=
  funext fun i => he i (abs_le.mp (hx i))

theorem weightedDeriv_congr (he : ∀ i, Set.EqOn (g i) (q i) Primitives.I)
    (hx : ∀ i, |x i| ≤ 1) : weightedDeriv g x = weightedDeriv q x := by
  funext i
  exact derivWithin_congr (fun t ht => congrArg (Primitives.w t * ·) (he i ht))
    (congrArg (Primitives.w (x i) * ·) (he i (abs_le.mp (hx i))))

theorem integral_congr_test (he : ∀ i, Set.EqOn (g i) (q i) Primitives.I)
    (F : Tests N → (Fin N → ℝ) → ℝ)
    (hF : ∀ x, val g x = val q x → weightedDeriv g x = weightedDeriv q x → F g x = F q x) :
    (∫ z, F g (s.X z) ∂s.law) = ∫ z, F q (s.X z) ∂s.law := by
  apply integral_congr_ae
  filter_upwards [s.ae_open] with z hz
  exact hF _ (val_congr he fun i => (hz i).le) (weightedDeriv_congr he fun i => (hz i).le)

/-- Every term uses the original interval test q. The extension g appears
only in the hypotheses. -/
theorem primitives_odd (ht : TraceIntegrable s) (hg : ∀ i, ContDiff ℝ 1 (g i))
    (he : ∀ i, Set.EqOn (g i) (q i) Primitives.I) :
    Primitives.expect s.frame (Primitives.oddField s.A q) =
      (∫ z, oddTest s.A q (s.X z) ∂s.law) +
      2 * (∫ z, oddCross s.A q (s.X z) ∂s.law) +
      2 * ∫ z, oddCubic s.A q (s.X z) ∂s.law := by
  rw [expect_oddField,
    ← integral_congr_test s he (oddField s.A) (fun x _ hd => by simp only [oddField, hd]),
    ← integral_congr_test s he (oddTest s.A) (fun x hv hd => by simp only [oddTest, hv, hd]),
    ← integral_congr_test s he (oddCross s.A) (fun x hv _ => by simp only [oddCross, hv]),
    ← integral_congr_test s he (oddCubic s.A) (fun x hv _ => by simp only [oddCubic, hv])]
  exact integral_oddField s ht hg

theorem primitives_even (ht : TraceIntegrable s) (hg : ∀ i, ContDiff ℝ 1 (g i))
    (he : ∀ i, Set.EqOn (g i) (q i) Primitives.I) :
    Primitives.expect s.frame (Primitives.evenField s.A q) =
      (∫ z, evenCross s.A q (s.X z) ∂s.law) +
      2 * (∫ z, evenSquare s.A q (s.X z) ∂s.law) -
      (∫ z, lambdaBlock s.A q (s.X z) ∂s.law) -
      2 * ∫ z, evenCubic s.A q (s.X z) ∂s.law := by
  rw [expect_evenField,
    ← integral_congr_test s he (evenField s.A) (fun x _ hd => by simp only [evenField, hd]),
    ← integral_congr_test s he (evenCross s.A) (fun x _ hd => by simp only [evenCross, hd]),
    ← integral_congr_test s he (evenSquare s.A) (fun x hv _ => by simp only [evenSquare, hv]),
    ← integral_congr_test s he (lambdaBlock s.A) (fun x hv _ => by simp only [lambdaBlock, hv]),
    ← integral_congr_test s he (evenCubic s.A) (fun x hv _ => by simp only [evenCubic, hv])]
  exact integral_evenField s ht hg

/-! Signed terms for uniform and diagonal replacement. These are identities,
with no estimates or test normalization. -/

def oddScalar (f : ℝ → ℝ) (t : ℝ) := Primitives.fieldDeriv f t - 2 * t * f t

theorem oddTest_eq (A : Matrix (Fin k) (Fin N) ℝ) (g : Tests N) (x : Fin N → ℝ) :
    oddTest A g x =
      ∑ i, weight x i * l A (weight x) i ^ 2 * oddScalar (g i) (x i) := rfl

/-- The scalar term left by BLh integrates to zero on the full interval,
since w times this scalar is the derivative of w²h. -/
theorem avg_oddScalar {f : ℝ → ℝ} (hf : ContDiffOn ℝ 1 f Primitives.I) :
    Primitives.avg (fun t => Primitives.w t * oddScalar f t) = 0 := by
  have hw : ContDiffOn ℝ 1 Primitives.w Primitives.I :=
    (Primitives.w_smooth.of_le (by simp)).contDiffOn
  have hg : ContDiffOn ℝ 1 (fun t => Primitives.w t * f t) Primitives.I := hw.mul hf
  obtain ⟨hd, hc⟩ := (contDiffOn_one_iff_derivWithin
    (uniqueDiffOn_Icc (by norm_num : (-1 : ℝ) < 1))).mp hg
  have he : ContinuousOn (fun t => Primitives.w t * oddScalar f t) Primitives.I :=
    hw.continuousOn.mul (hc.sub ((continuousOn_const.mul continuousOn_id).mul hf.continuousOn))
  have hi : (∫ t in (-1 : ℝ)..1, Primitives.w t * oddScalar f t) =
      Primitives.w 1 * (Primitives.w 1 * f 1) -
      Primitives.w (-1) * (Primitives.w (-1) * f (-1)) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
      (f := fun t => Primitives.w t * (Primitives.w t * f t)) (by norm_num)
      (hw.continuousOn.mul hg.continuousOn) ?_ (he.intervalIntegrable_of_Icc (by norm_num))
    intro t ht
    have hd' := (hd t (Set.Ioo_subset_Icc_self ht)).hasDerivWithinAt.hasDerivAt
      (Icc_mem_nhds ht.1 ht.2)
    apply ((Primitives.hasDerivAt_w t).fun_mul hd').congr_deriv
    unfold oddScalar Primitives.fieldDeriv
    ring
  rw [Primitives.avg, hi]
  norm_num [Primitives.w]

def evenScalar (μ : ℝ) (f : ℝ → ℝ) (t : ℝ) :=
  (f t - μ) * (3 * Primitives.w t - 2)

def evenTest (A : Matrix (Fin k) (Fin N) ℝ) (g : Tests N) (μ : ℝ) (x : Fin N → ℝ) :=
  ∑ i, weight x i * l A (weight x) i ^ 2 * evenScalar μ (g i) (x i)

def lambdaY (A : Matrix (Fin k) (Fin N) ℝ) (g : Tests N) (x : Fin N → ℝ) :=
  ∑ i, Λ A (weight x) (val g x) i i * x i * Y A x i

def diagCorrection (A : Matrix (Fin k) (Fin N) ℝ) (g : Tests N) (μ : ℝ) (x : Fin N → ℝ) :=
  ∑ i, (3 * weight x i - 2) * l A (weight x) i *
    (Λ A (weight x) (val g x) i i - (val g x i - μ) * weight x i * l A (weight x) i)

theorem lambdaBlock_eq (A : Matrix (Fin k) (Fin N) ℝ) (g : Tests N) (μ : ℝ) (x : Fin N → ℝ) :
    lambdaBlock A g x = evenTest A g μ x + 2 * lambdaY A g x + diagCorrection A g μ x := by
  simp only [lambdaBlock, block, evenTest, evenScalar, lambdaY, diagCorrection,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [show Primitives.w (x i) = weight x i from rfl]
  unfold val
  ring

theorem integrable_evenTest (ht : TraceIntegrable s) (hg : ∀ i, Continuous (g i)) (μ : ℝ) :
    Integrable (fun z => evenTest s.A g μ (s.X z)) s.law := by
  unfold evenTest
  apply integrable_finsetSum
  intro i _
  have hc : Continuous (evenScalar μ (g i)) :=
    ((hg i).sub continuous_const).mul ((continuous_const.mul Primitives.w_cont).sub continuous_const)
  have hi := (integrable_l s ht i).mul_of_top_right (top_wl s i)
  simp only [sq, ← mul_assoc]
  exact hi.mul_of_top_left (top_coord s i hc)

theorem integrable_lambdaY (ht : TraceIntegrable s) (hg : ∀ i, Continuous (g i)) :
    Integrable (fun z => lambdaY s.A g (s.X z)) s.law := by
  unfold lambdaY
  exact integrable_finsetSum _ fun i _ => (integrable_Y s ht i).mul_of_top_right
    (top_mul s (top_Λ s hg i i) (top_X s i))

theorem integrable_diagCorrection (ht : TraceIntegrable s) (hg : ∀ i, Continuous (g i)) (μ : ℝ) :
    Integrable (fun z => diagCorrection s.A g μ (s.X z)) s.law := by
  refine ((integrable_lambdaBlock s ht hg).sub' ((integrable_evenTest s ht hg μ).fun_add
    ((integrable_lambdaY s ht hg).const_mul 2))).congr ?_
  exact Filter.Eventually.of_forall fun z => by
    simp only [lambdaBlock_eq s.A g μ, add_sub_cancel_left]

theorem integral_lambdaBlock (ht : TraceIntegrable s) (hg : ∀ i, Continuous (g i)) (μ : ℝ) :
    (∫ z, lambdaBlock s.A g (s.X z) ∂s.law) =
      (∫ z, evenTest s.A g μ (s.X z) ∂s.law) +
      2 * (∫ z, lambdaY s.A g (s.X z) ∂s.law) +
      ∫ z, diagCorrection s.A g μ (s.X z) ∂s.law := by
  have hi := integrable_evenTest s ht hg μ
  have hj := (integrable_lambdaY s ht hg).const_mul 2
  simp only [lambdaBlock_eq s.A g μ]
  rw [integral_add (hi.fun_add hj) (integrable_diagCorrection s ht hg μ), integral_add hi hj,
    integral_const_mul]

/-- The centered deterministic term of (evenfield), with the positive sign
used when moving it to the left side. -/
def evenLeading (A : Matrix (Fin k) (Fin N) ℝ) (g : Tests N) (μ : ℝ) :=
  9 / 4 * ∑ i, rho A i ^ 2 *
    Primitives.avg (fun t => Primitives.w t * evenScalar μ (g i) t)

theorem evenLeading_zero (A : Matrix (Fin k) (Fin N) ℝ) (g : Tests N) :
    evenLeading A g 0 = 9 / 4 * Primitives.evenMain A g := by
  simp only [evenLeading, Primitives.evenMain, evenScalar, sub_zero, mul_assoc]
  rfl

/-- Exact signed decomposition, including the two distinct diagonal errors
and the cubic term. The parameter μ can be chosen after integration. -/
theorem even_residual (ht : TraceIntegrable s) (hg : ∀ i, ContDiff ℝ 1 (g i)) (μ : ℝ) :
    (∫ z, evenField s.A g (s.X z) ∂s.law) + evenLeading s.A g μ =
      (∫ z, evenCross s.A g (s.X z) ∂s.law) +
      2 * (∫ z, evenSquare s.A g (s.X z) ∂s.law) -
      ((∫ z, evenTest s.A g μ (s.X z) ∂s.law) - evenLeading s.A g μ) -
      2 * (∫ z, lambdaY s.A g (s.X z) ∂s.law) -
      (∫ z, diagCorrection s.A g μ (s.X z) ∂s.law) -
      2 * ∫ z, evenCubic s.A g (s.X z) ∂s.law := by
  rw [integral_evenField s ht hg, integral_lambdaBlock s ht (fun i => (hg i).continuous) μ]
  ring


theorem inertia_trace :
    ∀ᵐ z ∂s.law, Inertia.traceWL (s.X z) (l s.A (weight (s.X z))) = (k : ℝ) :=
  s.ae_open.mono fun _ hz => sum_wl (open_cube_posDef s.rows hz).isUnit

theorem inertia_leading :
    evenLeading s.A (fun _ => Inertia.v) (4/5) = 9/4 * (16/175) * s.δ :=
  Inertia.leading_even s.ρ

/-- The exact remainder in the inertia expansion. Rewrite the first integral
with integral_oddField and the parenthesized residual with even_residual.
The sole size restriction supplies integrability and the inertia identity. -/
theorem inertia_residual (hm : s.m < 1/2) :
    s.D - (2/5 * (k : ℝ) + 18/175 * s.δ) =
      3/5 * (∫ z, oddField s.A (fun _ => Inertia.h) (s.X z) ∂s.law) -
      1/2 * ((∫ z, evenField s.A (fun _ => Inertia.v) (s.X z) ∂s.law) +
        evenLeading s.A (fun _ => Inertia.v) (4/5)) := by
  have ht := inertia_trace s
  have hi := Inertia.oddField_integrable s.measurable_X (measurable_l s)
    (s.ae_open.mono fun _ hz i => (hz i).le)
    (s.ae_open.mono fun _ hz => l_nonneg s.A (weight_nonneg (cube_sq hz))) ht
  rw [← inertia_odd_lhs s, ← inertia_even_lhs s]
  exact Inertia.inertia_residual s.ρ ht hi (inertia_main s hm)

end CubeSections.FieldDiv

