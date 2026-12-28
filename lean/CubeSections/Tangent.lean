-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import CubeSections.Analysis

@[expose] public section

noncomputable section

namespace CubeSections.Tangent

open Matrix

/-! Pointwise algebra for §3. The weight vector is independent of the point until
the divergence estimates. The inverse identities only require nonsingularity of U. -/

variable {k N : ℕ}

def W (w : Fin N → ℝ) := diagonal w
def U (A : Matrix (Fin k) (Fin N) ℝ) (w : Fin N → ℝ) := A * W w * Aᵀ
def T (A : Matrix (Fin k) (Fin N) ℝ) (w : Fin N → ℝ) := (U A w)⁻¹
def P (A : Matrix (Fin k) (Fin N) ℝ) (w : Fin N → ℝ) := Aᵀ * T A w * A
def l (A : Matrix (Fin k) (Fin N) ℝ) (w : Fin N → ℝ) := (P A w).diag
def L (A : Matrix (Fin k) (Fin N) ℝ) (w : Fin N → ℝ) := diagonal (l A w)
def B (A : Matrix (Fin k) (Fin N) ℝ) (w : Fin N → ℝ) :=
  W w - W w * P A w * W w
def J (A : Matrix (Fin k) (Fin N) ℝ) (w : Fin N → ℝ) :=
  B A w ⊙ P A w ⊙ P A w
def Mstar (A : Matrix (Fin k) (Fin N) ℝ) (w : Fin N → ℝ) :=
  ∑ i, w i * l A w i ^ 2

variable {A : Matrix (Fin k) (Fin N) ℝ} {w x : Fin N → ℝ}

theorem U_posDef (hA : A * Aᵀ = 1) (hw : ∀ i, 0 < w i) : (U A w).PosDef := by
  have hinj : Function.Injective A.vecMul := by
    intro u v huv
    simpa only [vecMul_vecMul, hA, vecMul_one] using congrArg (fun z => z ᵥ* Aᵀ) huv
  simpa only [U, W, conjTranspose_eq_transpose_of_trivial] using
    (PosDef.diagonal hw).mul_mul_conjTranspose_same (B := A) hinj

theorem UT (h : IsUnit (U A w)) : U A w * T A w = 1 :=
  mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp h)

theorem TU (h : IsUnit (U A w)) : T A w * U A w = 1 :=
  nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp h)

theorem T_psd (A : Matrix (Fin k) (Fin N) ℝ) (hw : ∀ i, 0 ≤ w i) :
    (T A w).PosSemidef := by
  apply PosSemidef.inv
  simpa only [U, W, conjTranspose_eq_transpose_of_trivial] using
    (posSemidef_diagonal_iff.mpr hw).mul_mul_conjTranspose_same A

theorem P_psd (A : Matrix (Fin k) (Fin N) ℝ) (hw : ∀ i, 0 ≤ w i) :
    (P A w).PosSemidef := by
  simpa only [P, conjTranspose_eq_transpose_of_trivial] using
    (T_psd A hw).conjTranspose_mul_mul_same A

theorem T_symm (A : Matrix (Fin k) (Fin N) ℝ) (w : Fin N → ℝ) :
    (T A w)ᵀ = T A w := by
  rw [T, transpose_nonsing_inv]
  simp [U, W, Matrix.mul_assoc]

theorem P_symm (A : Matrix (Fin k) (Fin N) ℝ) (w : Fin N → ℝ) :
    (P A w)ᵀ = P A w := by
  simp [P, T_symm, Matrix.mul_assoc]

theorem AWP (h : IsUnit (U A w)) : A * W w * P A w = A := by
  unfold P
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← U, UT h, Matrix.one_mul]

theorem PWP (h : IsUnit (U A w)) : P A w * W w * P A w = P A w := by
  nth_rw 1 [P]
  rw [Matrix.mul_assoc (Aᵀ * T A w) A (W w), Matrix.mul_assoc (Aᵀ * T A w), AWP h]
  rfl

theorem AB (h : IsUnit (U A w)) : A * B A w = 0 := by
  rw [B, Matrix.mul_sub, ← Matrix.mul_assoc, ← Matrix.mul_assoc, AWP h, sub_self]

theorem B_face (A : Matrix (Fin k) (Fin N) ℝ) {i : Fin N} (hi : w i = 0) (j : Fin N) :
    B A w i j = 0 := by
  simp [B, W, mul_diagonal, diagonal_mul, diagonal_apply, hi]

theorem B_diag (A : Matrix (Fin k) (Fin N) ℝ) (w : Fin N → ℝ) (i : Fin N) :
    B A w i i = w i * (1 - w i * l A w i) := by
  simp [B, W, l, mul_diagonal, diagonal_mul]
  ring

theorem B_psd (h : IsUnit (U A w)) (hw : ∀ i, 0 ≤ w i) : (B A w).PosSemidef := by
  have he : (1 - W w * P A w) * W w * (1 - W w * P A w)ᴴ = B A w := by
    have hW : (W w)ᵀ = W w := diagonal_transpose _
    rw [conjTranspose_eq_transpose_of_trivial, transpose_sub, transpose_one,
      transpose_mul, P_symm, hW, Matrix.mul_sub, Matrix.mul_one,
      Matrix.sub_mul, Matrix.one_mul, Matrix.sub_mul,
      ← Matrix.mul_assoc (W w * P A w * W w), Matrix.mul_assoc (W w) (P A w) (W w),
      Matrix.mul_assoc (W w) (P A w * W w), PWP h, Matrix.mul_assoc, sub_self, sub_zero]
    simp only [B, Matrix.mul_assoc]
  rw [← he]
  exact (posSemidef_diagonal_iff.mpr hw).mul_mul_conjTranspose_same _

theorem W_sub_B_psd (A : Matrix (Fin k) (Fin N) ℝ) (hw : ∀ i, 0 ≤ w i) :
    (W w - B A w).PosSemidef := by
  rw [B, sub_sub_cancel]
  simpa only [W, conjTranspose_eq_transpose_of_trivial, diagonal_transpose] using
    (P_psd A hw).mul_mul_conjTranspose_same (W w)

theorem J_psd (h : IsUnit (U A w)) (hw : ∀ i, 0 ≤ w i) : (J A w).PosSemidef :=
  ((B_psd h hw).hadamard (P_psd A hw)).hadamard (P_psd A hw)

theorem WL_sq_sub_J_psd (A : Matrix (Fin k) (Fin N) ℝ) (hw : ∀ i, 0 ≤ w i) :
    (W w * L A w ^ 2 - J A w).PosSemidef := by
  have he : W w * L A w ^ 2 - J A w = (W w - B A w) ⊙ P A w ⊙ P A w := by
    ext i j
    by_cases hij : i = j
    · subst j
      simp [W, L, l, J, sq]
      ring
    · simp [W, L, J, sq, hij]
  rw [he]
  exact ((W_sub_B_psd A hw).hadamard (P_psd A hw)).hadamard (P_psd A hw)


theorem sum_l (hA : A * Aᵀ = 1) (w : Fin N → ℝ) :
    ∑ i, l A w i = (T A w).trace := by
  change (Aᵀ * T A w * A).trace = _
  rw [trace_mul_cycle, hA, Matrix.one_mul]

theorem sum_wl (h : IsUnit (U A w)) : ∑ i, w i * l A w i = (k : ℝ) := by
  calc
    _ = (W w * P A w).trace := by simp [trace, W, l]
    _ = (U A w * T A w).trace := by
      rw [P, ← Matrix.mul_assoc, trace_mul_comm, U]
      simp only [Matrix.mul_assoc]
    _ = _ := by rw [UT h, trace_one, Fintype.card_fin]

theorem sum_w_col_sq_general (A : Matrix (Fin k) (Fin N) ℝ) (w : Fin N → ℝ)
    (H : Matrix (Fin k) (Fin k) ℝ) :
    ∑ i, w i * (∑ a, (H * A) a i ^ 2) = (H * U A w * Hᵀ).trace := by
  calc
    _ = (W w * ((H * A)ᵀ * (H * A))).trace := by
      simp only [trace, diag_apply, W, diagonal_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      conv_rhs => rw [Matrix.mul_apply]
      simp only [transpose_apply, sq]
    _ = _ := by
      rw [← Matrix.mul_assoc, trace_mul_comm, transpose_mul, U]
      simp only [Matrix.mul_assoc]

theorem sum_w_col_sq (h : IsUnit (U A w)) :
    ∑ i, w i * (∑ a, (T A w * A) a i ^ 2) = (T A w).trace := by
  rw [sum_w_col_sq_general, TU h, Matrix.one_mul, T_symm]

theorem column_cauchy (A : Matrix (Fin k) (Fin N) ℝ) (H : Matrix (Fin k) (Fin k) ℝ)
    (i : Fin N) : (Aᵀ * H * A) i i ^ 2 ≤ (∑ a, A a i ^ 2) * ∑ a, (H * A) a i ^ 2 := by
  rw [Matrix.mul_assoc, Matrix.mul_apply]
  exact Finset.sum_mul_sq_le_sq_mul_sq _ (fun a => A a i) (fun a => (H * A) a i)

theorem l_sq_le (A : Matrix (Fin k) (Fin N) ℝ) (w : Fin N → ℝ) (i : Fin N) :
    l A w i ^ 2 ≤ (∑ a, A a i ^ 2) * ∑ a, (T A w * A) a i ^ 2 :=
  column_cauchy A (T A w) i

theorem weighted_column_cauchy (H : Matrix (Fin k) (Fin k) ℝ) (hw : ∀ i, 0 ≤ w i)
    {m : ℝ} (hm : ∀ i, ∑ a, A a i ^ 2 ≤ m) :
    ∑ i, w i * (Aᵀ * H * A) i i ^ 2 ≤ m * (H * U A w * Hᵀ).trace := by
  rw [← sum_w_col_sq_general, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [mul_left_comm m]
  exact mul_le_mul_of_nonneg_left ((column_cauchy A H i).trans
    (mul_le_mul_of_nonneg_right (hm i) (Finset.sum_nonneg fun _ _ => sq_nonneg _))) (hw i)

/-- The columnwise Cauchy bound of (l-square), for any upper bound on column norms squared. -/
theorem Mstar_le (h : IsUnit (U A w)) (hw : ∀ i, 0 ≤ w i) {m : ℝ}
    (hm : ∀ i, ∑ a, A a i ^ 2 ≤ m) : Mstar A w ≤ m * (T A w).trace := by
  have he := weighted_column_cauchy (T A w) hw hm
  rw [TU h, Matrix.one_mul, T_symm] at he
  exact he

def weight (x : Fin N → ℝ) := fun i => 1 - x i ^ 2

theorem xLx (hA : A * Aᵀ = 1) (h : IsUnit (U A (weight x))) :
    x ⬝ᵥ (L A (weight x) *ᵥ x) = (T A (weight x)).trace - (k : ℝ) := by
  rw [← sum_l hA, ← sum_wl h, ← Finset.sum_sub_distrib]
  unfold dotProduct
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [L, mulVec_diagonal]
  simp only [weight]
  ring


/-! The weighted orthogonal projection and square root factorization. -/

def rootW (w : Fin N → ℝ) := diagonal (fun i => Real.sqrt (w i))
def R (A : Matrix (Fin k) (Fin N) ℝ) (w : Fin N → ℝ) :=
  rootW w * P A w * rootW w

theorem rootW_sq (hw : ∀ i, 0 ≤ w i) : rootW w * rootW w = W w := by
  rw [rootW, diagonal_mul_diagonal, W]
  congr 1
  funext i
  exact Real.mul_self_sqrt (hw i)

theorem R_symm (A : Matrix (Fin k) (Fin N) ℝ) (w : Fin N → ℝ) :
    (R A w)ᵀ = R A w := by
  simp [R, rootW, P_symm, Matrix.mul_assoc]

theorem R_factor (A : Matrix (Fin k) (Fin N) ℝ) (w : Fin N → ℝ) :
    R A w = (rootW w * Aᵀ * T A w) * (A * rootW w) := by
  simp only [R, P, Matrix.mul_assoc]

theorem R_factor_reverse (h : IsUnit (U A w)) (hw : ∀ i, 0 ≤ w i) :
    (A * rootW w) * (rootW w * Aᵀ * T A w) = 1 := by
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc A (rootW w),
    rootW_sq hw, ← U, UT h]

theorem R_idem (h : IsUnit (U A w)) (hw : ∀ i, 0 ≤ w i) :
    R A w * R A w = R A w := by
  rw [R_factor, Matrix.mul_assoc, ← Matrix.mul_assoc (A * rootW w),
    R_factor_reverse h hw, Matrix.one_mul]

theorem R_rank (h : IsUnit (U A w)) (hw : ∀ i, 0 ≤ w i) : (R A w).rank = k := by
  let F := A * rootW w
  let G := rootW w * Aᵀ * T A w
  have he : F * G = 1 := R_factor_reverse h hw
  rw [R_factor]
  change (G * F).rank = k
  apply le_antisymm ((rank_mul_le_left G F).trans G.rank_le_width)
  have hs : F * (G * F) * G = 1 := by
    rw [← Matrix.mul_assoc F G F, he, Matrix.one_mul, he]
  have hr := (rank_mul_le_left (F * (G * F)) G).trans (rank_mul_le_right F (G * F))
  simpa only [hs, rank_one, Fintype.card_fin] using hr

theorem B_factor (A : Matrix (Fin k) (Fin N) ℝ) (hw : ∀ i, 0 ≤ w i) :
    B A w = rootW w * (1 - R A w) * rootW w := by
  rw [R, Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, rootW_sq hw,
    ← Matrix.mul_assoc, ← Matrix.mul_assoc, rootW_sq hw, Matrix.mul_assoc, rootW_sq hw]
  rfl

open scoped MatrixOrder

def S (A : Matrix (Fin k) (Fin N) ℝ) (w : Fin N → ℝ) :=
  CFC.sqrt (T A w) * A * W w

theorem S_gram (A : Matrix (Fin k) (Fin N) ℝ) (hw : ∀ i, 0 ≤ w i) :
    (S A w)ᵀ * S A w = W w * P A w * W w := by
  have hs : (CFC.sqrt (T A w))ᵀ = CFC.sqrt (T A w) := by
    rw [← conjTranspose_eq_transpose_of_trivial]
    exact (CFC.sqrt_nonneg (T A w)).posSemidef.isHermitian
  have hW : (W w)ᵀ = W w := diagonal_transpose _
  rw [S, transpose_mul, transpose_mul, hW, hs, P]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (CFC.sqrt (T A w)) (CFC.sqrt (T A w)),
    CFC.sqrt_mul_sqrt_self _ (T_psd A hw).nonneg]

theorem S_dot (A : Matrix (Fin k) (Fin N) ℝ) (hw : ∀ i, 0 ≤ w i) (u v : Fin N → ℝ) :
    (S A w *ᵥ u) ⬝ᵥ (S A w *ᵥ v) = u ⬝ᵥ ((W w * P A w * W w) *ᵥ v) := by
  rw [← S_gram A hw, ← mulVec_mulVec, dotProduct_mulVec u, vecMul_transpose]


/-! Bounds on the quadratic forms, including the singular semidefinite case. -/

variable {C D : Matrix (Fin N) (Fin N) ℝ}

theorem quad_nonneg (hc : C.PosSemidef) (u : Fin N → ℝ) :
    0 ≤ u ⬝ᵥ (C *ᵥ u) := by
  simpa using hc.dotProduct_mulVec_nonneg u

theorem quad_le (h : (D - C).PosSemidef) (u : Fin N → ℝ) :
    u ⬝ᵥ (C *ᵥ u) ≤ u ⬝ᵥ (D *ᵥ u) := by
  simpa only [sub_mulVec, dotProduct_sub, sub_nonneg] using quad_nonneg h u

theorem mixed_sq_le (hc : C.PosSemidef) (u v : Fin N → ℝ) :
    (u ⬝ᵥ (C *ᵥ v)) ^ 2 ≤ (u ⬝ᵥ (C *ᵥ u)) * (v ⬝ᵥ (C *ᵥ v)) := by
  let Q := CFC.sqrt C
  have hs : Qᵀ = Q := by
    rw [← conjTranspose_eq_transpose_of_trivial]
    exact (CFC.sqrt_nonneg C).posSemidef.isHermitian
  have hq : Qᵀ * Q = C := by rw [hs]; exact CFC.sqrt_mul_sqrt_self C hc.nonneg
  have hf (a b : Fin N → ℝ) : a ⬝ᵥ (C *ᵥ b) = (Q *ᵥ a) ⬝ᵥ (Q *ᵥ b) := by
    rw [← hq, ← mulVec_mulVec, dotProduct_mulVec a, vecMul_transpose]
  rw [hf, hf, hf]
  simpa only [dotProduct, sq] using
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (Q *ᵥ u) (Q *ᵥ v)

theorem mixed_abs_le (hc : C.PosSemidef) {u v : Fin N → ℝ} {a b : ℝ}
    (hu : u ⬝ᵥ (C *ᵥ u) ≤ a) (hv : v ⬝ᵥ (C *ᵥ v) ≤ b) :
    |u ⬝ᵥ (C *ᵥ v)| ≤ Real.sqrt a * Real.sqrt b := by
  have ha := (quad_nonneg hc u).trans hu
  rw [← Real.sqrt_mul ha, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt ((mixed_sq_le hc u v).trans
    (mul_le_mul hu hv (quad_nonneg hc v) ha))

def zSq (A : Matrix (Fin k) (Fin N) ℝ) (w v : Fin N → ℝ) :=
  ∑ i, w i * l A w i ^ 2 * v i ^ 2

theorem L_W_form (A : Matrix (Fin k) (Fin N) ℝ) (w v : Fin N → ℝ) :
    (L A w *ᵥ v) ⬝ᵥ (W w *ᵥ (L A w *ᵥ v)) = zSq A w v := by
  unfold dotProduct zSq
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [W, L, mulVec_diagonal]
  ring

theorem B_form_le (A : Matrix (Fin k) (Fin N) ℝ) (hw : ∀ i, 0 ≤ w i) (v : Fin N → ℝ) :
    (L A w *ᵥ v) ⬝ᵥ (B A w *ᵥ (L A w *ᵥ v)) ≤ zSq A w v :=
  (quad_le (W_sub_B_psd A hw) _).trans_eq (L_W_form A w v)

theorem J_form_le (A : Matrix (Fin k) (Fin N) ℝ) (hw : ∀ i, 0 ≤ w i) (v : Fin N → ℝ) :
    v ⬝ᵥ (J A w *ᵥ v) ≤ zSq A w v := by
  apply (quad_le (WL_sq_sub_J_psd A hw) v).trans_eq
  rw [sq, ← mulVec_mulVec, ← mulVec_mulVec]
  unfold dotProduct zSq
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [W, L, mulVec_diagonal]
  ring

theorem zSq_le (A : Matrix (Fin k) (Fin N) ℝ) (hw : ∀ i, 0 ≤ w i)
    {v : Fin N → ℝ} (hv : ∀ i, v i ^ 2 ≤ 1) : zSq A w v ≤ Mstar A w :=
  Finset.sum_le_sum fun i _ =>
    mul_le_of_le_one_right (mul_nonneg (hw i) (sq_nonneg _)) (hv i)

theorem Mstar_nonneg (A : Matrix (Fin k) (Fin N) ℝ) (hw : ∀ i, 0 ≤ w i) :
    0 ≤ Mstar A w := Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (sq_nonneg _)

theorem weight_nonneg (hx : ∀ i, x i ^ 2 ≤ 1) : ∀ i, 0 ≤ weight x i :=
  fun i => sub_nonneg.mpr (hx i)

theorem weight_le_one (x : Fin N → ℝ) (i : Fin N) : weight x i ≤ 1 :=
  sub_le_self _ (sq_nonneg _)

theorem L_W_comm (A : Matrix (Fin k) (Fin N) ℝ) (w v : Fin N → ℝ) :
    L A w *ᵥ (W w *ᵥ v) = W w *ᵥ (L A w *ᵥ v) := by
  funext i
  simp only [W, L, mulVec_diagonal]
  ring


/-! Formal first derivatives in coordinates. These definitions are algebraic.
The row index of dv is the differentiation index, so dv i j represents ∂ᵢ vⱼ. -/

def dB (A : Matrix (Fin k) (Fin N) ℝ) (w x : Fin N → ℝ) (i a b : Fin N) :=
  -2 * x i * (1 - W w * P A w) a i * (1 - P A w * W w) i b

def dP (A : Matrix (Fin k) (Fin N) ℝ) (w x : Fin N → ℝ) (i a b : Fin N) :=
  2 * x i * P A w a i * P A w i b

def dLg (A : Matrix (Fin k) (Fin N) ℝ) (w x g dg : Fin N → ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j => dP A w x i j j * g j + (diagonal (fun a => l A w a * dg a)) i j

def fieldDiv (A : Matrix (Fin k) (Fin N) ℝ) (w x v : Fin N → ℝ)
    (dv : Matrix (Fin N) (Fin N) ℝ) :=
  ∑ i, ∑ j, (dB A w x i i j * v j + B A w i j * dv i j)

theorem Px_zero (hker : A *ᵥ x = 0) (w : Fin N → ℝ) : P A w *ᵥ x = 0 := by
  rw [P, ← mulVec_mulVec, hker, mulVec_zero]

theorem xP_zero (hker : A *ᵥ x = 0) (w : Fin N → ℝ) : x ᵥ* P A w = 0 := by
  rw [← mulVec_transpose, P_symm, Px_zero hker]

theorem B_mulVec (A : Matrix (Fin k) (Fin N) ℝ) (w v : Fin N → ℝ) :
    B A w *ᵥ v = W w *ᵥ ((1 - P A w * W w) *ᵥ v) := by
  rw [mulVec_mulVec, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, B]

theorem contract_dB (hker : A *ᵥ x = 0) (w v : Fin N → ℝ) :
    ∑ i, ∑ j, dB A w x i i j * v j =
      -2 * (x ⬝ᵥ v) + 2 * ((L A w *ᵥ x) ⬝ᵥ (B A w *ᵥ v)) := by
  let q := (1 - P A w * W w) *ᵥ v
  have hq : x ⬝ᵥ q = x ⬝ᵥ v := by
    dsimp only [q]
    rw [sub_mulVec, one_mulVec, ← mulVec_mulVec, dotProduct_sub,
      dotProduct_mulVec x (P A w), xP_zero hker, zero_dotProduct, sub_zero]
  rw [← hq, B_mulVec]
  change _ = -2 * (x ⬝ᵥ q) + 2 * ((L A w *ᵥ x) ⬝ᵥ (W w *ᵥ q))
  simp only [dotProduct, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have he : (1 - W w * P A w) i i = 1 - w i * l A w i := by
    simp [W, l]
  simp only [dB, he, mul_assoc, ← Finset.mul_sum]
  change -2 * (x i * ((1 - w i * l A w i) * q i)) = _
  simp only [L, W, mulVec_diagonal]
  ring

theorem fieldDiv_eq (hker : A *ᵥ x = 0) (w v : Fin N → ℝ)
    (dv : Matrix (Fin N) (Fin N) ℝ) :
    fieldDiv A w x v dv =
      -2 * (x ⬝ᵥ v) + 2 * ((L A w *ᵥ x) ⬝ᵥ (B A w *ᵥ v)) +
        ∑ i, ∑ j, B A w i j * dv i j := by
  simp only [fieldDiv, Finset.sum_add_distrib, contract_dB hker]

theorem contract_dLg (A : Matrix (Fin k) (Fin N) ℝ) (w x g dg : Fin N → ℝ) :
    ∑ i, ∑ j, B A w i j * dLg A w x g dg i j =
      (∑ i, w i * (1 - w i * l A w i) * l A w i * dg i) +
      2 * (x ⬝ᵥ (J A w *ᵥ g)) := by
  simp only [dotProduct, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [dLg, of_apply, mul_add, Finset.sum_add_distrib]
  rw [add_comm]
  congr 1
  · simp [diagonal_apply, B_diag, mul_assoc]
  · simp only [mulVec, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have he : P A w j i = P A w i j := congrArg (fun M => M i j) (P_symm A w)
    simp only [dP, he, J, hadamard_apply]
    ring

theorem fieldDiv_Lg (hker : A *ᵥ x = 0) (w g dg : Fin N → ℝ) :
    fieldDiv A w x (L A w *ᵥ g) (dLg A w x g dg) =
      -2 * (x ⬝ᵥ (L A w *ᵥ g)) + 2 * ((L A w *ᵥ x) ⬝ᵥ (B A w *ᵥ (L A w *ᵥ g))) +
      ((∑ i, w i * (1 - w i * l A w i) * l A w i * dg i) +
      2 * (x ⬝ᵥ (J A w *ᵥ g))) := by
  rw [fieldDiv_eq hker, contract_dLg]


/-! The three fields. The parameter w is retained to keep all contractions short. -/

def firstDiv (A : Matrix (Fin k) (Fin N) ℝ) (w x : Fin N → ℝ) :=
  fieldDiv A w x (L A w *ᵥ x) (dLg A w x x (fun _ => 1))

theorem firstDiv_eq (hA : A * Aᵀ = 1) (hker : A *ᵥ x = 0)
    (h : IsUnit (U A w)) (hwx : w = weight x) :
    firstDiv A w x =
      3 * (k : ℝ) - 2 * (T A w).trace - (∑ i, w i ^ 2 * l A w i ^ 2) +
      2 * ((L A w *ᵥ x) ⬝ᵥ (B A w *ᵥ (L A w *ᵥ x))) + 2 * (x ⬝ᵥ (J A w *ᵥ x)) := by
  have hxL : x ⬝ᵥ (L A w *ᵥ x) = (T A w).trace - (k : ℝ) := by
    subst w
    exact xLx hA h
  have he : (∑ i, w i * (1 - w i * l A w i) * l A w i * 1) =
      (k : ℝ) - ∑ i, w i ^ 2 * l A w i ^ 2 := by
    rw [← sum_wl h, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [firstDiv, fieldDiv_Lg hker, hxL, he]
  ring

theorem firstDiv_le (hA : A * Aᵀ = 1) (hker : A *ᵥ x = 0)
    (h : IsUnit (U A w)) (hwx : w = weight x) (hx : ∀ i, x i ^ 2 ≤ 1) :
    firstDiv A w x ≤ 3 * (k : ℝ) - 2 * (T A w).trace + 4 * Mstar A w := by
  have hw : ∀ i, 0 ≤ w i := hwx.symm ▸ weight_nonneg hx
  have hz := zSq_le A hw hx
  have hsum : 0 ≤ ∑ i, w i ^ 2 * l A w i ^ 2 :=
    Finset.sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)
  rw [firstDiv_eq hA hker h hwx]
  linarith only [hsum, (B_form_le A hw x).trans hz, (J_form_le A hw x).trans hz]

theorem firstDiv_coercive (hA : A * Aᵀ = 1) (hker : A *ᵥ x = 0)
    (h : IsUnit (U A w)) (hwx : w = weight x) (hx : ∀ i, x i ^ 2 ≤ 1)
    {m : ℝ} (hm : ∀ i, ∑ a, A a i ^ 2 ≤ m) :
    firstDiv A w x + (2 - 4 * m) * (T A w).trace ≤ 3 * (k : ℝ) := by
  have hw : ∀ i, 0 ≤ w i := hwx.symm ▸ weight_nonneg hx
  linarith only [firstDiv_le hA hker h hwx hx, Mstar_le h hw hm]

theorem trace_B (A : Matrix (Fin k) (Fin N) ℝ) (w : Fin N → ℝ) :
    (B A w).trace = ∑ i, w i * (1 - w i * l A w i) := by
  simp only [trace, diag_apply, B_diag]

theorem mixed_B_eq (A : Matrix (Fin k) (Fin N) ℝ) (hw : ∀ i, 0 ≤ w i) (u v : Fin N → ℝ) :
    u ⬝ᵥ (B A w *ᵥ v) = (∑ i, w i * u i * v i) - (S A w *ᵥ v) ⬝ᵥ (S A w *ᵥ u) := by
  rw [dotProduct_comm (S A w *ᵥ v), S_dot A hw, B, sub_mulVec, dotProduct_sub]
  congr 1
  unfold dotProduct
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [W, mulVec_diagonal]
  ring

/-- The pointwise identity whose zero mean yields (inertia-main). -/
theorem fieldDiv_x (hker : A *ᵥ x = 0) (hwx : w = weight x) (hx : ∀ i, x i ^ 2 ≤ 1) :
    fieldDiv A w x x 1 =
      (N : ℝ) - 3 * (x ⬝ᵥ x) - (∑ i, w i * l A w i * (1 - 3 * x i ^ 2)) -
        2 * ((S A w *ᵥ x) ⬝ᵥ (S A w *ᵥ (L A w *ᵥ x))) := by
  have hw : ∀ i, 0 ≤ w i := hwx.symm ▸ weight_nonneg hx
  have ht : (∑ i, ∑ j, B A w i j * (1 : Matrix (Fin N) (Fin N) ℝ) i j) = (B A w).trace := by
    simp [Matrix.one_apply, trace]
  rw [fieldDiv_eq hker, mixed_B_eq A hw, ht, trace_B]
  have he : 2 * (∑ i, w i * (L A w *ᵥ x) i * x i) +
      (∑ i, w i * (1 - w i * l A w i)) =
      (N : ℝ) - (x ⬝ᵥ x) - (∑ i, w i * l A w i * (1 - 3 * x i ^ 2)) := by
    have hn : (N : ℝ) = ∑ _i : Fin N, (1 : ℝ) := by simp
    rw [hn, dotProduct, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [L, mulVec_diagonal, hwx]
    simp only [weight]
    ring
  linarith only [he]


def thirdDiv (A : Matrix (Fin k) (Fin N) ℝ) (w x : Fin N → ℝ) :=
  fieldDiv A w x (W w *ᵥ (L A w *ᵥ x))
    (dLg A w x (W w *ᵥ x) (fun i => 1 - 3 * x i ^ 2))

def thirdError (A : Matrix (Fin k) (Fin N) ℝ) (w x : Fin N → ℝ) :=
  (∑ i, w i ^ 2 * l A w i ^ 2 * (2 - 3 * w i)) +
  2 * ((L A w *ᵥ x) ⬝ᵥ (B A w *ᵥ (W w *ᵥ (L A w *ᵥ x)))) +
  2 * (x ⬝ᵥ (J A w *ᵥ (W w *ᵥ x)))

theorem thirdDiv_eq (hker : A *ᵥ x = 0) (hwx : w = weight x) :
    thirdDiv A w x = (∑ i, w i * l A w i * (1 - 5 * x i ^ 2)) + thirdError A w x := by
  rw [thirdDiv, ← L_W_comm, fieldDiv_Lg hker, L_W_comm, thirdError]
  have he : -2 * (x ⬝ᵥ (W w *ᵥ (L A w *ᵥ x))) +
      (∑ i, w i * (1 - w i * l A w i) * l A w i * (1 - 3 * x i ^ 2)) =
      (∑ i, w i * l A w i * (1 - 5 * x i ^ 2)) +
      (∑ i, w i ^ 2 * l A w i ^ 2 * (2 - 3 * w i)) := by
    rw [dotProduct, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [W, mulVec_diagonal, L, mulVec_diagonal, hwx]
    simp only [weight]
    ring
  linarith only [he]

/-- Pointwise form of the 3/5 rescaling, before taking the mean. -/
theorem rescale_third (hker : A *ᵥ x = 0) (h : IsUnit (U A w)) (hwx : w = weight x) :
    (∑ i, w i * l A w i * (1 - 3 * x i ^ 2)) - (2 / 5 : ℝ) * k =
      (3 / 5 : ℝ) * (thirdDiv A w x - thirdError A w x) := by
  rw [thirdDiv_eq hker hwx, add_sub_cancel_right, ← sum_wl h, Finset.mul_sum,
    ← Finset.sum_sub_distrib, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring


theorem mixed_young (hc : C.PosSemidef) {u v : Fin N → ℝ} {a b : ℝ}
    (hu : u ⬝ᵥ (C *ᵥ u) ≤ a) (hv : v ⬝ᵥ (C *ᵥ v) ≤ b) :
    2 * |2 * (u ⬝ᵥ (C *ᵥ v))| ≤ a + 4 * b := by
  have ha := (quad_nonneg hc u).trans hu
  have hb := (quad_nonneg hc v).trans hv
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  nlinarith only [mixed_abs_le hc hu hv, Real.sq_sqrt ha, Real.sq_sqrt hb,
    sq_nonneg (Real.sqrt a - 2 * Real.sqrt b)]

theorem third_cross_le (h : IsUnit (U A w)) (hw : ∀ i, 0 ≤ w i) (x : Fin N → ℝ) :
    |2 * ((L A w *ᵥ x) ⬝ᵥ (B A w *ᵥ (W w *ᵥ (L A w *ᵥ x)))) +
      2 * (x ⬝ᵥ (J A w *ᵥ (W w *ᵥ x)))| ≤ zSq A w x + 4 * zSq A w (W w *ᵥ x) := by
  have hb := mixed_young (B_psd h hw) (B_form_le A hw x) (B_form_le A hw (W w *ᵥ x))
  rw [L_W_comm] at hb
  have hj := mixed_young (J_psd h hw) (J_form_le A hw x) (J_form_le A hw (W w *ᵥ x))
  apply (abs_add_le _ _).trans
  linarith only [hb, hj]

theorem third_scalar {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    t * |2 - 3 * t| + (1 + 4 * t ^ 2) * (1 - t) ≤ 3 / 2 := by
  by_cases h : t ≤ 2 / 3
  · rw [abs_of_nonneg (by linarith : 0 ≤ 2 - 3 * t)]
    by_cases h₁ : t ≤ 1 / 4
    · nlinarith [mul_nonneg ht (sq_nonneg t)]
    by_cases h₂ : t ≤ 1 / 2
    · nlinarith [mul_nonneg (sq_nonneg t) (show 0 ≤ 4 * t - 1 by linarith)]
    · nlinarith [mul_nonneg (sq_nonneg t) (show 0 ≤ 4 * t - 2 by linarith),
        sq_nonneg (t - 1 / 2)]
  · rw [abs_of_nonpos (by linarith : 2 - 3 * t ≤ 0)]
    nlinarith [mul_nonneg ht (sq_nonneg (1 - t)), sq_nonneg (t - 1 / 2)]

theorem thirdError_le (h : IsUnit (U A w)) (hwx : w = weight x)
    (hx : ∀ i, x i ^ 2 ≤ 1) : |thirdError A w x| ≤ (3 / 2 : ℝ) * Mstar A w := by
  have hw : ∀ i, 0 ≤ w i := hwx.symm ▸ weight_nonneg hx
  rw [thirdError, add_assoc]
  apply (abs_add_le _ _).trans
  apply (add_le_add (Finset.abs_sum_le_sum_abs _ _) (third_cross_le h hw x)).trans
  unfold zSq Mstar
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have hw1 : w i ≤ 1 := hwx.symm ▸ weight_le_one x i
  have hxi : x i ^ 2 = 1 - w i := by rw [hwx]; simp [weight]
  rw [W, mulVec_diagonal, mul_pow, hxi, abs_mul,
    abs_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
  apply le_trans _ (mul_le_mul_of_nonneg_right (third_scalar (hw i) hw1)
    (mul_nonneg (hw i) (sq_nonneg (l A w i))))
  exact le_of_eq (by ring)


/-! Cutoff terms in (cut) and domination. -/

theorem first_cut_nonneg (h : IsUnit (U A w)) (hw : ∀ i, 0 ≤ w i) (x : Fin N → ℝ) :
    0 ≤ (L A w *ᵥ x) ⬝ᵥ (B A w *ᵥ (L A w *ᵥ x)) :=
  quad_nonneg (B_psd h hw) _

theorem W_form_le_N (hw : ∀ i, 0 ≤ w i) (hw1 : ∀ i, w i ≤ 1) (hx : ∀ i, x i ^ 2 ≤ 1) :
    x ⬝ᵥ (W w *ᵥ x) ≤ (N : ℝ) := by
  have hn : (N : ℝ) = ∑ _i : Fin N, (1 : ℝ) := by simp
  rw [hn, dotProduct]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [W, mulVec_diagonal, mul_left_comm, ← sq]
  exact (mul_le_of_le_one_right (hw i) (hx i)).trans (hw1 i)

theorem second_cut_abs_le (h : IsUnit (U A w)) (hwx : w = weight x) (hx : ∀ i, x i ^ 2 ≤ 1) :
    |(L A w *ᵥ x) ⬝ᵥ (B A w *ᵥ x)| ≤ Real.sqrt (Mstar A w) * Real.sqrt N := by
  have hw : ∀ i, 0 ≤ w i := hwx.symm ▸ weight_nonneg hx
  have hw1 : ∀ i, w i ≤ 1 := hwx.symm ▸ weight_le_one x
  exact mixed_abs_le (B_psd h hw) ((B_form_le A hw x).trans (zSq_le A hw hx))
    ((quad_le (W_sub_B_psd A hw) x).trans (W_form_le_N hw hw1 hx))

theorem third_cut_abs_le (h : IsUnit (U A w)) (hwx : w = weight x) (hx : ∀ i, x i ^ 2 ≤ 1) :
    |(L A w *ᵥ x) ⬝ᵥ (B A w *ᵥ (W w *ᵥ (L A w *ᵥ x)))| ≤ Mstar A w := by
  have hw : ∀ i, 0 ≤ w i := hwx.symm ▸ weight_nonneg hx
  have hw1 : ∀ i, w i ≤ 1 := hwx.symm ▸ weight_le_one x
  have hwx' : ∀ i, (W w *ᵥ x) i ^ 2 ≤ 1 := by
    intro i
    rw [W, mulVec_diagonal, mul_pow]
    have hwi : w i ^ 2 ≤ 1 := by nlinarith [hw i, hw1 i]
    exact (mul_le_of_le_one_right (sq_nonneg _) (hx i)).trans hwi
  have he := mixed_abs_le (B_psd h hw) ((B_form_le A hw x).trans (zSq_le A hw hx))
    ((B_form_le A hw (W w *ᵥ x)).trans (zSq_le A hw hwx'))
  rwa [L_W_comm, Real.mul_self_sqrt (Mstar_nonneg A hw)] at he


/-! Algebraic differentiation of U, P and B. These identities convert the
product and inverse rules into the entries used by fieldDiv. -/

def dW (x : Fin N → ℝ) (i : Fin N) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.single i i (-2 * x i)

def dU (A : Matrix (Fin k) (Fin N) ℝ) (x : Fin N → ℝ) (i : Fin N) :=
  A * dW x i * Aᵀ

def dT (A : Matrix (Fin k) (Fin N) ℝ) (w x : Fin N → ℝ) (i : Fin N) :=
  -(T A w * dU A x i * T A w)

theorem dT_of_product (h : IsUnit (U A w)) (i : Fin N)
    {V : Matrix (Fin k) (Fin k) ℝ} (hv : V * U A w + T A w * dU A x i = 0) :
    V = dT A w x i := by
  have he := congrArg (fun M => M * T A w) hv
  simp only [Matrix.add_mul, Matrix.mul_assoc V, UT h, Matrix.mul_one, Matrix.zero_mul] at he
  exact eq_neg_of_add_eq_zero_left he

theorem dlogdet_trace (A : Matrix (Fin k) (Fin N) ℝ) (w x : Fin N → ℝ) (i : Fin N) :
    (T A w * dU A x i).trace = -2 * (L A w *ᵥ x) i := by
  rw [dU, ← Matrix.mul_assoc, trace_mul_comm, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc, dW, trace_mul_comm, trace_single_mul, smul_eq_mul, L, mulVec_diagonal]
  simp only [l, diag_apply, P]
  ring

theorem dW_sandwich (C D : Matrix (Fin N) (Fin N) ℝ) (x : Fin N → ℝ) (i a b : Fin N) :
    (C * dW x i * D) a b = -2 * x i * C a i * D i b := by
  simp [Matrix.mul_apply, dW, Matrix.single, ite_and]
  left
  ring

theorem dP_matrix (A : Matrix (Fin k) (Fin N) ℝ) (w x : Fin N → ℝ) (i : Fin N) :
    Aᵀ * dT A w x i * A = -(P A w * dW x i * P A w) := by
  simp only [dT, dU, P, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]

theorem dP_entry (A : Matrix (Fin k) (Fin N) ℝ) (w x : Fin N → ℝ) (i a b : Fin N) :
    (Aᵀ * dT A w x i * A) a b = dP A w x i a b := by
  rw [dP_matrix, Matrix.neg_apply, dW_sandwich, dP]
  ring

theorem dB_matrix (A : Matrix (Fin k) (Fin N) ℝ) (w x : Fin N → ℝ) (i : Fin N) :
    dW x i - ((dW x i * P A w * W w + W w * (Aᵀ * dT A w x i * A) * W w) +
      W w * P A w * dW x i) =
      (1 - W w * P A w) * dW x i * (1 - P A w * W w) := by
  rw [dP_matrix]
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_one, Matrix.mul_neg,
    Matrix.neg_mul, Matrix.mul_assoc]
  abel

theorem dB_entry (A : Matrix (Fin k) (Fin N) ℝ) (w x : Fin N → ℝ) (i a b : Fin N) :
    (dW x i - ((dW x i * P A w * W w + W w * (Aᵀ * dT A w x i * A) * W w) +
      W w * P A w * dW x i)) a b = dB A w x i a b := by
  rw [dB_matrix, dW_sandwich, dB]


/-! Connecting the cube and the unweighted column norms to the matrix formulas. -/

def rho (A : Matrix (Fin k) (Fin N) ℝ) (i : Fin N) := (Aᵀ * A) i i

theorem rho_eq (A : Matrix (Fin k) (Fin N) ℝ) (i : Fin N) :
    rho A i = ∑ a, A a i ^ 2 := by
  simp only [rho, Matrix.mul_apply, transpose_apply, sq]

theorem sum_rho (hA : A * Aᵀ = 1) : (∑ i, rho A i) = (k : ℝ) := by
  change (Aᵀ * A).trace = _
  rw [trace_mul_comm, hA, trace_one, Fintype.card_fin]

theorem U_trace (A : Matrix (Fin k) (Fin N) ℝ) (w : Fin N → ℝ) :
    (U A w).trace = ∑ i, w i * rho A i := by
  rw [U, trace_mul_cycle, trace_mul_comm]
  simp [trace, W, rho]

theorem U_trace_cube (hA : A * Aᵀ = 1) (x : Fin N → ℝ) :
    (U A (weight x)).trace = 2 / 3 * (k : ℝ) + 1 / 3 * ∑ i, rho A i * (1 - 3 * x i ^ 2) := by
  rw [U_trace, ← sum_rho hA, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [weight]
  ring

theorem U_le_one (hA : A * Aᵀ = 1) (hw : ∀ i, w i ≤ 1) : U A w ≤ 1 := by
  have hd : (1 - W w).PosSemidef := by
    rw [W, ← diagonal_one, diagonal_sub]
    exact posSemidef_diagonal_iff.mpr fun i => sub_nonneg.mpr (hw i)
  have hm := hd.mul_mul_conjTranspose_same A
  rw [conjTranspose_eq_transpose_of_trivial, Matrix.mul_sub, Matrix.mul_one,
    Matrix.sub_mul, hA] at hm
  exact hm

theorem open_cube_posDef (hA : A * Aᵀ = 1) (hx : ∀ i, |x i| < 1) :
    (U A (weight x)).PosDef := by
  refine U_posDef hA fun i => sub_pos.mpr ?_
  nlinarith [hx i, abs_nonneg (x i), sq_abs (x i)]

theorem Mstar_le_cube (hA : A * Aᵀ = 1) (hx : ∀ i, |x i| < 1) {m : ℝ}
    (hm : ∀ i, rho A i ≤ m) : Mstar A (weight x) ≤ m * (T A (weight x)).trace := by
  refine Mstar_le (open_cube_posDef hA hx).isUnit (fun i => sub_nonneg.mpr ?_)
    (fun i => (rho_eq A i).symm.le.trans (hm i))
  nlinarith [hx i, abs_nonneg (x i), sq_abs (x i)]


/-! Coordinate differentiation at t = 0 along x + t eᵢ. The matrix-valued
statements use the operator norm. The entrywise statements and contractions
only involve real derivatives. -/

def coordLine (x : Fin N → ℝ) (i : Fin N) (t : ℝ) : Fin N → ℝ :=
  x + t • Pi.single i (1 : ℝ)

@[simp] theorem coordLine_zero (x : Fin N → ℝ) (i : Fin N) : coordLine x i 0 = x := by
  simp [coordLine]

def weightChange (x : Fin N → ℝ) (i : Fin N) (t : ℝ) := x i ^ 2 - (x i + t) ^ 2

@[simp] theorem weightChange_zero (x : Fin N → ℝ) (i : Fin N) : weightChange x i 0 = 0 := by
  simp [weightChange]

theorem hasDerivAt_weightChange (x : Fin N → ℝ) (i : Fin N) :
    HasDerivAt (weightChange x i) (-2 * x i) 0 := by
  convert (((hasDerivAt_id' (0 : ℝ)).const_add (x i)).pow 2).const_sub (x i ^ 2) using 1
  · rfl
  · ring

theorem W_coordLine (x : Fin N → ℝ) (i : Fin N) (t : ℝ) :
    W (weight (coordLine x i t)) =
      W (weight x) + weightChange x i t • Matrix.single i i 1 := by
  ext a b
  by_cases hab : a = b
  · subst b
    by_cases hai : a = i
    · subst a
      simp [W, weight, coordLine, weightChange, Matrix.single]
    · simp [W, weight, coordLine, Matrix.single, hai, Ne.symm hai]
  · simp [W, Matrix.single, hab]
    grind

theorem U_coordLine (A : Matrix (Fin k) (Fin N) ℝ) (x : Fin N → ℝ) (i : Fin N) (t : ℝ) :
    U A (weight (coordLine x i t)) =
      U A (weight x) + weightChange x i t • (A * Matrix.single i i (1 : ℝ) * Aᵀ) := by
  simp only [U, W_coordLine, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]

section MatrixDerivatives

open scoped Matrix.Norms.Operator

theorem hasDerivAt_sandwich {f : ℝ → Matrix (Fin k) (Fin k) ℝ}
    {df : Matrix (Fin k) (Fin k) ℝ} {t : ℝ} (hf : HasDerivAt f df t)
    (Y : Matrix (Fin N) (Fin k) ℝ) (Z : Matrix (Fin k) (Fin N) ℝ) :
    HasDerivAt (fun r => Y * f r * Z) (Y * df * Z) t := by
  let F := ((mulRightLinearMap (Fin N) ℝ Z).comp
    (mulLeftLinearMap (Fin k) ℝ Y)).toContinuousLinearMap
  exact F.hasFDerivAt.comp_hasDerivAt t hf

theorem hasDerivAt_entry {f : ℝ → Matrix (Fin N) (Fin N) ℝ}
    {df : Matrix (Fin N) (Fin N) ℝ} {t : ℝ} (hf : HasDerivAt f df t) (a b : Fin N) :
    HasDerivAt (fun r => f r a b) (df a b) t := by
  let F := (Matrix.entryLinearMap ℝ ℝ a b).toContinuousLinearMap
  exact F.hasFDerivAt.comp_hasDerivAt t hf

theorem hasDerivAt_matrix_inv {f : ℝ → Matrix (Fin k) (Fin k) ℝ}
    {df : Matrix (Fin k) (Fin k) ℝ} {t : ℝ} (hf : HasDerivAt f df t) (h : IsUnit (f t)) :
    HasDerivAt (fun r => (f r)⁻¹) (-((f t)⁻¹ * df * (f t)⁻¹)) t := by
  have he := (hasFDerivAt_ringInverse (𝕜 := ℝ) h.unit).comp_hasDerivAt_of_eq t hf h.unit_spec
  simpa only [Function.comp_def, neg_apply,
    ContinuousLinearMap.mulLeftRight_apply, Matrix.coe_units_inv, IsUnit.unit_spec,
    ← Matrix.nonsing_inv_eq_ringInverse] using! he

theorem hasDerivAt_W (x : Fin N → ℝ) (i : Fin N) :
    HasDerivAt (fun t => W (weight (coordLine x i t))) (dW x i) 0 := by
  simp_rw [W_coordLine]
  simpa only [dW, Matrix.smul_single, smul_eq_mul, mul_one] using!
    ((hasDerivAt_weightChange x i).smul_const (Matrix.single i i (1 : ℝ))).const_add (W (weight x))

theorem hasDerivAt_U (A : Matrix (Fin k) (Fin N) ℝ) (x : Fin N → ℝ) (i : Fin N) :
    HasDerivAt (fun t => U A (weight (coordLine x i t))) (dU A x i) 0 :=
  hasDerivAt_sandwich (hasDerivAt_W x i) A Aᵀ

theorem hasDerivAt_T (h : IsUnit (U A (weight x))) (i : Fin N) :
    HasDerivAt (fun t => T A (weight (coordLine x i t))) (dT A (weight x) x i) 0 := by
  simpa only [coordLine_zero, T, dT] using
    hasDerivAt_matrix_inv (hasDerivAt_U A x i) (by simpa only [coordLine_zero] using h)

theorem hasDerivAt_P (h : IsUnit (U A (weight x))) (i : Fin N) :
    HasDerivAt (fun t => P A (weight (coordLine x i t)))
      (Aᵀ * dT A (weight x) x i * A) 0 :=
  hasDerivAt_sandwich (hasDerivAt_T h i) Aᵀ A

theorem hasDerivAt_P_entry (h : IsUnit (U A (weight x))) (i a b : Fin N) :
    HasDerivAt (fun t => P A (weight (coordLine x i t)) a b) (dP A (weight x) x i a b) 0 := by
  rw [← dP_entry]
  exact hasDerivAt_entry (hasDerivAt_P h i) a b

theorem hasDerivAt_B (h : IsUnit (U A (weight x))) (i : Fin N) :
    HasDerivAt (fun t => B A (weight (coordLine x i t)))
      ((1 - W (weight x) * P A (weight x)) * dW x i * (1 - P A (weight x) * W (weight x))) 0 := by
  have hw := hasDerivAt_W x i
  have hd := hw.sub ((hw.mul (hasDerivAt_P h i)).mul hw)
  simpa only [Pi.sub_apply, Pi.mul_apply, coordLine_zero, B, Matrix.add_mul, dB_matrix] using! hd

theorem hasDerivAt_B_entry (h : IsUnit (U A (weight x))) (i a b : Fin N) :
    HasDerivAt (fun t => B A (weight (coordLine x i t)) a b) (dB A (weight x) x i a b) 0 := by
  simpa only [dW_sandwich, dB] using hasDerivAt_entry (hasDerivAt_B h i) a b

end MatrixDerivatives


/-- Jacobi's formula at the identity, via the linear coefficient of the determinant
polynomial. This includes empty matrices. -/
theorem hasDerivAt_det_one_add_smul (M : Matrix (Fin k) (Fin k) ℝ) :
    HasDerivAt (fun t : ℝ => (1 + t • M).det) M.trace 0 := by
  let p := (1 + (Polynomial.X : Polynomial ℝ) • M.map Polynomial.C).det
  have he : (fun t => p.eval t) = (fun t : ℝ => (1 + t • M).det) := by
    funext t
    unfold p
    rw [eval_det, matPolyEquiv_eval_eq_map]
    congr 1
    ext i j
    by_cases hij : i = j <;> simp [hij] <;> exact mul_comm _ _
  have hd := p.hasDerivAt 0
  rw [he] at hd
  exact hd.congr_deriv (Matrix.derivative_det_one_add_X_smul M)

theorem hasDerivAt_det_add_smul {Y : Matrix (Fin k) (Fin k) ℝ} (h : IsUnit Y)
    (H : Matrix (Fin k) (Fin k) ℝ) :
    HasDerivAt (fun t : ℝ => (Y + t • H).det) (Y.det * (Y⁻¹ * H).trace) 0 := by
  have he (t : ℝ) : (Y + t • H).det = Y.det * (1 + t • (Y⁻¹ * H)).det := by
    rw [← det_mul, Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul,
      ← Matrix.mul_assoc, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp h), Matrix.one_mul]
  simp_rw [he]
  exact (hasDerivAt_det_one_add_smul (Y⁻¹ * H)).const_mul Y.det

theorem hasDerivAt_logdet_add_smul {Y : Matrix (Fin k) (Fin k) ℝ} (h : IsUnit Y)
    (H : Matrix (Fin k) (Fin k) ℝ) :
    HasDerivAt (fun t : ℝ => Real.log (Y + t • H).det) (Y⁻¹ * H).trace 0 := by
  have hdet := ((isUnit_iff_isUnit_det _).mp h).ne_zero
  apply ((hasDerivAt_det_add_smul h H).log (by simpa using hdet)).congr_deriv
  simp only [zero_smul, add_zero]
  exact mul_div_cancel_left₀ _ hdet

/-- The coordinate derivative of log det U is −2(Lx)ᵢ. -/
theorem hasDerivAt_logdet_U (h : IsUnit (U A (weight x))) (i : Fin N) :
    HasDerivAt (fun t => Real.log (U A (weight (coordLine x i t))).det)
      (-2 * (L A (weight x) *ᵥ x) i) 0 := by
  simp_rw [U_coordLine]
  refine ((hasDerivAt_logdet_add_smul h (A * Matrix.single i i (1 : ℝ) * Aᵀ)).comp_of_eq 0
    (hasDerivAt_weightChange x i) (weightChange_zero x i).symm).congr_deriv ?_
  rw [← dlogdet_trace A (weight x) x i]
  have he : dW x i = (-2 * x i) • Matrix.single i i (1 : ℝ) := by
    simp only [dW, Matrix.smul_single, smul_eq_mul, mul_one]
  rw [dU, he, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
    trace_smul, smul_eq_mul, T, mul_comm]


/-! The divergence contracts actual one-variable derivatives. -/

def coordDiv (F : (Fin N → ℝ) → Fin N → ℝ) (x : Fin N → ℝ) :=
  ∑ i, deriv (fun t => F (coordLine x i t) i) 0

def field (A : Matrix (Fin k) (Fin N) ℝ) (v : (Fin N → ℝ) → Fin N → ℝ)
    (x : Fin N → ℝ) := B A (weight x) *ᵥ v x

def Lg (A : Matrix (Fin k) (Fin N) ℝ) (g : Fin N → ℝ → ℝ) (x : Fin N → ℝ) :=
  L A (weight x) *ᵥ (fun j => g j (x j))

theorem hasDerivAt_coordLine (x : Fin N → ℝ) (i j : Fin N) :
    HasDerivAt (fun t => coordLine x i t j) ((1 : Matrix (Fin N) (Fin N) ℝ) i j) 0 := by
  by_cases hij : i = j
  · subst j
    simpa [coordLine] using (hasDerivAt_id' (0 : ℝ)).const_add (x i)
  · simpa [coordLine, Matrix.one_apply, hij, Ne.symm hij] using
      hasDerivAt_const (0 : ℝ) (x j)

theorem hasDerivAt_Lg (h : IsUnit (U A (weight x))) {g : Fin N → ℝ → ℝ}
    {dg : Fin N → ℝ} (hg : ∀ j, HasDerivAt (g j) (dg j) (x j)) (i j : Fin N) :
    HasDerivAt (fun t => Lg A g (coordLine x i t) j)
      (dLg A (weight x) x (fun j => g j (x j)) dg i j) 0 := by
  have hgj := (hg j).comp_of_eq 0 (hasDerivAt_coordLine x i j) (by simp)
  simp only [Lg, L, mulVec_diagonal, l, diag_apply]
  apply ((hasDerivAt_P_entry h i j j).mul hgj).congr_deriv
  by_cases hij : i = j
  · subst j
    simp [dLg, l]
  · simp [dLg, hij]

theorem hasDerivAt_field (h : IsUnit (U A (weight x))) (i a : Fin N)
    {v : (Fin N → ℝ) → Fin N → ℝ} {dv : Fin N → ℝ}
    (hv : ∀ j, HasDerivAt (fun t => v (coordLine x i t) j) (dv j) 0) :
    HasDerivAt (fun t => field A v (coordLine x i t) a)
      (∑ j, (dB A (weight x) x i a j * v x j + B A (weight x) a j * dv j)) 0 := by
  simp only [field, mulVec, dotProduct]
  apply HasDerivAt.fun_sum
  intro j _
  simpa only [coordLine_zero] using (hasDerivAt_B_entry h i a j).fun_mul (hv j)

theorem coordDiv_field (h : IsUnit (U A (weight x))) {v : (Fin N → ℝ) → Fin N → ℝ}
    {dv : Matrix (Fin N) (Fin N) ℝ}
    (hv : ∀ i j, HasDerivAt (fun t => v (coordLine x i t) j) (dv i j) 0) :
    coordDiv (field A v) x = fieldDiv A (weight x) x (v x) dv :=
  Finset.sum_congr rfl fun i _ => (hasDerivAt_field h i i (hv i)).deriv

theorem coordDiv_Lg (h : IsUnit (U A (weight x))) {g : Fin N → ℝ → ℝ}
    {dg : Fin N → ℝ} (hg : ∀ j, HasDerivAt (g j) (dg j) (x j)) :
    coordDiv (field A (Lg A g)) x =
      fieldDiv A (weight x) x (Lg A g x) (dLg A (weight x) x (fun j => g j (x j)) dg) :=
  coordDiv_field h (hasDerivAt_Lg h hg)


theorem coordDiv_first (h : IsUnit (U A (weight x))) :
    coordDiv (field A (fun y => L A (weight y) *ᵥ y)) x = firstDiv A (weight x) x :=
  coordDiv_Lg (g := fun _ t => t) (dg := fun _ => 1) h (fun j => hasDerivAt_id' (x j))

theorem coordDiv_second (h : IsUnit (U A (weight x))) :
    coordDiv (field A id) x = fieldDiv A (weight x) x x 1 :=
  coordDiv_field (v := id) (dv := 1) h (hasDerivAt_coordLine x)

theorem hasDerivAt_weight_mul (r : ℝ) :
    HasDerivAt (fun t => (1 - t ^ 2) * t) (1 - 3 * r ^ 2) r := by
  apply ((((hasDerivAt_id' r).pow 2).const_sub 1).mul (hasDerivAt_id' r)).congr_deriv
  simp only [Pi.pow_apply]
  ring

theorem coordDiv_third (h : IsUnit (U A (weight x))) :
    coordDiv (field A (fun y => W (weight y) *ᵥ (L A (weight y) *ᵥ y))) x =
      thirdDiv A (weight x) x := by
  have he : (fun y => W (weight y) *ᵥ (L A (weight y) *ᵥ y)) =
      Lg A (fun _ t => (1 - t ^ 2) * t) := by
    funext y
    rw [← L_W_comm, Lg]
    congr 1
    funext i
    rw [W, mulVec_diagonal]
    rfl
  have hg : (fun j => (1 - x j ^ 2) * x j) = W (weight x) *ᵥ x := by
    funext j
    rw [W, mulVec_diagonal]
    rfl
  rw [he, coordDiv_Lg (dg := fun j => 1 - 3 * x j ^ 2) h
    (fun j => hasDerivAt_weight_mul (x j)), Lg, hg, L_W_comm, thirdDiv]

/-- Product rule for the logarithmic cutoff. Its second term is the flux correction
which moves to the right hand side in (cut). -/
theorem coordDiv_cut (h : IsUnit (U A (weight x)))
    {χ : ℝ → ℝ} {dχ : ℝ}
    (hχ : HasDerivAt χ dχ (Real.log (U A (weight x)).det))
    {F : (Fin N → ℝ) → Fin N → ℝ}
    (hF : ∀ i, DifferentiableAt ℝ (fun t => F (coordLine x i t) i) 0) :
    coordDiv (fun y => χ (Real.log (U A (weight y)).det) • F y) x =
      χ (Real.log (U A (weight x)).det) * coordDiv F x -
      2 * dχ * ((L A (weight x) *ᵥ x) ⬝ᵥ F x) := by
  unfold coordDiv dotProduct
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hi := hχ.comp_of_eq 0 (hasDerivAt_logdet_U h i) (by simp)
  have hp := hi.fun_mul (hF i).hasDerivAt
  simp only [Function.comp_apply, coordLine_zero] at hp
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [hp.deriv]
  ring


/-! Related contractions used when centering L in the sign argument. -/

theorem S_form_eq (A : Matrix (Fin k) (Fin N) ℝ) (hw : ∀ i, 0 ≤ w i) (v : Fin N → ℝ) :
    (S A w *ᵥ v) ⬝ᵥ (S A w *ᵥ v) =
      ((A * W w) *ᵥ v) ⬝ᵥ (T A w *ᵥ ((A * W w) *ᵥ v)) := by
  have he : W w * P A w * W w = (A * W w)ᵀ * (T A w * (A * W w)) := by
    simp only [transpose_mul, W, diagonal_transpose, P, Matrix.mul_assoc]
  rw [S_dot A hw, he, ← mulVec_mulVec, dotProduct_mulVec v, vecMul_transpose,
    ← mulVec_mulVec v (T A w) (A * W w)]

theorem S_form_le (h : IsUnit (U A w)) (hw : ∀ i, 0 ≤ w i) (v : Fin N → ℝ) :
    (S A w *ᵥ v) ⬝ᵥ (S A w *ᵥ v) ≤ v ⬝ᵥ (W w *ᵥ v) := by
  rw [S_dot A hw]
  exact quad_le (B_psd h hw) v

theorem centered_trace (h : IsUnit (U A w)) (c : ℝ) :
    ((T A w - c • (1 : Matrix (Fin k) (Fin k) ℝ)) * U A w *
      (T A w - c • (1 : Matrix (Fin k) (Fin k) ℝ))ᵀ).trace =
      (T A w).trace - 2 * c * k + c ^ 2 * (U A w).trace := by
  rw [transpose_sub, transpose_smul, transpose_one, T_symm, Matrix.sub_mul, TU h,
    Matrix.smul_mul, Matrix.one_mul, Matrix.sub_mul, Matrix.one_mul,
    Matrix.mul_sub, Matrix.smul_mul, UT h, Matrix.mul_smul, Matrix.mul_one,
    trace_sub, trace_sub, trace_sub]
  simp only [trace_smul, trace_one, Fintype.card_fin, smul_eq_mul]
  ring

theorem centered_l_sq_le (h : IsUnit (U A w)) (hw : ∀ i, 0 ≤ w i)
    {m : ℝ} (hm : ∀ i, rho A i ≤ m) (c : ℝ) :
    (∑ i, w i * (l A w i - c * rho A i) ^ 2) ≤
      m * ((T A w).trace - 2 * c * k + c ^ 2 * (U A w).trace) := by
  have he := weighted_column_cauchy (T A w - c • (1 : Matrix (Fin k) (Fin k) ℝ)) hw
    (fun i => (rho_eq A i).symm.le.trans (hm i))
  rw [centered_trace h c, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one,
    Matrix.sub_mul, Matrix.smul_mul] at he
  simpa only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, l, P, rho, diag_apply] using he

theorem centered_S_form_le (h : IsUnit (U A w)) (hw : ∀ i, 0 ≤ w i) (hx : ∀ i, x i ^ 2 ≤ 1)
    {m : ℝ} (hm : ∀ i, rho A i ≤ m) (c : ℝ) :
    let y := (L A w - c • diagonal (rho A)) *ᵥ x
    (S A w *ᵥ y) ⬝ᵥ (S A w *ᵥ y) ≤
      m * ((T A w).trace - 2 * c * k + c ^ 2 * (U A w).trace) := by
  intro y
  refine (S_form_le h hw y).trans (le_trans ?_ (centered_l_sq_le h hw hm c))
  unfold dotProduct
  refine Finset.sum_le_sum fun i _ => ?_
  have hy : y i = (l A w i - c * rho A i) * x i := by
    simp only [y, L, sub_mulVec, smul_mulVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      mulVec_diagonal]
    ring
  rw [W, mulVec_diagonal, hy, mul_left_comm, ← sq, mul_pow, ← mul_assoc]
  exact mul_le_of_le_one_right (mul_nonneg (hw i) (sq_nonneg _)) (hx i)


/-! Intrinsic versus ambient divergence. The columns of Q give coordinates on
the section. The only projection identity needed is Q Qᵀ = I - Aᵀ A. -/

open Filter Topology

theorem coordDiv_trace {F : (Fin N → ℝ) → Fin N → ℝ}
    {D : (Fin N → ℝ) →L[ℝ] (Fin N → ℝ)} (hd : HasFDerivAt F D x) :
    coordDiv F x = LinearMap.trace ℝ _ D.toLinearMap := by
  calc
    _ = (LinearMap.toMatrix' D.toLinearMap).trace := by
      refine Finset.sum_congr rfl fun i _ => ?_
      have hi : HasDerivAt (coordLine x i) (Pi.single i (1 : ℝ)) 0 := by
        simpa only [coordLine, one_smul] using!
          ((hasDerivAt_id' (0 : ℝ)).smul_const (Pi.single i (1 : ℝ))).const_add x
      have he := hd.comp_hasDerivAt_of_eq 0 hi (coordLine_zero x i).symm
      exact ((hasDerivAt_pi.mp he) i).deriv
    _ = _ := by rw [← Matrix.trace_mulVecLin_eq, LinearMap.mulVecLin_toMatrix']

theorem coordDiv_projected {n : ℕ} (Q : Matrix (Fin N) (Fin n) ℝ)
    {F : (Fin N → ℝ) → Fin N → ℝ} {z : Fin n → ℝ}
    (hd : DifferentiableAt ℝ F (Q *ᵥ z))
    (hp : ∀ᶠ y in 𝓝 (Q *ᵥ z), Q *ᵥ (Qᵀ *ᵥ F y) = F y) :
    coordDiv (fun u => Qᵀ *ᵥ F (Q *ᵥ u)) z = coordDiv F (Q *ᵥ z) := by
  let q := Q.mulVecLin.toContinuousLinearMap
  let r := Qᵀ.mulVecLin.toContinuousLinearMap
  have hg := r.hasFDerivAt.comp (Q *ᵥ z) hd.hasFDerivAt
  have h1 := hg.comp z q.hasFDerivAt
  have h2 := q.hasFDerivAt.comp (Q *ᵥ z) hg
  have he : F =ᶠ[𝓝 (Q *ᵥ z)] q ∘ (r ∘ F) := hp.mono fun y hy => hy.symm
  exact (coordDiv_trace h1).trans
    ((LinearMap.trace_comp_comm' q.toLinearMap
      (r.comp (fderiv ℝ F (Q *ᵥ z))).toLinearMap).trans
        (coordDiv_trace (h2.congr_of_eventuallyEq he)).symm)

theorem coordDiv_section {n : ℕ} {Q : Matrix (Fin N) (Fin n) ℝ}
    (hQ : Q * Qᵀ = 1 - Aᵀ * A) {F : (Fin N → ℝ) → Fin N → ℝ} {z : Fin n → ℝ}
    (hd : DifferentiableAt ℝ F (Q *ᵥ z))
    (ht : ∀ᶠ y in 𝓝 (Q *ᵥ z), A *ᵥ F y = 0) :
    coordDiv (fun u => Qᵀ *ᵥ F (Q *ᵥ u)) z = coordDiv F (Q *ᵥ z) := by
  apply coordDiv_projected Q hd
  filter_upwards [ht] with y hy
  rw [mulVec_mulVec, hQ, sub_mulVec, one_mulVec, ← mulVec_mulVec, hy, mulVec_zero, sub_zero]


/-! Smoothness on the nonsingular locus, needed to pass to section coordinates
and to extend a logarithmically cut off field over the singular set. -/

open scoped ContDiff

section Smooth

open scoped Matrix.Norms.Operator

theorem smooth_weight (x : Fin N → ℝ) : ContDiffAt ℝ ∞ weight x := by
  apply contDiffAt_pi.mpr
  intro i
  exact contDiffAt_const.sub ((contDiffAt_apply ℝ (fun _ : Fin N => ℝ) i x).pow 2)

theorem smooth_W (x : Fin N → ℝ) : ContDiffAt ℝ ∞ (fun y => W (weight y)) x :=
  (Matrix.diagonalLinearMap (Fin N) ℝ ℝ).toContinuousLinearMap.contDiff.contDiffAt.comp x
    (smooth_weight x)

theorem smooth_sandwich {f : (Fin N → ℝ) → Matrix (Fin k) (Fin k) ℝ}
    (hf : ContDiffAt ℝ ∞ f x) {n : ℕ}
    (Y : Matrix (Fin n) (Fin k) ℝ) (Z : Matrix (Fin k) (Fin n) ℝ) :
    ContDiffAt ℝ ∞ (fun y => Y * f y * Z) x := by
  let F := ((mulRightLinearMap (Fin n) ℝ Z).comp
    (mulLeftLinearMap (Fin k) ℝ Y)).toContinuousLinearMap
  exact F.contDiff.contDiffAt.comp x hf

theorem smooth_U (A : Matrix (Fin k) (Fin N) ℝ) (x : Fin N → ℝ) :
    ContDiffAt ℝ ∞ (fun y => U A (weight y)) x :=
  smooth_sandwich (smooth_W x) A Aᵀ

theorem smooth_T (h : IsUnit (U A (weight x))) :
    ContDiffAt ℝ ∞ (fun y => T A (weight y)) x := by
  have hi := contDiffAt_ringInverse (n := ∞) ℝ h.unit
  rw [IsUnit.unit_spec] at hi
  simpa only [T, Matrix.nonsing_inv_eq_ringInverse, Function.comp_def] using!
    hi.comp x (smooth_U A x)

theorem smooth_P (h : IsUnit (U A (weight x))) :
    ContDiffAt ℝ ∞ (fun y => P A (weight y)) x :=
  smooth_sandwich (smooth_T h) Aᵀ A

theorem smooth_B (h : IsUnit (U A (weight x))) :
    ContDiffAt ℝ ∞ (fun y => B A (weight y)) x :=
  (smooth_W x).sub (((smooth_W x).mul (smooth_P h)).mul (smooth_W x))

theorem smooth_L (h : IsUnit (U A (weight x))) :
    ContDiffAt ℝ ∞ (fun y => L A (weight y)) x := by
  let F := ((Matrix.diagonalLinearMap (Fin N) ℝ ℝ).comp
    (Matrix.diagLinearMap (Fin N) ℝ ℝ)).toContinuousLinearMap
  exact F.contDiff.contDiffAt.comp x (smooth_P h)

theorem smooth_entry {f : (Fin N → ℝ) → Matrix (Fin k) (Fin k) ℝ}
    (hf : ContDiffAt ℝ ∞ f x) (i j : Fin k) : ContDiffAt ℝ ∞ (fun y => f y i j) x :=
  (Matrix.entryLinearMap ℝ ℝ i j).toContinuousLinearMap.contDiff.contDiffAt.comp x hf

theorem smooth_mulVec {f : (Fin N → ℝ) → Matrix (Fin N) (Fin N) ℝ}
    {v : (Fin N → ℝ) → Fin N → ℝ}
    (hf : ContDiffAt ℝ ∞ f x) (hv : ContDiffAt ℝ ∞ v x) :
    ContDiffAt ℝ ∞ (fun y => f y *ᵥ v y) x := by
  apply contDiffAt_pi.mpr
  intro i
  simp only [mulVec, dotProduct]
  exact ContDiffAt.sum fun j _ => (smooth_entry hf i j).mul (contDiffAt_pi.mp hv j)

theorem smooth_field (h : IsUnit (U A (weight x))) {v : (Fin N → ℝ) → Fin N → ℝ}
    (hv : ContDiffAt ℝ ∞ v x) : ContDiffAt ℝ ∞ (field A v) x :=
  smooth_mulVec (smooth_B h) hv

theorem smooth_det_U (A : Matrix (Fin k) (Fin N) ℝ) (x : Fin N → ℝ) :
    ContDiffAt ℝ ∞ (fun y => (U A (weight y)).det) x := by
  simp only [det_apply']
  apply ContDiffAt.sum
  intro σ _
  apply contDiffAt_const.mul
  generalize (Finset.univ : Finset (Fin k)) = s
  induction s using Finset.induction_on with
  | empty => simp [contDiffAt_const]
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact (smooth_entry (smooth_U A x) (σ i) i).mul ih

end Smooth


theorem det_U_ne (h : IsUnit (U A (weight x))) : (U A (weight x)).det ≠ 0 :=
  ((isUnit_iff_isUnit_det _).mp h).ne_zero

theorem eventually_unit_U (h : IsUnit (U A (weight x))) :
    ∀ᶠ y in 𝓝 x, IsUnit (U A (weight y)) := by
  filter_upwards [(smooth_det_U A x).continuousAt.eventually_ne (det_U_ne h)] with y hy
  exact (isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hy)

theorem field_tangent (h : IsUnit (U A (weight x))) (v : (Fin N → ℝ) → Fin N → ℝ) :
    A *ᵥ field A v x = 0 := by
  rw [field, mulVec_mulVec, AB h, zero_mulVec]

theorem field_face (A : Matrix (Fin k) (Fin N) ℝ) (v : (Fin N → ℝ) → Fin N → ℝ)
    {i : Fin N} (hi : |x i| = 1) : field A v x i = 0 := by
  have hw : weight x i = 0 := by simp [weight, ← sq_abs (x i), hi]
  simp only [field, mulVec, dotProduct, B_face A hw, zero_mul, Finset.sum_const_zero]

theorem coordDiv_section_field {n : ℕ} {Q : Matrix (Fin N) (Fin n) ℝ}
    (hQ : Q * Qᵀ = 1 - Aᵀ * A) {z : Fin n → ℝ}
    (h : IsUnit (U A (weight (Q *ᵥ z)))) {v : (Fin N → ℝ) → Fin N → ℝ}
    (hv : ContDiffAt ℝ ∞ v (Q *ᵥ z)) :
    coordDiv (fun u => Qᵀ *ᵥ field A v (Q *ᵥ u)) z = coordDiv (field A v) (Q *ᵥ z) :=
  coordDiv_section hQ ((smooth_field h hv).differentiableAt (by simp))
    ((eventually_unit_U h).mono fun _ hy => field_tangent hy v)

/-- The explicit zero case avoids evaluating a cutoff at Lean's log 0 = 0. -/
def cutField (A : Matrix (Fin k) (Fin N) ℝ) (χ : ℝ → ℝ)
    (v : (Fin N → ℝ) → Fin N → ℝ) (x : Fin N → ℝ) :=
  if (U A (weight x)).det = 0 then 0
  else χ (Real.log (U A (weight x)).det) • field A v x

theorem cutField_nonsingular (h : IsUnit (U A (weight x))) (χ : ℝ → ℝ)
    (v : (Fin N → ℝ) → Fin N → ℝ) :
    cutField A χ v =ᶠ[𝓝 x] fun y => χ (Real.log (U A (weight y)).det) • field A v y := by
  filter_upwards [eventually_unit_U h] with y hy
  exact ite_eq_right (det_U_ne hy)

theorem cutField_singular {χ : ℝ → ℝ} {b : ℝ} (hχ : ∀ t ≤ b, χ t = 0)
    (h : (U A (weight x)).det = 0) (v : (Fin N → ℝ) → Fin N → ℝ) :
    cutField A χ v =ᶠ[𝓝 x] fun _ => 0 := by
  have he : |(U A (weight x)).det| < Real.exp b := by simpa [h] using Real.exp_pos b
  filter_upwards [(smooth_det_U A x).continuousAt.abs.eventually_lt continuousAt_const he] with y hy
  rw [cutField]
  split
  · rfl
  · rename_i hn
    have hl : Real.log (U A (weight y)).det ≤ b := by
        rw [← Real.log_abs, Real.log_le_iff_le_exp (abs_pos.mpr hn)]
        exact hy.le
    rw [hχ _ hl, zero_smul]

theorem cutField_tangent (A : Matrix (Fin k) (Fin N) ℝ) (χ : ℝ → ℝ)
    (v : (Fin N → ℝ) → Fin N → ℝ) (x : Fin N → ℝ) :
    A *ᵥ cutField A χ v x = 0 := by
  rw [cutField]
  split
  · exact mulVec_zero _
  · rename_i hn
    rw [mulVec_smul, field_tangent ((isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hn)), smul_zero]

theorem cutField_face (A : Matrix (Fin k) (Fin N) ℝ) (χ : ℝ → ℝ)
    (v : (Fin N → ℝ) → Fin N → ℝ) {i : Fin N} (hi : |x i| = 1) :
    cutField A χ v x i = 0 := by
  rw [cutField]
  split
  · rfl
  · simp only [Pi.smul_apply, field_face A v hi, smul_zero]

theorem smooth_cutField (A : Matrix (Fin k) (Fin N) ℝ) {χ : ℝ → ℝ} {b : ℝ}
    (hc : ContDiff ℝ ∞ χ) (hχ : ∀ t ≤ b, χ t = 0) {v : (Fin N → ℝ) → Fin N → ℝ}
    (hv : ∀ y, IsUnit (U A (weight y)) → ContDiffAt ℝ ∞ v y) :
    ContDiff ℝ ∞ (cutField A χ v) := by
  rw [contDiff_iff_contDiffAt]
  intro y
  by_cases hy : (U A (weight y)).det = 0
  · exact contDiffAt_const.congr_of_eventuallyEq (cutField_singular hχ hy v)
  have hu := (isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hy)
  have he := hc.contDiffAt.comp y ((smooth_det_U A y).log hy)
  exact (he.smul (smooth_field hu (hv y hu))).congr_of_eventuallyEq (cutField_nonsingular hu χ v)


theorem coordDiv_congr {F G : (Fin N → ℝ) → Fin N → ℝ} (he : F =ᶠ[𝓝 x] G) :
    coordDiv F x = coordDiv G x := by
  refine Finset.sum_congr rfl fun i _ => ?_
  apply Filter.EventuallyEq.deriv_eq
  have hc : Continuous (coordLine x i) := by unfold coordLine; fun_prop
  have ht : Tendsto (coordLine x i) (𝓝 0) (𝓝 x) := by
    simpa only [coordLine_zero] using hc.tendsto (0 : ℝ)
  exact (he.comp_tendsto ht).mono fun _ h => congrFun h i

theorem coordDiv_cutField (h : IsUnit (U A (weight x)))
    {χ : ℝ → ℝ} {dχ : ℝ} (hχ : HasDerivAt χ dχ (Real.log (U A (weight x)).det))
    {v : (Fin N → ℝ) → Fin N → ℝ} (hv : ContDiffAt ℝ ∞ v x) :
    coordDiv (cutField A χ v) x =
      χ (Real.log (U A (weight x)).det) * coordDiv (field A v) x -
      2 * dχ * ((L A (weight x) *ᵥ x) ⬝ᵥ field A v x) := by
  rw [coordDiv_congr (cutField_nonsingular h χ v)]
  apply coordDiv_cut h hχ
  intro i
  have hi : DifferentiableAt ℝ (coordLine x i) 0 := by unfold coordLine; fun_prop
  have hf := (contDiffAt_pi.mp (smooth_field h hv) i).differentiableAt (by simp)
  exact DifferentiableAt.comp (g := fun y => field A v y i) 0 (by simpa only [coordLine_zero] using hf) hi

theorem coordDiv_cutField_singular {χ : ℝ → ℝ} {b : ℝ} (hχ : ∀ t ≤ b, χ t = 0)
    (h : (U A (weight x)).det = 0) (v : (Fin N → ℝ) → Fin N → ℝ) :
    coordDiv (cutField A χ v) x = 0 := by
  rw [coordDiv_congr (cutField_singular hχ h v)]
  simp [coordDiv]

theorem coordDiv_section_cutField {n : ℕ} {Q : Matrix (Fin N) (Fin n) ℝ}
    (hQ : Q * Qᵀ = 1 - Aᵀ * A) (z : Fin n → ℝ) {χ : ℝ → ℝ} {b : ℝ}
    (hc : ContDiff ℝ ∞ χ) (hχ : ∀ t ≤ b, χ t = 0) {v : (Fin N → ℝ) → Fin N → ℝ}
    (hv : ∀ y, IsUnit (U A (weight y)) → ContDiffAt ℝ ∞ v y) :
    coordDiv (fun u => Qᵀ *ᵥ cutField A χ v (Q *ᵥ u)) z =
      coordDiv (cutField A χ v) (Q *ᵥ z) :=
  coordDiv_section hQ ((smooth_cutField A hc hχ hv).contDiffAt.differentiableAt (by simp))
    (Eventually.of_forall (cutField_tangent A χ v))


/-! Pointwise domination and the final three identities before integration. -/

theorem l_nonneg (A : Matrix (Fin k) (Fin N) ℝ) (hw : ∀ i, 0 ≤ w i) (i : Fin N) :
    0 ≤ l A w i := (P_psd A hw).diag_nonneg

theorem wl_le_one (h : IsUnit (U A w)) (hw : ∀ i, 0 ≤ w i) (i : Fin N) :
    w i * l A w i ≤ 1 := by
  rcases (hw i).eq_or_lt with hi | hi
  · rw [← hi, zero_mul]
    exact zero_le_one
  have hb := (B_psd h hw).diag_nonneg (i := i)
  rw [B_diag] at hb
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hb hi)

theorem mixed_S_sq_le (h : IsUnit (U A w)) (hwx : w = weight x) (hx : ∀ i, x i ^ 2 ≤ 1) :
    ((S A w *ᵥ x) ⬝ᵥ (S A w *ᵥ (L A w *ᵥ x))) ^ 2 ≤ (N : ℝ) * Mstar A w := by
  have hw : ∀ i, 0 ≤ w i := hwx.symm ▸ weight_nonneg hx
  have hw1 : ∀ i, w i ≤ 1 := hwx.symm ▸ weight_le_one x
  have hc : (W w * P A w * W w).PosSemidef := by
    simpa only [B, sub_sub_cancel] using W_sub_B_psd A hw
  rw [S_dot A hw]
  apply (mixed_sq_le hc _ _).trans
  exact mul_le_mul ((quad_le (B_psd h hw) x).trans (W_form_le_N hw hw1 hx))
    ((quad_le (B_psd h hw) _).trans ((L_W_form A w x).le.trans (zSq_le A hw hx)))
    (quad_nonneg hc _) (Nat.cast_nonneg _)

theorem secondDiv_abs_le (hker : A *ᵥ x = 0) (h : IsUnit (U A (weight x)))
    (hx : ∀ i, x i ^ 2 ≤ 1) :
    |coordDiv (field A id) x| ≤ 4 * (N : ℝ) + Mstar A (weight x) := by
  let w := weight x
  have hw : ∀ i, 0 ≤ w i := weight_nonneg hx
  have hb := B_psd h hw
  have ht : 0 ≤ (B A w).trace := hb.trace_nonneg
  have ht' : (B A w).trace ≤ (N : ℝ) := by
    have hn : (N : ℝ) = ∑ _i : Fin N, (1 : ℝ) := by simp
    rw [hn, trace]
    refine Finset.sum_le_sum fun i _ => le_trans ?_ (weight_le_one x i)
    have hi := (W_sub_B_psd A hw).diag_nonneg (i := i)
    rw [Matrix.sub_apply, W, diagonal_apply_eq] at hi
    exact sub_nonneg.mp hi
  have hn : x ⬝ᵥ x ≤ (N : ℝ) := by
    simpa only [dotProduct, sq, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one] using Finset.sum_le_sum (s := Finset.univ) (fun i _ => hx i)
  have h0 : 0 ≤ x ⬝ᵥ x := by
    exact Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)
  have hm := second_cut_abs_le h rfl hx
  have hu : 2 * |(L A w *ᵥ x) ⬝ᵥ (B A w *ᵥ x)| ≤ Mstar A w + N := by
    nlinarith only [hm, Real.sq_sqrt (Mstar_nonneg A hw), Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) N),
      sq_nonneg (Real.sqrt (Mstar A w) - Real.sqrt N)]
  have he : (∑ i, ∑ j, B A w i j * (1 : Matrix (Fin N) (Fin N) ℝ) i j) = (B A w).trace := by
    simp [Matrix.one_apply, trace]
  rw [coordDiv_second h, fieldDiv_eq hker, he]
  rw [abs_le]
  have hlo := neg_le_abs ((L A w *ᵥ x) ⬝ᵥ (B A w *ᵥ x))
  have hhi := le_abs_self ((L A w *ᵥ x) ⬝ᵥ (B A w *ᵥ x))
  constructor <;> linarith only [ht, ht', hn, h0, hu, hlo, hhi]


theorem thirdDiv_abs_le (hker : A *ᵥ x = 0) (h : IsUnit (U A (weight x)))
    (hx : ∀ i, x i ^ 2 ≤ 1) :
    |coordDiv (field A (fun y => W (weight y) *ᵥ (L A (weight y) *ᵥ y))) x| ≤
      4 * (k : ℝ) + (3 / 2 : ℝ) * Mstar A (weight x) := by
  rw [coordDiv_third h, thirdDiv_eq hker rfl]
  apply (abs_add_le _ _).trans
  refine add_le_add ?_ (thirdError_le h rfl hx)
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  rw [← sum_wl h, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have hw := weight_nonneg hx
  have hl := mul_nonneg (hw i) (l_nonneg A hw i)
  rw [abs_mul, abs_of_nonneg hl, mul_comm (4 : ℝ)]
  apply mul_le_mul_of_nonneg_left _ hl
  rw [abs_le]
  constructor <;> linarith [sq_nonneg (x i), hx i]

theorem inertia_error_pointwise (hker : A *ᵥ x = 0) (h : IsUnit (U A (weight x)))
    (hx : ∀ i, x i ^ 2 ≤ 1) :
    |(∑ i, weight x i * l A (weight x) i * (1 - 3 * x i ^ 2)) - 2 / 5 * (k : ℝ) -
      3 / 5 * coordDiv (field A (fun y => W (weight y) *ᵥ (L A (weight y) *ᵥ y))) x| ≤
      9 / 10 * Mstar A (weight x) := by
  rw [coordDiv_third h, rescale_third hker h rfl, mul_sub, sub_right_comm,
    sub_self, zero_sub, abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 5)]
  linarith only [thirdError_le h rfl hx]

theorem first_cut_coercive (hA : A * Aᵀ = 1) (hker : A *ᵥ x = 0)
    (h : IsUnit (U A (weight x))) (hx : ∀ i, x i ^ 2 ≤ 1)
    {m : ℝ} (hm : ∀ i, rho A i ≤ m) {χ : ℝ → ℝ} {dχ : ℝ}
    (hχ : HasDerivAt χ dχ (Real.log (U A (weight x)).det))
    (hc : 0 ≤ χ (Real.log (U A (weight x)).det)) (hd : 0 ≤ dχ) :
    coordDiv (cutField A χ (fun y => L A (weight y) *ᵥ y)) x +
      (2 - 4 * m) * χ (Real.log (U A (weight x)).det) * (T A (weight x)).trace ≤
      3 * k * χ (Real.log (U A (weight x)).det) := by
  have hv : ContDiffAt ℝ ∞ (fun y => L A (weight y) *ᵥ y) x :=
    smooth_mulVec (smooth_L h) contDiffAt_id
  rw [coordDiv_cutField h hχ hv, coordDiv_first h, field]
  have he := firstDiv_coercive hA hker h rfl hx (fun i => (rho_eq A i).symm.le.trans (hm i))
  have hn := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hd)
    (first_cut_nonneg h (weight_nonneg hx) x)
  linarith only [mul_le_mul_of_nonneg_right he hc, hn]

/-- Obtain the projection identity required by coordDiv_section from an
orthonormal system of N − k tangent columns. -/
theorem section_frame_projection {n : ℕ} {Q : Matrix (Fin N) (Fin n) ℝ}
    (hA : A * Aᵀ = 1) (hQ : Qᵀ * Q = 1) (hker : A * Q = 0) (hdim : k + n = N) :
    Q * Qᵀ = 1 - Aᵀ * A := by
  let C := 1 - Aᵀ * A - Q * Qᵀ
  have hker' : Qᵀ * Aᵀ = 0 := by rw [← transpose_mul, hker, transpose_zero]
  have ha : A * C = 0 := by
    unfold C
    rw [Matrix.mul_sub, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, hA, hker, Matrix.one_mul, Matrix.zero_mul, sub_self, sub_zero]
  have hq : Qᵀ * C = 0 := by
    unfold C
    rw [Matrix.mul_sub, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, hQ, hker', Matrix.one_mul, Matrix.zero_mul, sub_zero, sub_self]
  have hc : C * C = C := by
    change (1 - Aᵀ * A - Q * Qᵀ) * C = C
    rw [Matrix.sub_mul, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc Aᵀ A C, ha,
      Matrix.mul_assoc Q Qᵀ C, hq, Matrix.mul_zero, Matrix.mul_zero, sub_zero, sub_zero]
  have hs : Cᵀ = C := by simp [C]
  have ht : C.trace = 0 := by
    have hd : (k : ℝ) + n = N := by exact_mod_cast hdim
    unfold C
    rw [trace_sub, trace_sub, trace_mul_comm Aᵀ A, hA, trace_mul_comm Q Qᵀ, hQ]
    simp only [trace_one, Fintype.card_fin]
    linarith
  have hz : C = 0 := trace_conjTranspose_mul_self_eq_zero_iff.mp (by
    rw [conjTranspose_eq_transpose_of_trivial, hs, hc, ht])
  exact (sub_eq_zero.mp hz).symm

/-- Flux against the coordinate face normal expressed in the section frame. -/
theorem cutField_normal_flux {n : ℕ} {Q : Matrix (Fin N) (Fin n) ℝ}
    (hQ : Q * Qᵀ = 1 - Aᵀ * A) (χ : ℝ → ℝ) (v : (Fin N → ℝ) → Fin N → ℝ)
    {i : Fin N} (hi : |x i| = 1) :
    (Qᵀ *ᵥ Pi.single i 1) ⬝ᵥ (Qᵀ *ᵥ cutField A χ v x) = 0 := by
  rw [dotProduct_comm, dotProduct_transpose_mulVec, mulVec_mulVec, hQ, sub_mulVec, one_mulVec,
    ← mulVec_mulVec, cutField_tangent, mulVec_zero, sub_zero, dotProduct_comm,
    dotProduct_single_one, cutField_face A χ v hi]

end CubeSections.Tangent

