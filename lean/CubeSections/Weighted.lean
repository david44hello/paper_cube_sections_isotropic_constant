-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import CubeSections.Analysis

@[expose] public section

noncomputable section

namespace CubeSections.Weighted

open Matrix MeasureTheory
open scoped Matrix.Norms.Frobenius

/-! §5, estimates with the individual normal weights.
Vectors are real functions on a finite coordinate type. Throughout this file
the matrix norm is the Frobenius norm. The operator bound in the last part
is expressed separately. -/

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

def sqW (w u : ι → ℝ) := ∑ i, w i * u i ^ 2
def dotW (w u v : ι → ℝ) := ∑ i, w i * u i * v i
def delta (ρ : ι → ℝ) := ∑ i, ρ i ^ 2
def error (w l ρ : ι → ℝ) := sqW w (fun i => l i - (3/2) * ρ i)
def rho (A : Matrix κ ι ℝ) (i : ι) := (Aᵀ * A) i i
def ell (A : Matrix κ ι ℝ) (T : Matrix κ κ ℝ) (i : ι) := (Aᵀ * T * A) i i

theorem delta_nonneg (ρ : ι → ℝ) : 0 ≤ delta ρ :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem sqW_nonneg {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (u : ι → ℝ) :
    0 ≤ sqW w u := Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (sq_nonneg _)

omit [Fintype ι] in
theorem rho_sum (A : Matrix κ ι ℝ) (i : ι) :
    rho A i = ∑ a, A a i ^ 2 := by simp [rho, Matrix.mul_apply, sq]

omit [Fintype ι] in
theorem rho_nonneg (A : Matrix κ ι ℝ) (i : ι) : 0 ≤ rho A i := by
  rw [rho_sum]
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem frobenius_sq (B : Matrix κ ι ℝ) : ‖B‖ ^ 2 = (B * Bᵀ).trace := by
  simpa using Matrix.frobenius_norm_sq_eq_trace B

theorem frobenius_sq_sum (B : Matrix κ ι ℝ) : ‖B‖ ^ 2 = ∑ i, ∑ a, B a i ^ 2 := by
  rw [frobenius_sq, trace_mul_comm]
  simp [trace, Matrix.mul_apply, sq]

section Matrices
variable [DecidableEq ι]

def U (A : Matrix κ ι ℝ) (w : ι → ℝ) := A * diagonal w * Aᵀ
def rootW (w : ι → ℝ) := diagonal fun i => Real.sqrt (w i)

theorem rootW_sq {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) :
    rootW w * rootW w = diagonal w := by
  rw [rootW, diagonal_mul_diagonal]
  congr 1
  funext i
  exact Real.mul_self_sqrt (hw i)

theorem weighted_frobenius (A : Matrix κ ι ℝ) (H : Matrix κ κ ℝ)
    {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) :
    ‖H * A * rootW w‖ ^ 2 = ∑ i, w i * ∑ a, (H * A) a i ^ 2 := by
  rw [frobenius_sq_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [rootW, mul_diagonal, mul_pow, Real.sq_sqrt (hw i), mul_comm]

theorem weighted_trace (A : Matrix κ ι ℝ) (H : Matrix κ κ ℝ)
    {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) :
    ‖H * A * rootW w‖ ^ 2 = (U A w * (Hᵀ * H)).trace := by
  have hs : (rootW w)ᵀ = rootW w := diagonal_transpose _
  rw [frobenius_sq, transpose_mul, hs, transpose_mul, Matrix.mul_assoc (H * A),
    ← Matrix.mul_assoc (rootW w), rootW_sq hw, U]
  simp only [Matrix.mul_assoc]
  rw [trace_mul_comm H]
  simp only [Matrix.mul_assoc]

theorem weighted_diagonal_le_frobenius (H : Matrix κ κ ℝ)
    {A : Matrix κ ι ℝ} {w : ι → ℝ} {m : ℝ}
    (hw : ∀ i, 0 ≤ w i) (hm : ∀ i, rho A i ≤ m) :
    sqW w (ell A H) ≤ m * ‖H * A * rootW w‖ ^ 2 := by
  rw [weighted_frobenius A H hw, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [mul_left_comm m]
  apply mul_le_mul_of_nonneg_left _ (hw i)
  have hc : ell A H i ^ 2 ≤ rho A i * ∑ a, (H * A) a i ^ 2 := by
    rw [ell, rho_sum, Matrix.mul_assoc, Matrix.mul_apply]
    exact Finset.sum_mul_sq_le_sq_mul_sq _ (fun a => A a i) (fun a => (H * A) a i)
  exact hc.trans (mul_le_mul_of_nonneg_right (hm i) (Finset.sum_nonneg fun _ _ => sq_nonneg _))

variable [DecidableEq κ]

def shift (T : Matrix κ κ ℝ) := T - (3 / 2 : ℝ) • (1 : Matrix κ κ ℝ)
def traceError (A : Matrix κ ι ℝ) (w : ι → ℝ) (T : Matrix κ κ ℝ) :=
  (U A w * shift T ^ 2).trace

omit [Fintype ι] [DecidableEq ι] in
theorem ell_shift (A : Matrix κ ι ℝ) (T : Matrix κ κ ℝ) :
    ell A (shift T) = fun i => ell A T i - 3 / 2 * rho A i := by
  funext i
  simp [ell, shift, rho, Matrix.mul_sub, Matrix.sub_mul]

theorem shift_frobenius (A : Matrix κ ι ℝ) {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i)
    {T : Matrix κ κ ℝ} (hs : Tᵀ = T) :
    ‖shift T * A * rootW w‖ ^ 2 = traceError A w T := by
  have hs' : (shift T)ᵀ = shift T := by simp [shift, hs]
  rw [weighted_trace A _ hw, hs', traceError, sq]

/-- The pointwise estimate underlying the first part of (smallmixed).
It works for every symmetric T, even when U is singular. -/
theorem weighted_error_trace {A : Matrix κ ι ℝ} {T : Matrix κ κ ℝ}
    {w : ι → ℝ} {m : ℝ} (hs : Tᵀ = T) (hw : ∀ i, 0 ≤ w i)
    (hm : ∀ i, rho A i ≤ m) :
    error w (ell A T) (rho A) ≤ m * traceError A w T := by
  have h := weighted_diagonal_le_frobenius (shift T) hw hm
  rw [ell_shift, shift_frobenius A hw hs] at h
  exact h

theorem weighted_error_inverse {A : Matrix κ ι ℝ} {w : ι → ℝ} {m : ℝ}
    (hw : ∀ i, 0 ≤ w i) (hm : ∀ i, rho A i ≤ m) :
    error w (ell A (U A w)⁻¹) (rho A) ≤ m * traceError A w (U A w)⁻¹ := by
  apply weighted_error_trace _ hw hm
  rw [Matrix.transpose_nonsing_inv]
  congr 1
  simp [U, Matrix.mul_assoc]

end Matrices

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

theorem weighted_error_integral [DecidableEq ι] [DecidableEq κ]
    {A : Matrix κ ι ℝ} {W : Ω → ι → ℝ} {T : Ω → Matrix κ κ ℝ} {m J : ℝ}
    (hm : 0 ≤ m) (hr : ∀ i, rho A i ≤ m)
    (hw : ∀ᵐ z ∂μ, ∀ i, 0 ≤ W z i) (hs : ∀ᵐ z ∂μ, (T z)ᵀ = T z)
    (hi : Integrable (fun z => traceError A (W z) (T z)) μ)
    (hj : (∫ z, traceError A (W z) (T z) ∂μ) ≤ J * delta (rho A)) :
    (∫ z, error (W z) (ell A (T z)) (rho A) ∂μ) ≤ J * m * delta (rho A) := by
  have hh := integral_mono_of_nonneg
    (f := fun z => error (W z) (ell A (T z)) (rho A))
    (by filter_upwards [hw] with z hz; exact sqW_nonneg hz _) (hi.const_mul m)
    (by
      filter_upwards [hw, hs] with z hz hsz
      exact weighted_error_trace hsz hz hr)
  rw [integral_const_mul] at hh
  exact hh.trans ((mul_le_mul_of_nonneg_left hj hm).trans_eq (by ring))

/-! The energy of PWu in the W metric agrees with the squared Euclidean norm
of S u. Only symmetry of P and PWP = P are needed for contraction. -/

def proj (w : ι → ℝ) (P : Matrix ι ι ℝ) (u : ι → ℝ) := P *ᵥ (w * u)
def energy (w : ι → ℝ) (P : Matrix ι ι ℝ) (u : ι → ℝ) := sqW w (proj w P u)

variable {w l x y ρ : ι → ℝ} {P : Matrix ι ι ℝ} {m : ℝ}

theorem dotW_eq (w u v : ι → ℝ) : dotW w u v = (w * u) ⬝ᵥ v := rfl

theorem dotW_comm (w u v : ι → ℝ) : dotW w u v = dotW w v u := by
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

theorem dotW_self (w u : ι → ℝ) : dotW w u u = sqW w u := by
  simp [dotW, sqW, sq, mul_assoc]

theorem sqW_sub (w u v : ι → ℝ) :
    sqW w (u - v) = sqW w u - 2 * dotW w u v + sqW w v := by
  unfold sqW dotW
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Pi.sub_apply]
  ring

theorem proj_symm (hP : Pᵀ = P) (w u v : ι → ℝ) :
    dotW w u (proj w P v) = dotW w (proj w P u) v := by
  rw [dotW_comm w (proj w P u), dotW_eq, dotW_eq, proj, proj,
    dotProduct_mulVec, ← mulVec_transpose, hP, dotProduct_comm]

theorem proj_sub_smul (w : ι → ℝ) (P : Matrix ι ι ℝ) (u v : ι → ℝ) (c : ℝ) :
    proj w P (u - c • v) = proj w P u - c • proj w P v := by
  unfold proj
  rw [mul_sub, mul_smul_comm, mulVec_sub, mulVec_smul]

theorem sqW_product_le (hw : ∀ i, 0 ≤ w i) (hx : ∀ i, |x i| ≤ 1) (u : ι → ℝ) :
    sqW w (u * x) ≤ sqW w u := by
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Pi.mul_apply, mul_pow]
  exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (sq_nonneg _)
    (by nlinarith [sq_abs (x i), hx i, abs_nonneg (x i)])) (hw i)

theorem sqW_le_delta (hw1 : ∀ i, w i ≤ 1) (u : ι → ℝ) : sqW w u ≤ delta u :=
  Finset.sum_le_sum fun i _ => mul_le_of_le_one_left (sq_nonneg _) (hw1 i)

section Projection
variable [DecidableEq ι]

theorem diagonal_action (w u : ι → ℝ) : diagonal w *ᵥ u = w * u := by
  funext i
  exact mulVec_diagonal _ _ _

theorem proj_idem (hp : P * diagonal w * P = P) (u : ι → ℝ) :
    proj w P (proj w P u) = proj w P u := by
  unfold proj
  rw [← diagonal_action w (P *ᵥ _), mulVec_mulVec, mulVec_mulVec, hp]

theorem energy_eq (hs : Pᵀ = P) (hp : P * diagonal w * P = P) (u : ι → ℝ) :
    energy w P u = dotW w u (proj w P u) := by
  rw [energy, ← dotW_self, ← proj_symm hs, proj_idem hp]

theorem energy_gram (hs : Pᵀ = P) (hp : P * diagonal w * P = P)
    {S : Matrix κ ι ℝ} (hS : Sᵀ * S = diagonal w * P * diagonal w) (u : ι → ℝ) :
    energy w P u = ∑ a, (S *ᵥ u) a ^ 2 := by
  calc
    _ = u ⬝ᵥ ((Sᵀ * S) *ᵥ u) := by
      rw [energy_eq hs hp, hS, Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec,
        diagonal_action, diagonal_action]
      unfold proj dotW dotProduct
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Pi.mul_apply]
      ring
    _ = _ := by
      rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
      simp [dotProduct, sq]

theorem energy_le (hs : Pᵀ = P) (hp : P * diagonal w * P = P)
    (hw : ∀ i, 0 ≤ w i) (u : ι → ℝ) : energy w P u ≤ sqW w u := by
  have h := sqW_nonneg hw (u - proj w P u)
  rw [sqW_sub, ← energy_eq hs hp] at h
  unfold energy at *
  linarith

theorem reference_energy_le (hs : Pᵀ = P) (hp : P * diagonal w * P = P)
    (hw : ∀ i, 0 ≤ w i) (hw1 : ∀ i, w i ≤ 1) (hx : ∀ i, |x i| ≤ 1) (ρ : ι → ℝ) :
    energy w P (ρ * x) ≤ delta ρ :=
  (energy_le hs hp hw _).trans ((sqW_product_le hw hx _).trans (sqW_le_delta hw1 _))

theorem energy_transfer (hs : Pᵀ = P) (hp : P * diagonal w * P = P)
    (hw : ∀ i, 0 ≤ w i) (hx : ∀ i, |x i| ≤ 1) (l ρ : ι → ℝ) :
    energy w P (l * x) ≤ 2 * error w l ρ + (9/2) * energy w P (ρ * x) := by
  have hh : energy w P (l * x - (3/2 : ℝ) • (ρ * x)) ≤ error w l ρ := by
    rw [← smul_mul_assoc, ← sub_mul]
    exact (energy_le hs hp hw _).trans (sqW_product_le hw hx _)
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℝ) ≤ 2)) le_rfl)
  unfold energy
  rw [proj_sub_smul]
  unfold sqW
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  linarith only [mul_nonneg (hw i)
    (sq_nonneg (proj w P (l * x) i - 3 * proj w P (ρ * x) i))]

end Projection

section ProjectionDiagonal

variable [DecidableEq ι]

def R (w : ι → ℝ) (P : Matrix ι ι ℝ) := rootW w * P * rootW w
def lambdaZero (w ρ : ι → ℝ) (P : Matrix ι ι ℝ) :=
  (1 - R w P) * diagonal (w * ρ) * R w P

theorem R_symm (w : ι → ℝ) (hs : Pᵀ = P) : (R w P)ᵀ = R w P := by
  simp [R, rootW, hs, Matrix.mul_assoc]

theorem R_idem (hw : ∀ i, 0 ≤ w i) (hp : P * diagonal w * P = P) :
    R w P * R w P = R w P := by
  unfold R
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (rootW w) (rootW w), rootW_sq hw,
    ← Matrix.mul_assoc P (diagonal w), ← Matrix.mul_assoc (P * diagonal w), hp]

theorem R_diag (hw : ∀ i, 0 ≤ w i) (P : Matrix ι ι ℝ) (j : ι) :
    R w P j j = w j * P j j := by
  rw [R, rootW, mul_diagonal, diagonal_mul, mul_right_comm, Real.mul_self_sqrt (hw j)]

omit [DecidableEq ι] in
theorem projection_row_sq {Q : Matrix ι ι ℝ} (hs : Qᵀ = Q) (hp : Q * Q = Q) (j : ι) :
    ∑ i, Q j i ^ 2 = Q j j := by
  conv_rhs => rw [← hp, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hji : Q i j = Q j i := congrFun (congrFun hs j) i
  rw [hji, sq]

/-- For nonnegative multipliers in [0,m] the diagonal is a difference
of two numbers in [0,m Qjj], which gives a factor one in place of two. -/
theorem projection_diag_commutator {Q : Matrix ι ι ℝ} {a : ι → ℝ}
    (hs : Qᵀ = Q) (hp : Q * Q = Q) (ha : ∀ i, 0 ≤ a i)
    (ha' : ∀ i, a i ≤ m) (j : ι) :
    |((1 - Q) * diagonal a * Q) j j| ≤ m * Q j j := by
  have he : ((1 - Q) * diagonal a * Q) j j =
      a j * Q j j - ∑ i, a i * Q j i ^ 2 := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.sub_mul, Matrix.sub_apply,
      diagonal_mul, Matrix.mul_apply]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    have hji : Q i j = Q j i := congrFun (congrFun hs j) i
    rw [mul_diagonal, hji]
    ring
  rw [he]
  have hrow := projection_row_sq hs hp j
  have hq : 0 ≤ Q j j := by rw [← hrow]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hl : 0 ≤ ∑ i, a i * Q j i ^ 2 :=
    Finset.sum_nonneg fun i _ => mul_nonneg (ha i) (sq_nonneg _)
  have hu : ∑ i, a i * Q j i ^ 2 ≤ m * Q j j := by
    conv_rhs => rw [← hrow, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (ha' i) (sq_nonneg _)
  rw [abs_le]
  constructor <;> linarith [mul_nonneg (ha j) hq, mul_le_mul_of_nonneg_right (ha' j) hq]

theorem lambdaZero_diag_le (hs : Pᵀ = P) (hp : P * diagonal w * P = P)
    (hw : ∀ i, 0 ≤ w i) (hw1 : ∀ i, w i ≤ 1)
    (hr : ∀ i, 0 ≤ ρ i) (hrm : ∀ i, ρ i ≤ m) (j : ι) :
    |lambdaZero w ρ P j j| ≤ m * w j * P j j := by
  have h := projection_diag_commutator (a := w * ρ) (R_symm w hs) (R_idem hw hp)
    (fun i => mul_nonneg (hw i) (hr i))
    (fun i => (mul_le_of_le_one_left (hr i) (hw1 i)).trans (hrm i)) j
  rw [R_diag hw P, ← mul_assoc] at h
  exact h

end ProjectionDiagonal

section EnergyBound

/-- Young's inequality in the weighted coordinates, with a bounded multiplier. -/
theorem dotW_mul_le {a : ι → ℝ} (hw : ∀ i, 0 ≤ w i)
    (ha : ∀ i, |a i| ≤ m) (u v : ι → ℝ) :
    2 * |dotW w u (a * v)| ≤ m * (sqW w u + sqW w v) := by
  refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by norm_num :
    (0:ℝ) ≤ 2)).trans ?_
  unfold sqW
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have hm := (abs_nonneg _).trans (ha i)
  have huv : 2 * |u i| * |v i| ≤ u i ^ 2 + v i ^ 2 := by
    nlinarith [sq_nonneg (|u i| - |v i|), sq_abs (u i), sq_abs (v i)]
  simp only [Pi.mul_apply, abs_mul, abs_of_nonneg (hw i)]
  calc
    _ = |a i| * w i * (2 * |u i| * |v i|) := by ring
    _ ≤ m * w i * (u i ^ 2 + v i ^ 2) :=
      mul_le_mul (mul_le_mul_of_nonneg_right (ha i) (hw i)) huv
        (by positivity) (mul_nonneg hm (hw i))
    _ = _ := by ring

def diagTerm (w x ρ y d : ι → ℝ) :=
  ∑ i, d i * (2 * x i * y i + (3 * w i - 2) * ρ i)

theorem diagTerm_le {d : ι → ℝ}
    (hm : 0 ≤ m) (hw : ∀ i, 0 ≤ w i) (hw1 : ∀ i, w i ≤ 1)
    (hx : ∀ i, |x i| ≤ 1) (hd : ∀ i, |d i| ≤ m * w i * l i)
    (ρ y : ι → ℝ) :
    |diagTerm w x ρ y d| ≤ m * (2 * sqW w l + sqW w y + delta ρ) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_le_add le_rfl (sqW_le_delta hw1 ρ)) hm)
  unfold sqW
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
  intro i _
  have hw0 := hw i
  have ht : |3 * w i - 2| ≤ 2 := by rw [abs_le]; constructor <;> linarith [hw1 i]
  have hd' := (hd i).trans (mul_le_mul_of_nonneg_left (le_abs_self _) (mul_nonneg hm hw0))
  have hb : |2 * x i * y i + (3 * w i - 2) * ρ i| ≤ 2 * |y i| + 2 * |ρ i| := by
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
      exact mul_le_mul_of_nonneg_right
        (mul_le_of_le_one_right (by norm_num) (hx i)) (abs_nonneg _)
    · rw [abs_mul]
      exact mul_le_mul_of_nonneg_right ht (abs_nonneg _)
  rw [abs_mul]
  calc
    _ ≤ m * w i * |l i| * (2 * |y i| + 2 * |ρ i|) :=
      mul_le_mul hd' hb (abs_nonneg _) (by positivity)
    _ = m * w i * (|l i| * (2 * |y i| + 2 * |ρ i|)) := by ring
    _ ≤ m * w i * (2 * l i ^ 2 + y i ^ 2 + ρ i ^ 2) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      nlinarith [sq_nonneg (|l i| - |y i|), sq_nonneg (|l i| - |ρ i|),
        sq_abs (l i), sq_abs (y i), sq_abs (ρ i)]
    _ = _ := by ring

variable [DecidableEq ι]

/-- The three terms on the right of the weighted energy identity, prior to integration.
Here y is PW(ρx) and l is the diagonal of P. -/
def referenceRhs (w x ρ : ι → ℝ) (P : Matrix ι ι ℝ) :=
  let y := proj w P (ρ * x)
  4 * dotW w (P.diag * x) ((w * ρ) * y) -
    2 * dotW w (P.diag * x) (proj w P ((w * ρ) * y)) +
    diagTerm w x ρ y (lambdaZero w ρ P).diag

theorem referenceRhs_le (hs : Pᵀ = P) (hp : P * diagonal w * P = P)
    (hm : 0 ≤ m) (hw : ∀ i, 0 ≤ w i) (hw1 : ∀ i, w i ≤ 1)
    (hx : ∀ i, |x i| ≤ 1) (hr : ∀ i, 0 ≤ ρ i) (hrm : ∀ i, ρ i ≤ m) :
    |referenceRhs w x ρ P| ≤
      m * (5 * sqW w P.diag + 4 * energy w P (ρ * x) + delta ρ) := by
  let y := proj w P (ρ * x)
  have ha : ∀ i, |(w * ρ) i| ≤ m := by
    intro i
    rw [Pi.mul_apply, abs_of_nonneg (mul_nonneg (hw i) (hr i))]
    exact (mul_le_of_le_one_left (hr i) (hw1 i)).trans (hrm i)
  have hl := sqW_product_le hw hx P.diag
  have h1 := (dotW_mul_le hw ha (P.diag * x) y).trans
    (mul_le_mul_of_nonneg_left (add_le_add hl le_rfl) hm)
  have h2 := (dotW_mul_le hw ha (proj w P (P.diag * x)) y).trans
    (mul_le_mul_of_nonneg_left (add_le_add ((energy_le hs hp hw _).trans hl) le_rfl) hm)
  have h3 := diagTerm_le (d := (lambdaZero w ρ P).diag) (l := P.diag) hm hw hw1 hx
    (lambdaZero_diag_le hs hp hw hw1 hr hrm) ρ y
  unfold referenceRhs
  dsimp only
  rw [proj_symm hs]
  refine (abs_add_le _ _).trans ?_
  refine (add_le_add (abs_sub _ _) h3).trans ?_
  rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 4),
    abs_of_pos (by norm_num : (0:ℝ) < 2)]
  change _ ≤ m * (5 * sqW w P.diag + 4 * sqW w y + delta ρ)
  unfold y at *
  linarith only [h1, h2]

/-- The fixed-weight energy is already bounded by δ pointwise, so Young's
inequality gives a direct integrable majorant without dividing by m. -/
theorem referenceRhs_majorant (hs : Pᵀ = P) (hp : P * diagonal w * P = P)
    (hm : 0 ≤ m) (hw : ∀ i, 0 ≤ w i) (hw1 : ∀ i, w i ≤ 1)
    (hx : ∀ i, |x i| ≤ 1) (hr : ∀ i, 0 ≤ ρ i) (hrm : ∀ i, ρ i ≤ m) :
    |referenceRhs w x ρ P| ≤ 5 * m * (sqW w P.diag + delta ρ) := by
  refine (referenceRhs_le hs hp hm hw hw1 hx hr hrm).trans ?_
  rw [mul_comm 5 m, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hm
  linarith only [reference_energy_le hs hp hw hw1 hx ρ]

end EnergyBound

section EnergyIntegral
variable [DecidableEq ι] [IsProbabilityMeasure μ]
    {W X : Ω → ι → ℝ} {B : Ω → Matrix ι ι ℝ} {M J : ℝ}

/-- Integrated fixed-weight estimate using exactly the scalar divergence
identity from the test B W L₀ y₀. -/
theorem reference_energy_integral
    (hs : ∀ᵐ z ∂μ, (B z)ᵀ = B z)
    (hp : ∀ᵐ z ∂μ, B z * diagonal (W z) * B z = B z)
    (hm : 0 ≤ m) (hr : ∀ i, 0 ≤ ρ i) (hrm : ∀ i, ρ i ≤ m)
    (hw : ∀ᵐ z ∂μ, ∀ i, 0 ≤ W z i) (hw1 : ∀ᵐ z ∂μ, ∀ i, W z i ≤ 1)
    (hx : ∀ᵐ z ∂μ, ∀ i, |X z i| ≤ 1)
    (hi : Integrable (fun z => sqW (W z) (B z).diag) μ)
    (hM : (∫ z, sqW (W z) (B z).diag ∂μ) ≤ M * delta ρ)
    (hdiv : 4 * (∫ z, energy (W z) (B z) (ρ * X z) ∂μ) =
      ∫ z, referenceRhs (W z) (X z) ρ (B z) ∂μ) :
    (∫ z, energy (W z) (B z) (ρ * X z) ∂μ) ≤
      5 / 4 * (M + 1) * m * delta ρ := by
  have h := norm_integral_le_of_norm_le (f := fun z => referenceRhs (W z) (X z) ρ (B z))
    ((hi.add (integrable_const (delta ρ))).const_mul (5 * m)) (by
      filter_upwards [hs, hp, hw, hw1, hx] with z hsz hpz hwz hw1z hxz
      rw [Real.norm_eq_abs]
      exact referenceRhs_majorant hsz hpz hm hwz hw1z hxz hr hrm)
  simp only [Real.norm_eq_abs, Pi.add_apply, integral_const_mul,
    integral_add hi (integrable_const _), integral_const, probReal_univ, one_smul] at h
  linarith only [(le_abs_self _).trans h, hdiv, mul_le_mul_of_nonneg_left hM hm]

theorem energy_integral
    (hs : ∀ᵐ z ∂μ, (B z)ᵀ = B z)
    (hp : ∀ᵐ z ∂μ, B z * diagonal (W z) * B z = B z)
    (hm : 0 ≤ m) (hr : ∀ i, 0 ≤ ρ i) (hrm : ∀ i, ρ i ≤ m)
    (hw : ∀ᵐ z ∂μ, ∀ i, 0 ≤ W z i) (hw1 : ∀ᵐ z ∂μ, ∀ i, W z i ≤ 1)
    (hx : ∀ᵐ z ∂μ, ∀ i, |X z i| ≤ 1)
    (hi : Integrable (fun z => sqW (W z) (B z).diag) μ)
    (hM : (∫ z, sqW (W z) (B z).diag ∂μ) ≤ M * delta ρ)
    (he : Integrable (fun z => error (W z) (B z).diag ρ) μ)
    (hJ : (∫ z, error (W z) (B z).diag ρ ∂μ) ≤ J * m * delta ρ)
    (hy : AEStronglyMeasurable (fun z => energy (W z) (B z) (ρ * X z)) μ)
    (hdiv : 4 * (∫ z, energy (W z) (B z) (ρ * X z) ∂μ) =
      ∫ z, referenceRhs (W z) (X z) ρ (B z) ∂μ) :
    (∫ z, energy (W z) (B z) ((B z).diag * X z) ∂μ) ≤
      (2 * J + 45 / 8 * (M + 1)) * m * delta ρ := by
  have hY := reference_energy_integral hs hp hm hr hrm hw hw1 hx hi hM hdiv
  have hyi : Integrable (fun z => energy (W z) (B z) (ρ * X z)) μ := by
    refine (integrable_const (delta ρ)).mono' hy ?_
    filter_upwards [hs, hp, hw, hw1, hx] with z hsz hpz hwz hw1z hxz
    rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ energy (W z) (B z) (ρ * X z)
      from sqW_nonneg hwz _)]
    exact reference_energy_le hsz hpz hwz hw1z hxz ρ
  have hb := integral_mono_of_nonneg
    (f := fun z => energy (W z) (B z) ((B z).diag * X z))
    (by filter_upwards [hw] with z hz; exact sqW_nonneg hz _)
    ((he.const_mul 2).add (hyi.const_mul (9/2))) (by
      filter_upwards [hs, hp, hw, hx] with z hsz hpz hwz hxz
      exact energy_transfer hsz hpz hwz hxz (B z).diag ρ)
  simp only [Pi.add_apply] at hb
  rw [integral_add (he.const_mul 2) (hyi.const_mul (9/2)), integral_const_mul,
    integral_const_mul] at hb
  linarith only [hb, hJ, hY]

end EnergyIntegral

section NormalMatrix
variable [DecidableEq ι] [DecidableEq κ]

def normal (A : Matrix κ ι ℝ) (w : ι → ℝ) := Aᵀ * (U A w)⁻¹ * A

theorem normal_symm (A : Matrix κ ι ℝ) (w : ι → ℝ) :
    (normal A w)ᵀ = normal A w := by
  simp [normal, U, transpose_nonsing_inv, Matrix.mul_assoc]

theorem normal_proj {A : Matrix κ ι ℝ} (hi : IsUnit (U A w)) :
    normal A w * diagonal w * normal A w = normal A w := by
  have hu : U A w * (U A w)⁻¹ = 1 :=
    mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hi)
  have h : A * diagonal w * normal A w = A := by
    rw [normal, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← U, hu, Matrix.one_mul]
  nth_rw 1 [normal]
  rw [Matrix.mul_assoc (Aᵀ * _) A (diagonal w), Matrix.mul_assoc (Aᵀ * _), h]
  rfl

/-- Second part of (smallmixed) specialized to the actual inverse. Trace
control and M are the two inputs from the inverse lemma. -/
theorem smallmixed [IsProbabilityMeasure μ]
    {A : Matrix κ ι ℝ} {W X : Ω → ι → ℝ} {J M : ℝ}
    (hinv : ∀ᵐ z ∂μ, IsUnit (U A (W z)))
    (hm : 0 ≤ m) (hrm : ∀ i, rho A i ≤ m)
    (hw : ∀ᵐ z ∂μ, ∀ i, 0 ≤ W z i) (hw1 : ∀ᵐ z ∂μ, ∀ i, W z i ≤ 1)
    (hx : ∀ᵐ z ∂μ, ∀ i, |X z i| ≤ 1)
    (hi : Integrable (fun z => sqW (W z) (normal A (W z)).diag) μ)
    (hM : (∫ z, sqW (W z) (normal A (W z)).diag ∂μ) ≤ M * delta (rho A))
    (ht : Integrable (fun z => traceError A (W z) (U A (W z))⁻¹) μ)
    (hj : (∫ z, traceError A (W z) (U A (W z))⁻¹ ∂μ) ≤ J * delta (rho A))
    (me : AEStronglyMeasurable
      (fun z => error (W z) (normal A (W z)).diag (rho A)) μ)
    (my : AEStronglyMeasurable
      (fun z => energy (W z) (normal A (W z)) (rho A * X z)) μ)
    (hdiv : 4 * (∫ z, energy (W z) (normal A (W z)) (rho A * X z) ∂μ) =
      ∫ z, referenceRhs (W z) (X z) (rho A) (normal A (W z)) ∂μ) :
    (∫ z, energy (W z) (normal A (W z)) ((normal A (W z)).diag * X z) ∂μ) ≤
      (2 * J + 45 / 8 * (M + 1)) * m * delta (rho A) := by
  have he : Integrable (fun z => error (W z) (normal A (W z)).diag (rho A)) μ := by
    refine (ht.const_mul m).mono' me ?_
    filter_upwards [hw] with z hz
    rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ error (W z) (normal A (W z)).diag (rho A)
      from sqW_nonneg hz _)]
    exact weighted_error_inverse hz hrm
  have hJ := weighted_error_integral hm hrm hw
    (T := fun z => (U A (W z))⁻¹)
    (by
      filter_upwards with z
      simp [U, transpose_nonsing_inv, Matrix.mul_assoc]) ht hj
  exact energy_integral (B := fun z => normal A (W z))
    (Filter.Eventually.of_forall fun z => normal_symm _ _) (hinv.mono fun _ hz => normal_proj hz)
    hm (rho_nonneg _) hrm hw hw1 hx hi hM he hJ my hdiv

end NormalMatrix

/-! Uniform replacement. First separate the two sources of error. In the
following sums b i denotes the value of the i-th test at the sampled point. -/

def tested (w l b : ι → ℝ) := ∑ i, w i * l i ^ 2 * b i
def frozen (w ρ b : ι → ℝ) := 9 / 4 * ∑ i, ρ i ^ 2 * (w i * b i)

theorem tested_le {b : ι → ℝ} {K : ℝ} (hw : ∀ i, 0 ≤ w i)
    (hb : ∀ i, |b i| ≤ K) (l : ι → ℝ) : |tested w l b| ≤ K * sqW w l := by
  unfold sqW
  rw [Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
  intro i _
  have hn := mul_nonneg (hw i) (sq_nonneg (l i))
  rw [abs_mul, abs_of_nonneg hn, mul_comm]
  exact mul_le_mul_of_nonneg_right (hb i) hn

private theorem test_scalar {a b c d K : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1)
    (hb : |b| ≤ K) (r : ℝ) :
    |2 * r * (a * c ^ 2 * b - 9 / 4 * (d ^ 2 * (a * b)))| ≤
      r ^ 2 * (a * (c - 3 / 2 * d) ^ 2) +
      K ^ 2 * (2 * (a * c ^ 2) + 9 / 2 * d ^ 2) := by
  have hb2 : b ^ 2 ≤ K ^ 2 := by nlinarith [sq_abs b, abs_nonneg b]
  have hab := mul_le_mul_of_nonneg_right hb2
    (mul_nonneg ha (sq_nonneg (c + 3/2 * d)))
  have had := mul_le_of_le_one_left (sq_nonneg d) ha'
  have he : a * (c + 3/2 * d) ^ 2 ≤ 2 * (a * c ^ 2) + 9/2 * d ^ 2 := by
    linarith only [had, mul_nonneg ha (sq_nonneg (c - 3/2 * d))]
  have h := hab.trans (mul_le_mul_of_nonneg_left he (sq_nonneg K))
  rw [abs_le]
  constructor
  · linarith only [h, mul_nonneg ha (sq_nonneg
      (r * (c - 3/2 * d) + b * (c + 3/2 * d)))]
  · linarith only [h, mul_nonneg ha (sq_nonneg
      (r * (c - 3/2 * d) - b * (c + 3/2 * d)))]

theorem replacement_young {b : ι → ℝ} {K : ℝ} (hw : ∀ i, 0 ≤ w i)
    (hw1 : ∀ i, w i ≤ 1) (hb : ∀ i, |b i| ≤ K) (l ρ : ι → ℝ) (r : ℝ) :
    |2 * r * (tested w l b - frozen w ρ b)| ≤
      r ^ 2 * error w l ρ + K ^ 2 * (2 * sqW w l + 9 / 2 * delta ρ) := by
  unfold tested frozen error sqW delta
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ =>
    test_scalar (hw i) (hw1 i) (hb i) r)

/-- A version of integrated Cauchy–Schwarz useful for sums inside a single
expectation. A single scalar parameter suffices, including in degenerate cases. -/
theorem integral_sq_of_young {f g h : Ω → ℝ} (hg : Integrable g μ) (hh : Integrable h μ)
    (hy : ∀ r : ℝ, ∀ᵐ z ∂μ, |2 * r * f z| ≤ r ^ 2 * g z + h z) :
    (∫ z, f z ∂μ) ^ 2 ≤ (∫ z, g z ∂μ) * ∫ z, h z ∂μ := by
  have H : ∀ r : ℝ, 0 ≤ (∫ z, g z ∂μ) * (r * r) +
      (-2 * ∫ z, f z ∂μ) * r + ∫ z, h z ∂μ := by
    intro r
    have hr := norm_integral_le_of_norm_le (f := fun z => 2 * r * f z)
      ((hg.const_mul (r ^ 2)).add hh) (by
        filter_upwards [hy r] with z hz
        rw [Real.norm_eq_abs]
        exact hz)
    simp only [Pi.add_apply, Real.norm_eq_abs] at hr
    rw [integral_add (hg.const_mul (r ^ 2)) hh, integral_const_mul, integral_const_mul] at hr
    linarith only [(le_abs_self _).trans hr]
  have hd := discrim_le_zero H
  unfold discrim at hd
  linarith only [hd]

theorem square_replacement [IsProbabilityMeasure μ]
    {W L b : Ω → ι → ℝ} {K M J : ℝ}
    (hK : 0 ≤ K) (hm : 0 ≤ m)
    (hw : ∀ᵐ z ∂μ, ∀ i, 0 ≤ W z i) (hw1 : ∀ᵐ z ∂μ, ∀ i, W z i ≤ 1)
    (hb : ∀ᵐ z ∂μ, ∀ i, |b z i| ≤ K)
    (hi : Integrable (fun z => sqW (W z) (L z)) μ)
    (hM : (∫ z, sqW (W z) (L z) ∂μ) ≤ M * delta ρ)
    (he : Integrable (fun z => error (W z) (L z) ρ) μ)
    (hJ : (∫ z, error (W z) (L z) ρ ∂μ) ≤ J * m * delta ρ) :
    |∫ z, tested (W z) (L z) (b z) - frozen (W z) ρ (b z) ∂μ| ≤
      K * Real.sqrt (J * (2 * M + 9/2)) * (Real.sqrt m * delta ρ) := by
  have h := integral_sq_of_young
    (f := fun z => tested (W z) (L z) (b z) - frozen (W z) ρ (b z))
    he (((hi.const_mul 2).add (integrable_const (9/2 * delta ρ))).const_mul (K ^ 2))
    (by
      intro r
      filter_upwards [hw, hw1, hb] with z hwz hw1z hbz
      exact replacement_young hwz hw1z hbz (L z) ρ r)
  simp only [Pi.add_apply, integral_const_mul, integral_add (hi.const_mul 2) (integrable_const _),
    integral_const, probReal_univ, one_smul] at h
  have hd := delta_nonneg ρ
  have hm0 : 0 ≤ ∫ z, sqW (W z) (L z) ∂μ :=
    integral_nonneg_of_ae (hw.mono fun z hz => sqW_nonneg hz (L z))
  have he0 : 0 ≤ J * m * delta ρ :=
    le_trans (integral_nonneg_of_ae (hw.mono fun _ hz => sqW_nonneg hz _)) hJ
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs]
  refine h.trans ?_
  calc
    _ ≤ (J * m * delta ρ) * (K ^ 2 * (2 * (M * delta ρ) + 9 / 2 * delta ρ)) := by
      apply mul_le_mul hJ _ (by positivity) he0
      gcongr
    _ = (K * (Real.sqrt m * delta ρ)) ^ 2 * (J * (2 * M + 9/2)) := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hm]
      ring
    _ ≤ _ := by
      rw [mul_right_comm K (Real.sqrt _), mul_pow (K * _)]
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      rcases le_total 0 (J * (2 * M + 9/2)) with hp | hp
      · exact (Real.sq_sqrt hp).ge
      · exact hp.trans (sq_nonneg _)

section Marginals
variable [DecidableEq ι]

theorem frobenius_diagonal_sq (u : ι → ℝ) :
    ‖diagonal u‖ ^ 2 = delta u := by
  rw [frobenius_sq, diagonal_transpose, diagonal_mul_diagonal]
  simp [trace, delta, sq]

theorem frobenius_weights (hm : 0 ≤ m) (hr : ∀ i, 0 ≤ ρ i)
    (hrm : ∀ i, ρ i ≤ m) :
    ‖diagonal (fun i => ρ i ^ 2)‖ ≤ m * Real.sqrt (delta ρ) := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [frobenius_diagonal_sq, mul_pow, Real.sq_sqrt (delta_nonneg _)]
  unfold delta
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [sq (ρ i ^ 2)]
  exact mul_le_mul_of_nonneg_right (by nlinarith [hr i, hrm i]) (sq_nonneg _)

theorem marginal_trace_bound (hm : 0 ≤ m) (hr : ∀ i, 0 ≤ ρ i)
    (hrm : ∀ i, ρ i ≤ m) (D : ι → ℝ) :
    |∑ i, ρ i ^ 2 * D i| ≤ m * Real.sqrt (delta ρ) * ‖diagonal D‖ := by
  have h := (norm_trace_mul_le_frobenius_norm
    (diagonal fun i => ρ i ^ 2) (diagonal D)).trans
    (mul_le_mul_of_nonneg_right (frobenius_weights hm hr hrm) (norm_nonneg _))
  simpa [diagonal_mul_diagonal, trace, Real.norm_eq_abs] using h

theorem marginal_error {u a D : ι → ℝ} {Q K : ℝ}
    (hm : 0 ≤ m) (hr : ∀ i, 0 ≤ ρ i) (hrm : ∀ i, ρ i ≤ m)
    (hK : 0 ≤ K) (hQ : ‖diagonal D‖ ≤ Q * Real.sqrt (delta ρ))
    (htv : ∀ i, |u i - a i| ≤ 2 * K * D i) :
    |9 / 4 * ∑ i, ρ i ^ 2 * u i - 9 / 4 * ∑ i, ρ i ^ 2 * a i| ≤
      9 / 2 * K * Q * (m * delta ρ) := by
  have hsum : ∑ i, ρ i ^ 2 * D i ≤ m * Q * delta ρ := by
    refine (le_abs_self _).trans ((marginal_trace_bound hm hr hrm D).trans ?_)
    refine (mul_le_mul_of_nonneg_left hQ (by positivity : 0 ≤ m * Real.sqrt (delta ρ))).trans_eq ?_
    rw [mul_mul_mul_comm, ← sq, Real.sq_sqrt (delta_nonneg _)]
  rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 9/4)]
  calc
    _ ≤ 9 / 4 * (2 * K * ∑ i, ρ i ^ 2 * D i) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      rw [Finset.mul_sum]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
      intro i _
      rw [← mul_sub, abs_mul, abs_of_nonneg (sq_nonneg (ρ i)), mul_left_comm (2 * K)]
      exact mul_le_mul_of_nonneg_left (htv i) (sq_nonneg _)
    _ ≤ 9 / 4 * (2 * K * (m * Q * delta ρ)) := by gcongr
    _ = _ := by ring

/-- Equation (uniformreplace). For b z i = bᵢ(Xᵢ(z)), use for a i the
uniform mean of w bᵢ. The only marginal input is the scalar estimate htv. -/
theorem uniform_replacement [IsProbabilityMeasure μ]
    {W L b : Ω → ι → ℝ} {D a : ι → ℝ} {K M J Q : ℝ}
    (hK : 0 ≤ K) (hm : 0 ≤ m) (hm1 : m ≤ 1)
    (hr : ∀ i, 0 ≤ ρ i) (hrm : ∀ i, ρ i ≤ m)
    (mw : Measurable W) (ml : Measurable L) (mb : Measurable b)
    (hw : ∀ᵐ z ∂μ, ∀ i, 0 ≤ W z i) (hw1 : ∀ᵐ z ∂μ, ∀ i, W z i ≤ 1)
    (hb : ∀ᵐ z ∂μ, ∀ i, |b z i| ≤ K)
    (hi : Integrable (fun z => sqW (W z) (L z)) μ)
    (hM : (∫ z, sqW (W z) (L z) ∂μ) ≤ M * delta ρ)
    (he : Integrable (fun z => error (W z) (L z) ρ) μ)
    (hJ : (∫ z, error (W z) (L z) ρ ∂μ) ≤ J * m * delta ρ)
    (hq : 0 ≤ Q) (hQ : ‖diagonal D‖ ≤ Q * Real.sqrt (delta ρ))
    (htv : ∀ i, |(∫ z, W z i * b z i ∂μ) - a i| ≤ 2 * K * D i) :
    |(∫ z, tested (W z) (L z) (b z) ∂μ) - 9 / 4 * ∑ i, ρ i ^ 2 * a i| ≤
      K * (Real.sqrt (J * (2 * M + 9/2)) + 9 / 2 * Q) * (Real.sqrt m * delta ρ) := by
  have ht : Integrable (fun z => tested (W z) (L z) (b z)) μ := by
    refine (hi.const_mul K).mono' (Measurable.aestronglyMeasurable ?_) ?_
    · unfold tested
      fun_prop
    · filter_upwards [hw, hb] with z hz hbz
      rw [Real.norm_eq_abs]
      exact tested_le hz hbz _
  have hi' (i : ι) : Integrable (fun z => W z i * b z i) μ := by
    refine (integrable_const K).mono' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
    filter_upwards [hw, hw1, hb] with z hz hz' hbz
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hz i)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hz' i)).trans (hbz i)
  have hi'' (i : ι) (_ : i ∈ Finset.univ) :
      Integrable (fun z => ρ i ^ 2 * (W z i * b z i)) μ := (hi' i).const_mul _
  have hf : Integrable (fun z => frozen (W z) ρ (b z)) μ :=
    (integrable_finsetSum _ hi'').const_mul _
  have h := square_replacement hK hm hw hw1 hb hi hM he hJ
  rw [integral_sub ht hf] at h
  unfold frozen at h
  rw [integral_const_mul, integral_finsetSum _ hi''] at h
  simp only [integral_const_mul] at h
  have h2 := marginal_error (u := fun i => ∫ z, W z i * b z i ∂μ) hm hr hrm hK hQ htv
  refine (abs_sub_le _ _ _).trans ((add_le_add h h2).trans ?_)
  have hs : m ≤ Real.sqrt m := by
    apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
    rw [Real.sq_sqrt hm]
    nlinarith
  have hd := delta_nonneg ρ
  linarith only [mul_le_mul_of_nonneg_right hs (show 0 ≤ K * Q * delta ρ by positivity)]

end Marginals

section Mixtures

/-- Uniform probability on [-d,d], used only with d positive. -/
def symMean (d : ℝ) (f : ℝ → ℝ) := (∫ t in -d..d, f t) / (2 * d)

theorem symMean_measurable {f : ℝ → ℝ} (hf : Measurable f) :
    Measurable (fun d => symMean d f) := by
  have H (a b : ℝ → ℝ) (ha : Measurable a) (hb : Measurable b) :
      Measurable (fun d => ∫ t in Set.Ioc (a d) (b d), f t) := by
    simp_rw [← integral_indicator measurableSet_Ioc]
    apply StronglyMeasurable.measurable
    apply StronglyMeasurable.integral_prod_right
    change StronglyMeasurable
      (({p : ℝ × ℝ | a p.1 < p.2} ∩ {p : ℝ × ℝ | p.2 ≤ b p.1}).indicator
        (fun p => f p.2))
    exact ((hf.comp measurable_snd).indicator
      ((measurableSet_lt (ha.comp measurable_fst) measurable_snd).inter
        (measurableSet_le measurable_snd (hb.comp measurable_fst)))).stronglyMeasurable
  unfold symMean intervalIntegral
  exact ((H (fun d => -d) id (by fun_prop) measurable_id).sub
    (H id (fun d => -d) measurable_id (by fun_prop))).div (by fun_prop)

theorem symMean_second {d : ℝ} (hd : 0 < d) :
    symMean d (fun t => t ^ 2) = d ^ 2 / 3 := by
  unfold symMean
  rw [integral_pow]
  norm_num
  field_simp
  ring

variable {f : ℝ → ℝ} {d K : ℝ}

private theorem inner_interval_bound (hf : ∀ t, |t| ≤ 1 → |f t| ≤ K)
    {a b : ℝ} (ha : -1 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    |∫ t in a..b, f t| ≤ K * (b - a) := by
  have hh := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := a) (b := b) (f := f) (C := K) (by
      intro t ht
      rw [Set.uIoc_of_le hab] at ht
      rw [Real.norm_eq_abs]
      exact hf t (abs_le.mpr ⟨ha.trans ht.1.le, ht.2.trans hb⟩))
  rwa [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hab)] at hh

theorem symMean_bound (hf : ∀ t, |t| ≤ 1 → |f t| ≤ K)
    (hd : 0 < d) (hd' : d ≤ 1) : |symMean d f| ≤ K := by
  rw [symMean, abs_div, abs_of_pos (by positivity : 0 < 2 * d), div_le_iff₀ (by positivity)]
  exact (inner_interval_bound hf (by linarith : -1 ≤ -d) (by linarith) hd').trans_eq (by ring)

/-- Total variation comparison tested on one bounded function. -/
theorem symMean_difference (hf : ∀ t, |t| ≤ 1 → |f t| ≤ K)
    (hi : IntervalIntegrable f volume (-1) 1) (hd : 0 < d) (hd' : d ≤ 1) :
    |symMean d f - symMean 1 f| ≤ 2 * K * (1 - d ^ 2) := by
  have H {a b : ℝ} (ha : -1 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
      IntervalIntegrable f volume a b := by
    apply hi.mono_set
    rw [Set.uIcc_of_le hab, Set.uIcc_of_le (by norm_num : (-1:ℝ) ≤ 1)]
    exact Set.Icc_subset_Icc ha hb
  have hl := H (le_refl _) (by linarith : -1 ≤ -d) (by linarith)
  have hm := H (by linarith : -1 ≤ -d) (by linarith) hd'
  have hr := H (by linarith : -1 ≤ d) hd' le_rfl
  have he : symMean d f - symMean 1 f = (1 - d) * symMean d f -
      ((∫ t in (-1 : ℝ)..-d, f t) + (∫ t in d..1, f t)) / 2 := by
    unfold symMean
    rw [← intervalIntegral.integral_add_adjacent_intervals (hl.trans hm) hr,
      ← intervalIntegral.integral_add_adjacent_intervals hl hm]
    field_simp
    ring
  have hK := (abs_nonneg _).trans (symMean_bound hf hd hd')
  have h₁ := inner_interval_bound hf (le_refl _) (by linarith : -1 ≤ -d) (by linarith)
  have h₂ := inner_interval_bound hf (by linarith : -1 ≤ d) hd' le_rfl
  have h₃ := mul_le_mul_of_nonneg_left (symMean_bound hf hd hd') (sub_nonneg.mpr hd')
  rw [he]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hd'), abs_div,
    abs_of_pos (by norm_num : (0:ℝ) < 2)]
  have h₄ := (abs_add_le _ _).trans (add_le_add h₁ h₂)
  linarith only [h₃, h₄, mul_nonneg hK (mul_nonneg hd.le (sub_nonneg.mpr hd'))]

/-- Scalar input to uniform_replacement for a marginal represented as a
mixture. Only the mixture identities for this test and for t² are used. -/
theorem marginal_of_mixture {ν : Measure ℝ} [IsProbabilityMeasure ν] {u s : ℝ}
    (hd : ∀ᵐ d ∂ν, d ∈ Set.Ioc (0:ℝ) 1)
    (mf : Measurable f) (hf : ∀ t, |t| ≤ 1 → |f t| ≤ K)
    (hi : IntervalIntegrable f volume (-1) 1)
    (hu : u = ∫ d, symMean d f ∂ν)
    (hs : s = ∫ d, symMean d (fun t => t ^ 2) ∂ν) :
    |u - symMean 1 f| ≤ 2 * K * (1 - 3 * s) := by
  have hf' : Integrable (fun d => symMean d f) ν := by
    refine (integrable_const K).mono' (symMean_measurable mf).aestronglyMeasurable ?_
    filter_upwards [hd] with d hz
    rw [Real.norm_eq_abs]
    exact symMean_bound hf hz.1 hz.2
  have hi' : Integrable (fun d => d ^ 2) ν := by
    refine (integrable_const (1:ℝ)).mono' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
    filter_upwards [hd] with d hz
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg d)]
    nlinarith [hz.1, hz.2]
  have hs' : 3 * s = ∫ d, d ^ 2 ∂ν := by
    rw [hs, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [hd] with d hz
    rw [symMean_second hz.1]
    ring
  have h := norm_integral_le_of_norm_le (f := fun d => symMean d f - symMean 1 f)
    (((integrable_const (1:ℝ)).sub hi').const_mul (2 * K)) (by
      filter_upwards [hd] with d hz
      rw [Real.norm_eq_abs]
      exact symMean_difference hf hi hz.1 hz.2)
  rw [hu, hs']
  simp only [Real.norm_eq_abs, Pi.sub_apply, integral_sub hf' (integrable_const _),
    integral_const_mul, integral_sub (integrable_const _) hi', integral_const,
    probReal_univ, one_smul] at h
  exact h

end Mixtures

/-! The quadratic estimate (polycoordinate). -/

section Schur

variable {B F : Matrix ι ι ℝ} {u v : ι → ℝ}

theorem quadratic_nonneg (hF : F.PosSemidef) (u : ι → ℝ) :
    0 ≤ u ⬝ᵥ (F *ᵥ u) := by simpa using hF.dotProduct_mulVec_nonneg u

theorem quadratic_symm (hF : F.PosSemidef) (u v : ι → ℝ) :
    u ⬝ᵥ (F *ᵥ v) = v ⬝ᵥ (F *ᵥ u) := by
  have hs : Fᵀ = F := by
    rw [← conjTranspose_eq_transpose_of_trivial]
    exact hF.isHermitian
  rw [dotProduct_mulVec, ← mulVec_transpose, hs, dotProduct_comm]

theorem quadratic_young (hF : F.PosSemidef) (u v : ι → ℝ) :
    2 * |u ⬝ᵥ (F *ᵥ v)| ≤ u ⬝ᵥ (F *ᵥ u) + v ⬝ᵥ (F *ᵥ v) := by
  have h1 := quadratic_nonneg hF (u - v)
  have h2 := quadratic_nonneg hF (u + v)
  simp only [mulVec_sub, sub_dotProduct, dotProduct_sub, mulVec_add, add_dotProduct,
    dotProduct_add, quadratic_symm hF v u] at h1 h2
  rw [← abs_of_pos (by norm_num : (0:ℝ) < 2), ← abs_mul, abs_le]
  constructor <;> linarith

variable [DecidableEq ι]

omit [Fintype ι] in
theorem schur_diagonal (hB : (1 - B).PosSemidef) (hF : F.PosSemidef) :
    (diagonal F.diag - B ⊙ F).PosSemidef := by
  have he : diagonal F.diag - B ⊙ F = (1 - B) ⊙ F := by
    rw [← Matrix.one_hadamard]
    ext i j
    simp [Matrix.hadamard_apply, sub_mul]
  rw [he]
  exact hB.hadamard hF

theorem schur_quadratic (hB : (1 - B).PosSemidef) (hF : F.PosSemidef)
    (hu : ∀ i, |u i| ≤ 1) : u ⬝ᵥ ((B ⊙ F) *ᵥ u) ≤ F.trace := by
  have h := quadratic_nonneg (schur_diagonal hB hF) u
  rw [sub_mulVec, dotProduct_sub, sub_nonneg, diagonal_action] at h
  refine h.trans (Finset.sum_le_sum ?_)
  intro i _
  rw [Pi.mul_apply, mul_left_comm, ← sq]
  exact mul_le_of_le_one_right hF.diag_nonneg
    (by nlinarith [hu i, abs_nonneg (u i), sq_abs (u i)])

theorem schur_bound (hB : B.PosSemidef) (hB' : (1 - B).PosSemidef)
    (hF : F.PosSemidef) (hu : ∀ i, |u i| ≤ 1) (hv : ∀ i, |v i| ≤ 1) :
    |∑ i, ∑ j, B i j * F i j * u i * v j| ≤ F.trace := by
  have he : (∑ i, ∑ j, B i j * F i j * u i * v j) = u ⬝ᵥ ((B ⊙ F) *ᵥ v) := by
    simp only [mulVec, dotProduct, Finset.mul_sum, hadamard_apply]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [he]
  linarith only [quadratic_young (hB.hadamard hF) u v,
    schur_quadratic hB' hF hu, schur_quadratic hB' hF hv]

end Schur

section Operator
open scoped Matrix.Norms.L2Operator MatrixOrder
variable [DecidableEq ι]

/-- Operator norm on Euclidean space. -/
def opNorm (F : Matrix ι ι ℝ) : ℝ := ‖F‖

theorem opNorm_nonneg (F : Matrix ι ι ℝ) : 0 ≤ opNorm F := by
  rw [opNorm, Matrix.l2_opNorm_def]
  exact norm_nonneg _

theorem delta_mulVec_le (F : Matrix ι ι ℝ) (v : ι → ℝ) :
    delta (F *ᵥ v) ≤ (opNorm F) ^ 2 * delta v := by
  have h := pow_le_pow_left₀ (norm_nonneg _) (Matrix.l2_opNorm_mulVec F v) 2
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq] at h
  simpa only [Real.norm_eq_abs, sq_abs, PiLp.toLp_apply, delta, opNorm] using h

theorem psd_mulVec_le {F : Matrix ι ι ℝ}
    (hF : F.PosSemidef) (v : ι → ℝ) :
    delta (F *ᵥ v) ≤ opNorm F * (v ⬝ᵥ (F *ᵥ v)) := by
  let C := CFC.sqrt F
  have hs : Cᴴ = C := (CFC.sqrt_nonneg F).posSemidef.isHermitian
  have hc : C * C = F := CFC.sqrt_mul_sqrt_self F hF.nonneg
  have hn : opNorm F = opNorm C ^ 2 := by
    unfold opNorm
    have eq := Matrix.l2_opNorm_conjTranspose_mul_self C
    rw [hs, hc] at eq
    exact eq.trans (sq _).symm
  have hd : delta (C *ᵥ v) = v ⬝ᵥ (F *ᵥ v) := by
    rw [← hc, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose,
      ← conjTranspose_eq_transpose_of_trivial, hs]
    simp [delta, dotProduct, sq]
  have h := delta_mulVec_le C (C *ᵥ v)
  rw [hd, ← hn, mulVec_mulVec, hc] at h
  exact h

end Operator

section Tangent

variable [DecidableEq ι]

def tangent (w : ι → ℝ) (P : Matrix ι ι ℝ) :=
  diagonal w - diagonal w * P * diagonal w

theorem tangent_action (w : ι → ℝ) (P : Matrix ι ι ℝ) (v : ι → ℝ) :
    tangent w P *ᵥ v = w * (v - proj w P v) := by
  rw [tangent, sub_mulVec, Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec,
    diagonal_action, diagonal_action, mul_sub]
  rfl

theorem tangent_symm (w : ι → ℝ) (hs : Pᵀ = P) : (tangent w P)ᵀ = tangent w P := by
  simp [tangent, hs, Matrix.mul_assoc]

theorem tangent_quad (hs : Pᵀ = P) (hp : P * diagonal w * P = P) (v : ι → ℝ) :
    v ⬝ᵥ (tangent w P *ᵥ v) = sqW w v - energy w P v := by
  rw [tangent_action, energy_eq hs hp]
  unfold sqW dotW dotProduct
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.mul_apply, Pi.sub_apply]
  ring

theorem tangent_psd (hs : Pᵀ = P) (hp : P * diagonal w * P = P)
    (hw : ∀ i, 0 ≤ w i) : (tangent w P).PosSemidef := by
  apply PosSemidef.of_dotProduct_mulVec_nonneg
  · rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial, tangent_symm w hs]
  intro v
  simpa only [star_trivial, tangent_quad hs hp] using
    (show 0 ≤ v ⬝ᵥ (tangent w P *ᵥ v) by
      rw [tangent_quad hs hp]
      exact sub_nonneg.mpr (energy_le hs hp hw v))

theorem tangent_le_one (hs : Pᵀ = P) (hp : P * diagonal w * P = P)
    (hw : ∀ i, 0 ≤ w i) (hw1 : ∀ i, w i ≤ 1) :
    (1 - tangent w P).PosSemidef := by
  apply PosSemidef.of_dotProduct_mulVec_nonneg
  · simp [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial, tangent_symm w hs]
  intro v
  have he : 0 ≤ energy w P v := sqW_nonneg hw _
  have hd : v ⬝ᵥ v = delta v := by simp [delta, dotProduct, sq]
  simp only [star_trivial, sub_mulVec, one_mulVec, dotProduct_sub, tangent_quad hs hp, hd]
  linarith only [sqW_le_delta hw1 v, he]

theorem tangent_sq_le (hs : Pᵀ = P) (hp : P * diagonal w * P = P)
    (hw : ∀ i, 0 ≤ w i) (hw1 : ∀ i, w i ≤ 1) (v : ι → ℝ) :
    delta (tangent w P *ᵥ v) ≤ sqW w v := by
  rw [tangent_action]
  calc
    _ ≤ sqW w (v - proj w P v) := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [Pi.mul_apply, mul_pow]
      exact mul_le_mul_of_nonneg_right (by nlinarith [hw i, hw1 i]) (sq_nonneg _)
    _ ≤ _ := by
      rw [sqW_sub, ← energy_eq hs hp]
      unfold energy
      linarith only [sqW_nonneg hw (proj w P v)]

/-- Coefficient of Fz in the two error terms of the polynomial-coordinate test.
du is the derivative of u, with |w du| ≤ 3. -/
def correction (w x u du : ι → ℝ) (P : Matrix ι ι ℝ) (i : ι) :=
  w i * P i i * (w i * du i) - 2 * (tangent w P *ᵥ (P.diag * x)) i * u i

theorem correction_le {u du : ι → ℝ}
    (hs : Pᵀ = P) (hp : P * diagonal w * P = P)
    (hw : ∀ i, 0 ≤ w i) (hw1 : ∀ i, w i ≤ 1) (hx : ∀ i, |x i| ≤ 1)
    (hu : ∀ i, |u i| ≤ 1) (hdu : ∀ i, |w i * du i| ≤ 3) :
    delta (correction w x u du P) ≤ 25 * sqW w P.diag := by
  let r := tangent w P *ᵥ (P.diag * x)
  have hr : delta r ≤ sqW w P.diag :=
    (tangent_sq_le hs hp hw hw1 _).trans (sqW_product_le hw hx _)
  calc
    _ ≤ 15 * sqW w P.diag + 10 * delta r := by
      unfold delta sqW
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      have ha : (w i * P i i * (w i * du i)) ^ 2 ≤ 9 * (w i * P i i ^ 2) := by
        rw [mul_pow, mul_pow]
        have h1 : (w i * du i) ^ 2 ≤ 9 := by
          nlinarith [hdu i, abs_nonneg (w i * du i), sq_abs (w i * du i)]
        have h2 : w i ^ 2 ≤ w i := by nlinarith [hw i, hw1 i]
        rw [mul_comm 9]
        have hw0 := hw i
        gcongr
      have hb : (r i * u i) ^ 2 ≤ r i ^ 2 := by
        rw [mul_pow]
        exact mul_le_of_le_one_right (sq_nonneg _)
          (by nlinarith [hu i, abs_nonneg (u i), sq_abs (u i)])
      change (w i * P i i * (w i * du i) - 2 * r i * u i) ^ 2 ≤
        15 * (w i * P i i ^ 2) + 10 * r i ^ 2
      linarith only [ha, hb, sq_nonneg (w i * P i i * (w i * du i) + 3 * r i * u i)]
    _ ≤ _ := by linarith only [hr]

end Tangent

section PolynomialCoordinate

variable [DecidableEq ι] {F : Matrix ι ι ℝ}

theorem quadratic_le_opNorm (hF : F.PosSemidef) (v : ι → ℝ) :
    v ⬝ᵥ (F *ᵥ v) ≤ opNorm F * delta v := by
  have hc : (v ⬝ᵥ (F *ᵥ v)) ^ 2 ≤ delta v * delta (F *ᵥ v) :=
    Finset.sum_mul_sq_le_sq_mul_sq _ v (F *ᵥ v)
  have hb := hc.trans (mul_le_mul_of_nonneg_left (psd_mulVec_le hF v) (delta_nonneg v))
  by_cases h : 0 < v ⬝ᵥ (F *ᵥ v)
  · apply le_of_mul_le_mul_right _ h
    linarith only [hb]
  · exact (not_lt.mp h).trans (mul_nonneg (opNorm_nonneg _) (delta_nonneg _))

/-- Pointwise expression in the divergence formula, for the field with
components uᵢ(Fz)ᵢ. Here du and dz are scalar derivatives at each coordinate. -/
def polyDiv (w x u du z dz : ι → ℝ) (P F : Matrix ι ι ℝ) :=
  let B := tangent w P
  (∑ i, (B i i * du i - 2 * x i * u i + 2 * (B *ᵥ (P.diag * x)) i * u i) *
    (F *ᵥ z) i) + ∑ i, ∑ j, B i j * F i j * u i * dz j

theorem polyDiv_eq {u du z : ι → ℝ}
    (hz : ∀ i, w i * du i - 2 * x i * u i = z i) (dz : ι → ℝ)
    (P F : Matrix ι ι ℝ) :
    polyDiv w x u du z dz P F =
      z ⬝ᵥ (F *ᵥ z) - correction w x u du P ⬝ᵥ (F *ᵥ z) +
      ∑ i, ∑ j, tangent w P i j * F i j * u i * dz j := by
  unfold polyDiv
  dsimp only
  congr 1
  unfold dotProduct
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hb : tangent w P i i = w i - w i * P i i * w i := by
    simp [tangent, mul_diagonal, diagonal_mul]
  rw [hb, correction]
  linear_combination (F *ᵥ z) i * hz i

theorem polyDiv_bound {u du z dz : ι → ℝ}
    (hF : F.PosSemidef) (hs : Pᵀ = P) (hp : P * diagonal w * P = P)
    (hw : ∀ i, 0 ≤ w i) (hw1 : ∀ i, w i ≤ 1) (hx : ∀ i, |x i| ≤ 1)
    (hz : ∀ i, w i * du i - 2 * x i * u i = z i)
    (hu : ∀ i, |u i| ≤ 1) (hdu : ∀ i, |w i * du i| ≤ 3) (hdz : ∀ i, |dz i| ≤ 1) :
    z ⬝ᵥ (F *ᵥ z) ≤ 2 * polyDiv w x u du z dz P F +
      25 * opNorm F * sqW w P.diag + 2 * F.trace := by
  have hc := (quadratic_le_opNorm hF (correction w x u du P)).trans
    (mul_le_mul_of_nonneg_left (correction_le hs hp hw hw1 hx hu hdu) (opNorm_nonneg F))
  have he := quadratic_young hF (correction w x u du P) z
  have ht := schur_bound (tangent_psd hs hp hw) (tangent_le_one hs hp hw hw1) hF hu hdz
  rw [polyDiv_eq hz]
  linarith only [hc, he, le_abs_self (correction w x u du P ⬝ᵥ (F *ᵥ z)), (abs_le.mp ht).1]

/-- Integrated estimate for (polycoordinate). The field enters only
through its scalar divergence and the coordinate primitive relations. -/
theorem polycoordinate [IsProbabilityMeasure μ]
    {W X V dV Z dZ : Ω → ι → ℝ} {A : Ω → Matrix ι ι ℝ} {M : ℝ}
    (hF : F.PosSemidef)
    (hs : ∀ᵐ t ∂μ, (A t)ᵀ = A t)
    (hp : ∀ᵐ t ∂μ, A t * diagonal (W t) * A t = A t)
    (hw : ∀ᵐ t ∂μ, ∀ i, 0 ≤ W t i) (hw1 : ∀ᵐ t ∂μ, ∀ i, W t i ≤ 1)
    (hx : ∀ᵐ t ∂μ, ∀ i, |X t i| ≤ 1)
    (hz : ∀ᵐ t ∂μ, ∀ i, W t i * dV t i - 2 * X t i * V t i = Z t i)
    (hu : ∀ᵐ t ∂μ, ∀ i, |V t i| ≤ 1)
    (hdu : ∀ᵐ t ∂μ, ∀ i, |W t i * dV t i| ≤ 3)
    (hdz : ∀ᵐ t ∂μ, ∀ i, |dZ t i| ≤ 1)
    (hi : Integrable (fun t => sqW (W t) (A t).diag) μ)
    (hM : (∫ t, sqW (W t) (A t).diag ∂μ) ≤ M * delta ρ)
    (hid : Integrable (fun t => polyDiv (W t) (X t) (V t) (dV t) (Z t) (dZ t) (A t) F) μ)
    (hdiv : (∫ t, polyDiv (W t) (X t) (V t) (dV t) (Z t) (dZ t) (A t) F ∂μ) = 0) :
    (∫ t, Z t ⬝ᵥ (F *ᵥ Z t) ∂μ) ≤ 2 * F.trace + 25 * M * delta ρ * opNorm F := by
  have h := integral_mono_of_nonneg (f := fun t => Z t ⬝ᵥ (F *ᵥ Z t))
    (Filter.Eventually.of_forall fun _ => quadratic_nonneg hF _)
    (((hid.const_mul 2).add (hi.const_mul (25 * opNorm F))).add (integrable_const (2 * F.trace)))
    (by
      filter_upwards [hs, hp, hw, hw1, hx, hz, hu, hdu, hdz] with t s p w₀ w₁ x' z' u' du' dz'
      exact polyDiv_bound hF s p w₀ w₁ x' z' u' du' dz')
  simp only [Pi.add_apply] at h
  have hi' : Integrable (fun t => 2 * polyDiv (W t) (X t) (V t) (dV t) (Z t) (dZ t) (A t) F +
      25 * opNorm F * sqW (W t) (A t).diag) μ :=
    (hid.const_mul 2).add (hi.const_mul (25 * opNorm F))
  rw [integral_add hi' (integrable_const _)] at h
  rw [integral_add (hid.const_mul 2) (hi.const_mul (25 * opNorm F)), integral_const_mul,
    integral_const_mul, hdiv, integral_const, probReal_univ, one_smul] at h
  linarith only [h, mul_le_mul_of_nonneg_right hM (opNorm_nonneg F)]

end PolynomialCoordinate

section ReferenceDivergence

variable [DecidableEq ι]

/-- A diagonal identity for B diag(a) P. There is no inverse square root,
so vanishing weights are allowed. -/
theorem tangent_projection_diag (hw : ∀ i, 0 ≤ w i)
    (P : Matrix ι ι ℝ) (a : ι → ℝ) (i : ι) :
    (tangent w P * diagonal a * P) i i =
      ((1 - R w P) * diagonal a * R w P) i i := by
  rw [tangent, Matrix.sub_mul, Matrix.sub_mul, Matrix.sub_apply,
    Matrix.sub_mul, Matrix.one_mul, Matrix.sub_mul, Matrix.sub_apply,
    diagonal_mul_diagonal, diagonal_mul, diagonal_mul, R_diag hw]
  congr 1
  · ring
  conv_rhs => rw [Matrix.mul_apply]
  rw [Matrix.mul_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [R, rootW, mul_diagonal, diagonal_mul]
  calc
    _ = (Real.sqrt (w i)) ^ 2 * (Real.sqrt (w j)) ^ 2 * P i j * a j * P j i := by
      rw [Real.sq_sqrt (hw i), Real.sq_sqrt (hw j)]
      ring
    _ = _ := by ring

theorem tangent_pairing (hs : Pᵀ = P) (w u v : ι → ℝ) :
    (tangent w P *ᵥ u) ⬝ᵥ v = dotW w u v - dotW w u (proj w P v) := by
  rw [tangent_action, mul_sub, sub_dotProduct, proj_symm hs]
  rfl

/-- The formal coordinate derivative ∂ᵢ(wⱼρⱼyⱼ) after using
∂ᵢ yⱼ = Pⱼᵢ (2xᵢ yᵢ + (3wᵢ−2)ρᵢ). -/
def dReference (w x ρ y : ι → ℝ) (P : Matrix ι ι ℝ) (i j : ι) :=
  (if i = j then -2 * x i * ρ i * y i else 0) +
    (w j * ρ j) * P j i * (2 * x i * y i + (3 * w i - 2) * ρ i)

def referenceDiv (w x ρ : ι → ℝ) (P : Matrix ι ι ℝ) :=
  let y := proj w P (ρ * x)
  let v := (w * ρ) * y
  (-2) * (x ⬝ᵥ v) + 2 * ((tangent w P *ᵥ (P.diag * x)) ⬝ᵥ v) +
    ∑ i, ∑ j, tangent w P i j * dReference w x ρ y P i j

theorem contract_reference_row (hw : ∀ i, 0 ≤ w i)
    (x ρ y : ι → ℝ) (P : Matrix ι ι ℝ) (i : ι) :
    (∑ j, tangent w P i j * dReference w x ρ y P i j) =
      tangent w P i i * (-2 * x i * ρ i * y i) +
      lambdaZero w ρ P i i * (2 * x i * y i + (3 * w i - 2) * ρ i) := by
  unfold lambdaZero
  rw [← tangent_projection_diag hw P, Matrix.mul_apply,
    Finset.sum_mul]
  have h : tangent w P i i * (-2 * x i * ρ i * y i) =
      ∑ j, tangent w P i j * (if i = j then -2 * x i * ρ i * y i else 0) := by
    simp [mul_ite]
  rw [h, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [dReference, mul_diagonal, Pi.mul_apply]
  ring

theorem contract_reference (hw : ∀ i, 0 ≤ w i)
    (x ρ y : ι → ℝ) (P : Matrix ι ι ℝ) :
    (∑ i, ∑ j, tangent w P i j * dReference w x ρ y P i j) =
      -2 * (x ⬝ᵥ ((w * ρ) * y)) + 2 * dotW w (P.diag * x) ((w * ρ) * y) +
      diagTerm w x ρ y (lambdaZero w ρ P).diag := by
  unfold dotProduct dotW diagTerm
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [contract_reference_row hw]
  simp only [tangent, Matrix.sub_apply, diagonal_apply_eq, mul_diagonal,
    diagonal_mul, Pi.mul_apply, diag_apply]
  ring

/-- Removing the divergence term gives the weighted energy identity. -/
theorem referenceDiv_eq (hs : Pᵀ = P) (hp : P * diagonal w * P = P)
    (hw : ∀ i, 0 ≤ w i) (x ρ : ι → ℝ) :
    referenceDiv w x ρ P = referenceRhs w x ρ P - 4 * energy w P (ρ * x) := by
  have he : x ⬝ᵥ ((w * ρ) * proj w P (ρ * x)) = energy w P (ρ * x) := by
    rw [energy_eq hs hp]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Pi.mul_apply]
    ring
  unfold referenceDiv referenceRhs
  dsimp only
  rw [contract_reference hw, tangent_pairing hs, he]
  ring

end ReferenceDivergence

section Measurability
variable [DecidableEq ι] [DecidableEq κ] {W X : Ω → ι → ℝ}

/-- Measurability includes the singular locus. Mathlib's inverse there
is defined by the same adjugate formula. -/
theorem normal_entry_measurable (A : Matrix κ ι ℝ) (mw : Measurable W) (i j : ι) :
    Measurable (fun z => normal A (W z) i j) := by
  have hc : Continuous (fun a => U A a) := by
    unfold U
    fun_prop
  have ht (b c : κ) : Measurable (fun z => (U A (W z))⁻¹ b c) := by
    simp only [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul]
    exact (hc.matrix_det.measurable.comp mw).inv.mul
      ((hc.matrix_adjugate.matrix_elem b c).measurable.comp mw)
  change Measurable (fun z => ∑ b, (∑ c, A c i * (U A (W z))⁻¹ c b) * A b j)
  exact Finset.measurable_fun_sum _ fun b _ =>
    (Finset.measurable_fun_sum _ fun c _ => measurable_const.mul (ht c b)).mul measurable_const

theorem normal_diag_measurable (A : Matrix κ ι ℝ) (mw : Measurable W) :
    Measurable (fun z => (normal A (W z)).diag) :=
  Measurable.of_eval fun i => normal_entry_measurable A mw i i

theorem normal_error_measurable (A : Matrix κ ι ℝ) (mw : Measurable W) :
    Measurable (fun z => error (W z) (normal A (W z)).diag (rho A)) := by
  have hl := normal_diag_measurable A mw
  unfold error sqW
  exact Finset.measurable_fun_sum _ fun i _ =>
    ((measurable_pi_apply i).comp mw).mul
      ((((measurable_pi_apply i).comp hl).sub measurable_const).pow_const 2)

theorem normal_energy_measurable (A : Matrix κ ι ℝ) (ρ : ι → ℝ)
    (mw : Measurable W) (mx : Measurable X) :
    Measurable (fun z => energy (W z) (normal A (W z)) (ρ * X z)) := by
  have hb := normal_entry_measurable A mw
  unfold energy sqW proj mulVec dotProduct
  simp only [Pi.mul_apply]
  exact Finset.measurable_fun_sum _ fun i _ =>
    ((measurable_pi_apply i).comp mw).mul
      ((Finset.measurable_fun_sum _ fun j _ => (hb i j).mul
        (((measurable_pi_apply j).comp mw).mul
          (measurable_const.mul ((measurable_pi_apply j).comp mx)))).pow_const 2)

end Measurability


theorem referenceDiv_measurable [DecidableEq ι]
    {W X : Ω → ι → ℝ} {C : Ω → Matrix ι ι ℝ}
    (mw : Measurable W) (mx : Measurable X)
    (mc : ∀ i j, Measurable (fun z => C z i j)) (ρ : ι → ℝ) :
    Measurable (fun z => referenceDiv (W z) (X z) ρ (C z)) := by
  have hw (i : ι) : Measurable (fun z => W z i) := (measurable_pi_apply i).comp mw
  have hx (i : ι) : Measurable (fun z => X z i) := (measurable_pi_apply i).comp mx
  have hB (i j : ι) : Measurable (fun z => tangent (W z) (C z) i j) := by
    simp only [tangent, Matrix.sub_apply, mul_diagonal, diagonal_mul]
    apply Measurable.sub _ (((hw i).mul (mc i j)).mul (hw j))
    by_cases hij : i = j
    · subst j
      simp only [diagonal_apply_eq]
      exact hw i
    · simp only [diagonal_apply_ne _ hij]
      exact measurable_const
  let Y := fun z => proj (W z) (C z) (ρ * X z)
  have hy (i : ι) : Measurable (fun z => Y z i) :=
    Finset.measurable_fun_sum _ fun j _ => (mc i j).mul
      ((hw j).mul (measurable_const.mul (hx j)))
  have hv (i : ι) : Measurable (fun z => ((W z * ρ) * Y z) i) :=
    ((hw i).mul measurable_const).mul (hy i)
  have hr (i : ι) : Measurable (fun z => (tangent (W z) (C z) *ᵥ ((C z).diag * X z)) i) :=
    Finset.measurable_fun_sum _ fun j _ => (hB i j).mul ((mc j j).mul (hx j))
  have hd (i j : ι) :
      Measurable (fun z => dReference (W z) (X z) ρ (Y z) (C z) i j) := by
    unfold dReference
    apply Measurable.add
    · by_cases h : i = j
      · simp only [ite_eq_left h]
        exact (((measurable_const.mul (hx i)).mul measurable_const).mul (hy i))
      · simp only [ite_eq_right h]
        exact measurable_const
    · exact (((hw j).mul measurable_const).mul (mc j i)).mul
        (((measurable_const.mul (hx i)).mul (hy i)).add
          (((measurable_const.mul (hw i)).sub measurable_const).mul measurable_const))
  unfold referenceDiv
  dsimp only
  exact ((measurable_const.mul (Finset.measurable_fun_sum _ fun i _ => (hx i).mul (hv i))).add
    (measurable_const.mul (Finset.measurable_fun_sum _ fun i _ => (hr i).mul (hv i)))).add
    (Finset.measurable_fun_sum _ fun i _ => Finset.measurable_fun_sum _ fun j _ =>
      (hB i j).mul (hd i j))

section Reduction
variable [DecidableEq ι] [DecidableEq κ] [IsProbabilityMeasure μ]
    {A : Matrix κ ι ℝ} {W X : Ω → ι → ℝ} {J M : ℝ}

theorem reference_identity
    (hinv : ∀ᵐ z ∂μ, IsUnit (U A (W z)))
    (mw : Measurable W) (mx : Measurable X)
    (hw : ∀ᵐ z ∂μ, ∀ i, 0 ≤ W z i) (hw1 : ∀ᵐ z ∂μ, ∀ i, W z i ≤ 1)
    (hx : ∀ᵐ z ∂μ, ∀ i, |X z i| ≤ 1)
    (hi : Integrable (fun z => referenceDiv (W z) (X z) ρ (normal A (W z))) μ)
    (hd : (∫ z, referenceDiv (W z) (X z) ρ (normal A (W z)) ∂μ) = 0) :
    4 * (∫ z, energy (W z) (normal A (W z)) (ρ * X z) ∂μ) =
      ∫ z, referenceRhs (W z) (X z) ρ (normal A (W z)) ∂μ := by
  have hy : Integrable (fun z => energy (W z) (normal A (W z)) (ρ * X z)) μ := by
    refine (integrable_const (delta ρ)).mono'
      (normal_energy_measurable A ρ mw mx).aestronglyMeasurable ?_
    filter_upwards [hinv, hw, hw1, hx] with z hz hwz hw1z hxz
    rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ energy (W z) (normal A (W z)) (ρ * X z)
      from sqW_nonneg hwz _)]
    exact reference_energy_le (normal_symm _ _) (normal_proj hz) hwz hw1z hxz ρ
  calc
    _ = ∫ z, referenceDiv (W z) (X z) ρ (normal A (W z)) +
        4 * energy (W z) (normal A (W z)) (ρ * X z) ∂μ := by
      rw [integral_add hi (hy.const_mul 4), hd, zero_add, integral_const_mul]
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [hinv, hw] with z hz hwz
      rw [referenceDiv_eq (normal_symm _ _) (normal_proj hz) hwz, sub_add_cancel]

/-- The integrated weighted energy estimate with the field's zero
divergence integral as input, prior to algebraic simplification. -/
theorem smallmixed_of_divergence
    (hinv : ∀ᵐ z ∂μ, IsUnit (U A (W z)))
    (mw : Measurable W) (mx : Measurable X)
    (hm : 0 ≤ m) (hrm : ∀ i, rho A i ≤ m)
    (hw : ∀ᵐ z ∂μ, ∀ i, 0 ≤ W z i) (hw1 : ∀ᵐ z ∂μ, ∀ i, W z i ≤ 1)
    (hx : ∀ᵐ z ∂μ, ∀ i, |X z i| ≤ 1)
    (hi : Integrable (fun z => sqW (W z) (normal A (W z)).diag) μ)
    (hM : (∫ z, sqW (W z) (normal A (W z)).diag ∂μ) ≤ M * delta (rho A))
    (ht : Integrable (fun z => traceError A (W z) (U A (W z))⁻¹) μ)
    (hj : (∫ z, traceError A (W z) (U A (W z))⁻¹ ∂μ) ≤ J * delta (rho A))
    (hd : (∫ z, referenceDiv (W z) (X z) (rho A) (normal A (W z)) ∂μ) = 0) :
    (∫ z, energy (W z) (normal A (W z)) ((normal A (W z)).diag * X z) ∂μ) ≤
      (2 * J + 45 / 8 * (M + 1)) * m * delta (rho A) := by
  have hid : Integrable
      (fun z => referenceDiv (W z) (X z) (rho A) (normal A (W z))) μ := by
    have hb := ((hi.add (integrable_const (delta (rho A)))).const_mul (5 * m)).add
      (integrable_const (4 * delta (rho A)))
    refine hb.mono' (referenceDiv_measurable (C := fun z => normal A (W z)) mw mx
      (normal_entry_measurable A mw) _).aestronglyMeasurable ?_
    filter_upwards [hw, hw1, hx, hinv] with z hwz hw1z hxz hz
    have hs := normal_symm A (W z)
    have hp := normal_proj hz
    rw [Real.norm_eq_abs, referenceDiv_eq hs hp hwz]
    refine (abs_sub _ _).trans (add_le_add
      (referenceRhs_majorant hs hp hm hwz hw1z hxz (rho_nonneg A) hrm) ?_)
    have he : 0 ≤ energy (W z) (normal A (W z)) (rho A * X z) := sqW_nonneg hwz _
    rw [abs_of_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) he)]
    exact mul_le_mul_of_nonneg_left (reference_energy_le hs hp hwz hw1z hxz _) (by norm_num)
  exact smallmixed hinv hm hrm hw hw1 hx hi hM ht hj
    (normal_error_measurable A mw).aestronglyMeasurable
    (normal_energy_measurable A _ mw mx).aestronglyMeasurable
    (reference_identity hinv mw mx hw hw1 hx hid hd)

end Reduction

section Cutoff
variable [DecidableEq ι]

theorem reference_cutoff (hs : Pᵀ = P) (hp : P * diagonal w * P = P)
    (hm : 0 ≤ m) (hw : ∀ i, 0 ≤ w i) (hw1 : ∀ i, w i ≤ 1)
    (hx : ∀ i, |x i| ≤ 1) (hr : ∀ i, 0 ≤ ρ i) (hrm : ∀ i, ρ i ≤ m)
    (l y : ι → ℝ) :
    |(l * x) ⬝ᵥ (tangent w P *ᵥ ((w * ρ) * y))| ≤
      m * Real.sqrt (sqW w l) * Real.sqrt (sqW w y) := by
  have hl := (tangent_sq_le hs hp hw hw1 _).trans (sqW_product_le hw hx l)
  have hy : delta ((w * ρ) * y) ≤ m ^ 2 * sqW w y := by
    unfold sqW
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    simp only [Pi.mul_apply, mul_pow]
    have h1 : w i ^ 2 ≤ w i := by nlinarith [hw i, hw1 i]
    have h2 : ρ i ^ 2 ≤ m ^ 2 := by nlinarith [hr i, hrm i]
    rw [← mul_assoc, mul_comm (m ^ 2)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul h1 h2 (sq_nonneg _) (hw i)) (sq_nonneg _)
  rw [dotProduct_mulVec, ← mulVec_transpose, tangent_symm w hs]
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs, mul_pow, mul_pow, Real.sq_sqrt (sqW_nonneg hw _),
    Real.sq_sqrt (sqW_nonneg hw _)]
  have hc : ((tangent w P *ᵥ (l * x)) ⬝ᵥ ((w * ρ) * y)) ^ 2 ≤
      delta (tangent w P *ᵥ (l * x)) * delta ((w * ρ) * y) :=
    Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  exact hc.trans ((mul_le_mul hl hy (delta_nonneg _) (sqW_nonneg hw l)).trans_eq (by ring))

end Cutoff

section Derivative
variable [DecidableEq ι]

def weights (x : ι → ℝ) (i : ι) := 1 - x i ^ 2

/-- Coordinate path through the cube. -/
def axis (x : ι → ℝ) (i : ι) (s : ℝ) (j : ι) := x j + s * (if i = j then 1 else 0)

omit [Fintype ι] in
@[simp] theorem axis_zero (x : ι → ℝ) (i : ι) : axis x i 0 = x := by
  funext j
  simp [axis]

omit [Fintype ι] in
theorem axis_deriv (x : ι → ℝ) (i j : ι) :
    HasDerivAt (fun s => axis x i s j) (if i = j then 1 else 0) 0 := by
  simpa [axis] using (((hasDerivAt_id' (0:ℝ)).mul_const
    (if i = j then (1:ℝ) else 0)).const_add (x j))

omit [Fintype ι] in
theorem weight_axis_deriv (x : ι → ℝ) (i j : ι) :
    HasDerivAt (fun s => weights (axis x i s) j)
      (-2 * x j * (if i = j then 1 else 0)) 0 := by
  have hd := (hasDerivAt_const (0:ℝ) (1:ℝ)).sub ((axis_deriv x i j).pow 2)
  simp only [axis_zero] at hd
  convert hd using 1
  <;> first | rfl | ring

/-- Differentiate y₀ = PW L₀ x along the i-th axis, assuming the standard
entrywise derivative of P from the differentiated inverse identity. -/
theorem proj_axis_deriv (x ρ : ι → ℝ) (i j : ι)
    (C : ℝ → Matrix ι ι ℝ)
    (hc : ∀ k, HasDerivAt (fun s => C s j k) (2 * x i * C 0 j i * C 0 i k) 0) :
    HasDerivAt (fun s => proj (weights (axis x i s)) (C s) (ρ * axis x i s) j)
      (C 0 j i * (2 * x i * proj (weights x) (C 0) (ρ * x) i +
        (3 * weights x i - 2) * ρ i)) 0 := by
  let D (k : ι) := 2 * x i * C 0 j i * (C 0 i k * (weights x k * (ρ k * x k))) +
    if i = k then C 0 j i * ((3 * weights x i - 2) * ρ i) else 0
  have he : (∑ k, D k) = C 0 j i * (2 * x i * proj (weights x) (C 0) (ρ * x) i +
      (3 * weights x i - 2) * ρ i) := by
    unfold D
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    simp [proj, mulVec, dotProduct, Pi.mul_apply]
    ring
  rw [← he]
  change HasDerivAt (fun s => ∑ k, C s j k *
    (weights (axis x i s) k * (ρ k * axis x i s k))) (∑ k, D k) 0
  refine HasDerivAt.fun_sum fun k _ => ?_
  have hd := (hc k).mul ((weight_axis_deriv x i k).mul ((axis_deriv x i k).const_mul (ρ k)))
  simp only [axis_zero] at hd
  convert hd using 1
  · by_cases h : i = k
    · subst k
      simp [D, weights, Pi.mul_apply]
      ring
    · simp [D, h, Pi.mul_apply]
      ring

theorem reference_axis_deriv (x ρ : ι → ℝ) (i j : ι)
    (C : ℝ → Matrix ι ι ℝ)
    (hc : ∀ k, HasDerivAt (fun s => C s j k) (2 * x i * C 0 j i * C 0 i k) 0) :
    HasDerivAt (fun s => weights (axis x i s) j * ρ j *
      proj (weights (axis x i s)) (C s) (ρ * axis x i s) j)
      (dReference (weights x) x ρ (proj (weights x) (C 0) (ρ * x)) (C 0) i j) 0 := by
  have hd := ((weight_axis_deriv x i j).mul_const (ρ j)).mul (proj_axis_deriv x ρ i j C hc)
  simp only [axis_zero] at hd
  convert hd using 1
  · by_cases h : i = j
    · subst j
      simp [dReference]
      ring
    · simp [dReference, h]
      ring

end Derivative

section Uniform

def deficit (μ : Measure Ω) (X : Ω → ι → ℝ) (i : ι) :=
  1 - 3 * ∫ z, X z i ^ 2 ∂μ

def weightedFunction (b : ℝ → ℝ) (t : ℝ) := (1 - t ^ 2) * b t

private theorem weight_nonnegative {t : ℝ} (ht : |t| ≤ 1) : 0 ≤ 1 - t ^ 2 := by
  nlinarith [sq_abs t, abs_nonneg t]

private theorem weightedFunction_le {b : ℝ → ℝ} {K t : ℝ}
    (hb : ∀ s, |s| ≤ 1 → |b s| ≤ K) (ht : |t| ≤ 1) :
    |weightedFunction b t| ≤ K := by
  rw [weightedFunction, abs_mul, abs_of_nonneg (weight_nonnegative ht)]
  exact (mul_le_of_le_one_left (abs_nonneg _) (sub_le_self _ (sq_nonneg _))).trans (hb t ht)

/-- Uniform replacement using the normal matrix itself. For each marginal
the mixing measure is needed only on the test and the second moment. -/
theorem uniform_of_mixtures [DecidableEq ι] [DecidableEq κ] [IsProbabilityMeasure μ]
    {A : Matrix κ ι ℝ} {X : Ω → ι → ℝ} {b : ι → ℝ → ℝ} {K M J Q : ℝ}
    (ν : ι → Measure ℝ) [∀ i, IsProbabilityMeasure (ν i)]
    (hK : 0 ≤ K) (hm : 0 ≤ m) (hm1 : m ≤ 1)
    (hrm : ∀ i, rho A i ≤ m)
    (mx : Measurable X) (hx : ∀ᵐ z ∂μ, ∀ i, |X z i| ≤ 1)
    (mb : ∀ i, Measurable (b i)) (hb : ∀ i t, |t| ≤ 1 → |b i t| ≤ K)
    (hi : Integrable (fun z => sqW (weights (X z)) (normal A (weights (X z))).diag) μ)
    (hM : (∫ z, sqW (weights (X z)) (normal A (weights (X z))).diag ∂μ) ≤ M * delta (rho A))
    (ht : Integrable (fun z => traceError A (weights (X z)) (U A (weights (X z)))⁻¹) μ)
    (hj : (∫ z, traceError A (weights (X z)) (U A (weights (X z)))⁻¹ ∂μ) ≤ J * delta (rho A))
    (hq : 0 ≤ Q) (hQ : ‖diagonal (deficit μ X)‖ ≤ Q * Real.sqrt (delta (rho A)))
    (hd : ∀ i, ∀ᵐ d ∂ν i, d ∈ Set.Ioc (0:ℝ) 1)
    (hu : ∀ i, (∫ z, weightedFunction (b i) (X z i) ∂μ) =
      ∫ d, symMean d (weightedFunction (b i)) ∂ν i)
    (hs : ∀ i, (∫ z, X z i ^ 2 ∂μ) = ∫ d, symMean d (fun t => t ^ 2) ∂ν i) :
    |(∫ z, tested (weights (X z)) (normal A (weights (X z))).diag
        (fun i => b i (X z i)) ∂μ) -
      9 / 4 * ∑ i, rho A i ^ 2 * symMean 1 (weightedFunction (b i))| ≤
      K * (Real.sqrt (J * (2 * M + 9/2)) + 9 / 2 * Q) *
        (Real.sqrt m * delta (rho A)) := by
  let W := fun z => weights (X z)
  have mw : Measurable W := by unfold W weights; fun_prop
  have hw : ∀ᵐ z ∂μ, ∀ i, 0 ≤ W z i :=
    hx.mono fun z hz i => weight_nonnegative (hz i)
  have hw1 : ∀ᵐ z ∂μ, ∀ i, W z i ≤ 1 :=
    Filter.Eventually.of_forall fun _ _ => sub_le_self _ (sq_nonneg _)
  have he : Integrable (fun z => error (W z) (normal A (W z)).diag (rho A)) μ := by
    refine (ht.const_mul m).mono' (normal_error_measurable A mw).aestronglyMeasurable ?_
    filter_upwards [hw] with z hz
    rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ error (W z) (normal A (W z)).diag (rho A)
      from sqW_nonneg hz _)]
    exact weighted_error_inverse hz hrm
  have hJ := weighted_error_integral hm hrm hw
    (T := fun z => (U A (W z))⁻¹)
    (by
      filter_upwards with z
      simp [U, transpose_nonsing_inv, Matrix.mul_assoc]) ht hj
  refine uniform_replacement (b := fun z i => b i (X z i))
    (a := fun i => symMean 1 (weightedFunction (b i))) hK hm hm1 (rho_nonneg _) hrm mw
    (normal_diag_measurable A mw) (Measurable.of_eval fun i => (mb i).comp
      ((measurable_pi_apply i).comp mx)) hw hw1
    (hx.mono fun z hz i => hb i _ (hz i)) hi hM he hJ hq hQ ?_
  intro i
  have mf : Measurable (weightedFunction (b i)) := by
    unfold weightedFunction
    exact (measurable_const.sub (measurable_id.pow_const 2)).mul (mb i)
  have hf : ∀ t, |t| ≤ 1 → |weightedFunction (b i) t| ≤ K :=
    fun _ hz => weightedFunction_le (hb i) hz
  have hfi : IntervalIntegrable (weightedFunction (b i)) volume (-1) 1 := by
    refine (intervalIntegrable_const (c := K)).mono_fun' mf.aestronglyMeasurable ?_
    rw [Set.uIoc_of_le (by norm_num : (-1:ℝ) ≤ 1)]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht'
    rw [Real.norm_eq_abs]
    exact hf t (abs_le.mpr ⟨ht'.1.le, ht'.2⟩)
  exact marginal_of_mixture (hd i) mf hf hfi (hu i) (hs i)

end Uniform

end CubeSections.Weighted
