-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeSections.Geometry
public import CubeSections.Tangent
public import CubeSections.Weighted

@[expose] public section
noncomputable section

namespace CubeSections.Projection

open Matrix MeasureTheory
open scoped Matrix.Norms.Frobenius
open Weighted (delta frobenius_sq frobenius_sq_sum projection_row_sq)
open Tangent (W U T P l R rootW)

/-! §5. Projection estimates for variable tests. Norms in this file are Frobenius
norms. The operators are bounded by applying contractions to individual columns. -/

variable {N k : ℕ}
variable {A : Matrix (Fin k) (Fin N) ℝ} {w v : Fin N → ℝ} {μ : ℝ}

def Pstar (A : Matrix (Fin k) (Fin N) ℝ) := (3/2 : ℝ) • (Aᵀ * A)
def Rstar (A : Matrix (Fin k) (Fin N) ℝ) (w : Fin N → ℝ) :=
  rootW w * Pstar A * rootW w
def D (v : Fin N → ℝ) (μ : ℝ) := diagonal (fun i => v i - μ)
def Λ (A : Matrix (Fin k) (Fin N) ℝ) (w v : Fin N → ℝ) :=
  (1 - R A w) * diagonal v * R A w
def Λstar (A : Matrix (Fin k) (Fin N) ℝ) (w v : Fin N → ℝ) (μ : ℝ) :=
  D v μ * Rstar A w

theorem R_diag (A : Matrix (Fin k) (Fin N) ℝ) (hw : ∀ i, 0 ≤ w i) (i : Fin N) :
    R A w i i = w i * l A w i :=
  Weighted.R_diag hw (P A w) i

theorem R_row_sq (h : IsUnit (U A w)) (hw : ∀ i, 0 ≤ w i) (i : Fin N) :
    ∑ j, R A w i j ^ 2 = w i * l A w i := by
  rw [projection_row_sq (Tangent.R_symm A w) (Tangent.R_idem h hw), R_diag A hw]


section Orthogonal

variable {Q : Matrix (Fin N) (Fin N) ℝ}

theorem projection_col_sq (hs : Qᵀ = Q) (hp : Q * Q = Q) (i : Fin N) :
    ∑ j, Q j i ^ 2 = Q i i := by
  change ∑ j, Qᵀ i j ^ 2 = Q i i
  rw [hs, projection_row_sq hs hp]

theorem projection_contract (hs : Qᵀ = Q) (hp : Q * Q = Q) (u : Fin N → ℝ) :
    delta (Q *ᵥ u) ≤ delta u := by
  have hp' : Q * diagonal (1 : Fin N → ℝ) * Q = Q := by simp [hp]
  simpa [Weighted.energy, Weighted.sqW, Weighted.proj, delta] using
    Weighted.energy_le hs hp' (fun _ => zero_le_one) u

theorem projection_entry (hs : Qᵀ = Q) (hp : Q * Q = Q) (i j : Fin N) :
    |Q i j| ≤ Real.sqrt (Q i i * Q j j) := by
  apply Real.le_sqrt_of_sq_le
  rw [sq_abs]
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun a => Q i a) (fun a => Q a j)
  rw [projection_row_sq hs hp, projection_col_sq hs hp, ← Matrix.mul_apply, hp] at h
  exact h

theorem sandwich_entry (hs : Qᵀ = Q) (hp : Q * Q = Q) (hv : ∀ i, |v i| ≤ 1)
    (i j : Fin N) :
    |(Q * diagonal v * Q) i j| ≤ Real.sqrt (Q i i * Q j j) := by
  apply Real.le_sqrt_of_sq_le
  rw [sq_abs, Matrix.mul_apply]
  refine (Finset.sum_mul_sq_le_sq_mul_sq _ (fun a => (Q * diagonal v) i a)
    (fun a => Q a j)).trans ?_
  rw [projection_col_sq hs hp]
  have hj : 0 ≤ Q j j := by
    rw [← projection_row_sq hs hp j]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  refine mul_le_mul_of_nonneg_right ?_ hj
  rw [← projection_row_sq hs hp i]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [Matrix.mul_diagonal, mul_pow]
  exact mul_le_of_le_one_right (sq_nonneg _) (by nlinarith [abs_le.mp (hv a)])

theorem sandwich_col_sq (hs : Qᵀ = Q) (hp : Q * Q = Q) (hv : ∀ i, |v i| ≤ 1)
    (i : Fin N) : ∑ j, (Q * diagonal v * Q) j i ^ 2 ≤ Q i i := by
  rw [Matrix.mul_assoc]
  refine (projection_contract hs hp (fun a => (diagonal v * Q) a i)).trans ?_
  rw [← projection_col_sq hs hp i]
  refine Finset.sum_le_sum fun j _ => ?_
  change (diagonal v * Q) j i ^ 2 ≤ Q j i ^ 2
  rw [Matrix.diagonal_mul, mul_pow]
  exact mul_le_of_le_one_left (sq_nonneg _) (by nlinarith [abs_le.mp (hv j)])

theorem offdiag_row_sq (hs : Qᵀ = Q) (hp : Q * Q = Q) (hv : ∀ i, |v i| ≤ 1)
    (i : Fin N) : ∑ j, ((1 - Q) * diagonal v * Q) i j ^ 2 ≤ 4 * Q i i := by
  have hsym : (Q * diagonal v * Q)ᵀ = Q * diagonal v * Q := by
    simp [hs, Matrix.mul_assoc]
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.sub_mul]
  calc
    _ ≤ ∑ j, (2 * Q i j ^ 2 + 2 * (Q * diagonal v * Q) j i ^ 2) := by
      refine Finset.sum_le_sum fun j _ => ?_
      have he : (Q * diagonal v * Q) j i = (Q * diagonal v * Q) i j :=
        congrFun (congrFun hsym i) j
      rw [Matrix.sub_apply, Matrix.diagonal_mul, he]
      have hb : (v i * Q i j) ^ 2 ≤ Q i j ^ 2 := by
        rw [mul_pow]
        exact mul_le_of_le_one_left (sq_nonneg _) (by nlinarith [abs_le.mp (hv i)])
      nlinarith only [hb, sq_nonneg (v i * Q i j + (Q * diagonal v * Q) i j)]
    _ ≤ _ := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        projection_row_sq hs hp]
      linarith only [sandwich_col_sq hs hp hv i]

theorem offdiag_col_sq (hs : Qᵀ = Q) (hp : Q * Q = Q) (hv : ∀ i, |v i| ≤ 1)
    (i : Fin N) : ∑ j, ((1 - Q) * diagonal v * Q) j i ^ 2 ≤ Q i i := by
  have hs' : (1 - Q)ᵀ = 1 - Q := by simp [hs]
  have hp' : (1 - Q) * (1 - Q) = 1 - Q := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, hp, sub_self, sub_zero]
  rw [Matrix.mul_assoc]
  refine (projection_contract hs' hp' (fun a => (diagonal v * Q) a i)).trans ?_
  rw [← projection_col_sq hs hp i]
  refine Finset.sum_le_sum fun j _ => ?_
  change (diagonal v * Q) j i ^ 2 ≤ Q j i ^ 2
  rw [Matrix.diagonal_mul, mul_pow]
  exact mul_le_of_le_one_left (sq_nonneg _) (by nlinarith [abs_le.mp (hv j)])

end Orthogonal

theorem R_entry (h : IsUnit (U A w)) (hw : ∀ i, 0 ≤ w i) (i j : Fin N) :
    |R A w i j| ≤ Real.sqrt (w i * l A w i * (w j * l A w j)) := by
  rw [← R_diag A hw, ← R_diag A hw]
  exact projection_entry (Tangent.R_symm A w) (Tangent.R_idem h hw) i j

theorem R_row_col (h : IsUnit (U A w)) (hw : ∀ i, 0 ≤ w i) (i : Fin N) :
    ∑ j, (R A w i j ^ 2 + R A w j i ^ 2) = 2 * (w i * l A w i) := by
  rw [Finset.sum_add_distrib, R_row_sq h hw,
    projection_col_sq (Tangent.R_symm A w) (Tangent.R_idem h hw), R_diag A hw, two_mul]

theorem Λ_entry (h : IsUnit (U A w)) (hw : ∀ i, 0 ≤ w i) (hv : ∀ i, |v i| ≤ 1)
    (i j : Fin N) :
    |Λ A w v i j| ≤ 2 * Real.sqrt (w i * l A w i * (w j * l A w j)) := by
  rw [Λ, Matrix.sub_mul, Matrix.one_mul, Matrix.sub_mul, Matrix.sub_apply, diagonal_mul,
    ← R_diag A hw, ← R_diag A hw, two_mul]
  have hs := Tangent.R_symm A w
  have hp := Tangent.R_idem h hw
  refine (abs_sub _ _).trans (add_le_add ?_ (sandwich_entry hs hp hv i j))
  rw [abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (hv i)).trans (projection_entry hs hp i j)

/-- The column estimate uses contraction by I - R and saves a factor of four. -/
theorem Λ_row_col (h : IsUnit (U A w)) (hw : ∀ i, 0 ≤ w i) (hv : ∀ i, |v i| ≤ 1)
    (i : Fin N) : ∑ j, (Λ A w v i j ^ 2 + Λ A w v j i ^ 2) ≤ 5 * (w i * l A w i) := by
  rw [Λ, Finset.sum_add_distrib, ← R_diag A hw]
  have hs := Tangent.R_symm A w
  have hp := Tangent.R_idem h hw
  linarith only [offdiag_row_sq hs hp hv i, offdiag_col_sq hs hp hv i]


section Contractions

variable {a b c : ℕ}

/-- Lift a Euclidean bound on each column to a Hilbert-Schmidt bound. -/
theorem frobenius_mul_le {M : Matrix (Fin a) (Fin b) ℝ} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ u, delta (M *ᵥ u) ≤ C ^ 2 * delta u) (X : Matrix (Fin b) (Fin c) ℝ) :
    ‖M * X‖ ≤ C * ‖X‖ := by
  apply le_of_sq_le_sq _ (mul_nonneg hC (norm_nonneg _))
  rw [mul_pow, frobenius_sq_sum, frobenius_sq_sum, Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ => h (fun i => X i j)

theorem frobenius_projection_mul {Q : Matrix (Fin N) (Fin N) ℝ}
    (hs : Qᵀ = Q) (hp : Q * Q = Q) (X : Matrix (Fin N) (Fin c) ℝ) :
    ‖Q * X‖ ≤ ‖X‖ := by
  simpa only [one_mul] using frobenius_mul_le (M := Q) (C := 1) zero_le_one
    (fun u => by simpa using projection_contract hs hp u) X

theorem frobenius_mul_projection {Q : Matrix (Fin N) (Fin N) ℝ}
    (hs : Qᵀ = Q) (hp : Q * Q = Q) (X : Matrix (Fin c) (Fin N) ℝ) :
    ‖X * Q‖ ≤ ‖X‖ := by
  rw [← Matrix.frobenius_norm_transpose (X * Q), transpose_mul, hs]
  exact (frobenius_projection_mul hs hp Xᵀ).trans_eq (frobenius_norm_transpose _)

theorem frobenius_diag_mul {C : ℝ} (hC : 0 ≤ C) (hv : ∀ i, |v i| ≤ C)
    (X : Matrix (Fin N) (Fin c) ℝ) : ‖diagonal v * X‖ ≤ C * ‖X‖ := by
  refine frobenius_mul_le hC (fun u => ?_) X
  rw [Weighted.diagonal_action, delta, delta, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Pi.mul_apply, mul_pow]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hv i) 2

theorem frobenius_mul_diag {C : ℝ} (hC : 0 ≤ C) (hv : ∀ i, |v i| ≤ C)
    (X : Matrix (Fin c) (Fin N) ℝ) : ‖X * diagonal v‖ ≤ C * ‖X‖ := by
  rw [← Matrix.frobenius_norm_transpose (X * diagonal v), transpose_mul, diagonal_transpose]
  simpa only [frobenius_norm_transpose] using frobenius_diag_mul hC hv Xᵀ

theorem frobenius_frame_mul (hA : A * Aᵀ = 1) (hw1 : ∀ i, w i ≤ 1)
    (X : Matrix (Fin k) (Fin c) ℝ) :
    ‖(A * rootW w)ᵀ * X‖ ≤ ‖X‖ := by
  have hr : ∀ i, |Real.sqrt (w i)| ≤ 1 := fun i => by
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    simpa using Real.sqrt_le_sqrt (hw1 i)
  have ha : ‖Aᵀ * X‖ ^ 2 = ‖X‖ ^ 2 := by
    rw [frobenius_sq, frobenius_sq, transpose_mul, transpose_transpose,
      Matrix.mul_assoc Aᵀ, trace_mul_comm Aᵀ, Matrix.mul_assoc,
      Matrix.mul_assoc Xᵀ, hA, Matrix.mul_one]
  rw [transpose_mul, rootW, diagonal_transpose, Matrix.mul_assoc]
  refine (frobenius_diag_mul zero_le_one hr _).trans ?_
  rw [one_mul]
  exact le_of_sq_le_sq ha.le (norm_nonneg _)

theorem frobenius_mul_frame (hA : A * Aᵀ = 1) (hw1 : ∀ i, w i ≤ 1)
    (X : Matrix (Fin c) (Fin k) ℝ) :
    ‖X * (A * rootW w)‖ ≤ ‖X‖ := by
  rw [← Matrix.frobenius_norm_transpose (X * _), transpose_mul]
  exact (frobenius_frame_mul hA hw1 Xᵀ).trans_eq (frobenius_norm_transpose _)

theorem Rstar_factor (A : Matrix (Fin k) (Fin N) ℝ) (w : Fin N → ℝ) :
    Rstar A w = (3 / 2 : ℝ) • ((A * rootW w)ᵀ * (A * rootW w)) := by
  simp only [Rstar, Pstar, rootW, transpose_mul, diagonal_transpose,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]

theorem frobenius_Rstar_mul (hA : A * Aᵀ = 1) (hw1 : ∀ i, w i ≤ 1)
    (X : Matrix (Fin N) (Fin c) ℝ) : ‖Rstar A w * X‖ ≤ 3 / 2 * ‖X‖ := by
  have hs : (Aᵀ * A)ᵀ = Aᵀ * A := by simp
  have hp : Aᵀ * A * (Aᵀ * A) = Aᵀ * A := by
    rw [← Matrix.mul_assoc, Matrix.mul_assoc Aᵀ A Aᵀ, hA, Matrix.mul_one]
  have hr : ∀ i, |Real.sqrt (w i)| ≤ 1 := fun i => by
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    simpa using Real.sqrt_le_sqrt (hw1 i)
  rw [Rstar, Pstar, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, norm_smul,
    Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 3/2),
    Matrix.mul_assoc, Matrix.mul_assoc (rootW w)]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  have hr' (Y : Matrix (Fin N) (Fin c) ℝ) : ‖rootW w * Y‖ ≤ ‖Y‖ := by
    simpa only [rootW, one_mul] using frobenius_diag_mul zero_le_one hr Y
  exact (hr' _).trans ((frobenius_projection_mul hs hp _).trans (hr' _))

end Contractions


/-! The first replacement. In traceError the middle factor U occurs only once. -/

theorem R_sub_Rstar_factor (A : Matrix (Fin k) (Fin N) ℝ) (w : Fin N → ℝ) :
    R A w - Rstar A w =
      (A * rootW w)ᵀ * (Weighted.shift (T A w) * A * rootW w) := by
  simp only [R, P, Rstar, Pstar, Weighted.shift, rootW, transpose_mul,
    diagonal_transpose, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.one_mul, Matrix.mul_assoc]

/-- The R estimate does not require invertibility of U, even on the boundary. -/
theorem R_error_le (hA : A * Aᵀ = 1) (hw : ∀ i, 0 ≤ w i) (hw1 : ∀ i, w i ≤ 1) :
    ‖R A w - Rstar A w‖ ^ 2 ≤ Weighted.traceError A w (T A w) := by
  rw [R_sub_Rstar_factor, ← Weighted.shift_frobenius A hw (Tangent.T_symm A w)]
  exact pow_le_pow_left₀ (norm_nonneg _) (frobenius_frame_mul hA hw1 _) 2

theorem traceError_eq (h : IsUnit (U A w)) :
    Weighted.traceError A w (T A w) =
      (T A w).trace - 3 * k + 9/4 * (U A w).trace := by
  let H := Weighted.shift (T A w)
  have hs : Hᵀ = H := by simp [H, Weighted.shift, Tangent.T_symm]
  have ht : (H * U A w * Hᵀ).trace =
      (T A w).trace - 2 * (3/2) * k + (3/2) ^ 2 * (U A w).trace :=
    Tangent.centered_trace h (3/2)
  change (U A w * H ^ 2).trace = _
  rw [hs, Matrix.mul_assoc, trace_mul_comm H, Matrix.mul_assoc] at ht
  rw [sq, ht]
  ring


theorem frame_gram (A : Matrix (Fin k) (Fin N) ℝ) (hw : ∀ i, 0 ≤ w i) :
    (A * rootW w) * (A * rootW w)ᵀ = U A w := by
  have hs : (rootW w)ᵀ = rootW w := diagonal_transpose _
  rw [transpose_mul, hs, ← Matrix.mul_assoc, Matrix.mul_assoc A (rootW w),
    Tangent.rootW_sq hw, U]

theorem R_error_eq (h : IsUnit (U A w)) (hw : ∀ i, 0 ≤ w i) :
    ‖R A w - Rstar A w‖ ^ 2 = ((U A w) ^ 2 * Weighted.shift (T A w) ^ 2).trace := by
  let F := A * rootW w
  let H := Weighted.shift (T A w)
  have hs : Hᵀ = H := by simp [H, Weighted.shift, Tangent.T_symm]
  have hu : F * Fᵀ = U A w := frame_gram A hw
  have hc : H * U A w = U A w * H := by
    simp only [H, Weighted.shift, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, Tangent.UT h, Tangent.TU h]
  rw [R_sub_Rstar_factor, Matrix.mul_assoc (Weighted.shift _)]
  change ‖Fᵀ * (H * F)‖ ^ 2 = (U A w ^ 2 * H ^ 2).trace
  calc
    _ = (H * (F * Fᵀ) * H * (F * Fᵀ)).trace := by
      rw [frobenius_sq, transpose_mul Fᵀ (H * F), transpose_transpose,
        transpose_mul H F, hs, Matrix.mul_assoc Fᵀ, trace_mul_comm Fᵀ]
      simp only [Matrix.mul_assoc]
    _ = _ := by
      rw [hu, Matrix.mul_assoc (H * U A w), hc, ← Matrix.mul_assoc,
        Matrix.mul_assoc (U A w) H, hc, ← Matrix.mul_assoc, sq, sq, Matrix.mul_assoc]


/-! The second replacement. The only new random vector is wᵢ (vᵢ - μ). -/

def z (w v : Fin N → ℝ) (μ : ℝ) (i : Fin N) := w i * (v i - μ)

theorem D_eq (v : Fin N → ℝ) (μ : ℝ) :
    D v μ = diagonal v - μ • (1 : Matrix (Fin N) (Fin N) ℝ) := by
  ext i j
  by_cases h : i = j <;> simp [D, h]

theorem D_bound (hv : ∀ i, |v i| ≤ 1) (hμ : |μ| ≤ 1) (i : Fin N) :
    |v i - μ| ≤ 2 :=
  (abs_sub _ _).trans (by linarith only [hv i, hμ])

theorem Λ_eq (h : IsUnit (U A w)) (hw : ∀ i, 0 ≤ w i) (v : Fin N → ℝ) (μ : ℝ) :
    Λ A w v = D v μ * R A w - R A w * D v μ * R A w := by
  rw [Λ, D_eq, Matrix.sub_mul, Matrix.one_mul, Matrix.sub_mul, Matrix.sub_mul,
    Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul,
    Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, Tangent.R_idem h hw]
  abel

theorem sandwich_sub (Q Q' M : Matrix (Fin N) (Fin N) ℝ) :
    Q * M * Q - Q' * M * Q' = (Q - Q') * M * Q + Q' * M * (Q - Q') := by
  rw [Matrix.sub_mul, Matrix.sub_mul, Matrix.mul_sub]
  abel

theorem AWDA_eq (A : Matrix (Fin k) (Fin N) ℝ) (w v : Fin N → ℝ) (μ : ℝ) :
    A * W w * D v μ * Aᵀ = U A (z w v μ) := by
  rw [Matrix.mul_assoc A, W, D, diagonal_mul_diagonal]
  rfl

theorem frame_D (A : Matrix (Fin k) (Fin N) ℝ) (hw : ∀ i, 0 ≤ w i)
    (v : Fin N → ℝ) (μ : ℝ) :
    (A * rootW w) * D v μ * (A * rootW w)ᵀ = U A (z w v μ) := by
  have he : rootW w * D v μ * rootW w = W (z w v μ) := by
    rw [rootW, D, diagonal_mul_diagonal, diagonal_mul_diagonal, W]
    congr 1
    funext i
    change Real.sqrt (w i) * (v i - μ) * Real.sqrt (w i) = w i * (v i - μ)
    rw [mul_right_comm, Real.mul_self_sqrt (hw i)]
  have hs : (rootW w)ᵀ = rootW w := diagonal_transpose _
  rw [transpose_mul, hs, ← Matrix.mul_assoc, Matrix.mul_assoc A,
    Matrix.mul_assoc A, he, U]


theorem Rstar_D_Rstar (A : Matrix (Fin k) (Fin N) ℝ) (hw : ∀ i, 0 ≤ w i)
    (v : Fin N → ℝ) (μ : ℝ) :
    Rstar A w * D v μ * Rstar A w =
      (9/4 : ℝ) • ((A * rootW w)ᵀ * U A (z w v μ) * (A * rootW w)) := by
  rw [Rstar_factor, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    ← frame_D A hw v μ]
  norm_num [Matrix.mul_assoc]

theorem Rstar_D_Rstar_le (hA : A * Aᵀ = 1) (hw : ∀ i, 0 ≤ w i)
    (hw1 : ∀ i, w i ≤ 1) (v : Fin N → ℝ) (μ : ℝ) :
    ‖Rstar A w * D v μ * Rstar A w‖ ≤ 9/4 * ‖U A (z w v μ)‖ := by
  rw [Rstar_D_Rstar A hw, norm_smul, Real.norm_eq_abs,
    abs_of_pos (by norm_num : (0 : ℝ) < 9/4)]
  exact mul_le_mul_of_nonneg_left ((frobenius_mul_frame hA hw1 _).trans
    (frobenius_frame_mul hA hw1 _)) (by norm_num)


theorem RDR_sub_le (hA : A * Aᵀ = 1) (h : IsUnit (U A w)) (hw : ∀ i, 0 ≤ w i)
    (hw1 : ∀ i, w i ≤ 1) (hd : ∀ i, |v i - μ| ≤ 2) :
    ‖R A w * D v μ * R A w - Rstar A w * D v μ * Rstar A w‖ ≤
      5 * ‖R A w - Rstar A w‖ := by
  let X := R A w - Rstar A w
  have h₁ : ‖X * D v μ * R A w‖ ≤ 2 * ‖X‖ :=
    (frobenius_mul_projection (Tangent.R_symm A w) (Tangent.R_idem h hw) _).trans
      (frobenius_mul_diag (by norm_num) hd X)
  have h₂ : ‖Rstar A w * D v μ * X‖ ≤ 3/2 * (2 * ‖X‖) := by
    rw [Matrix.mul_assoc]
    exact (frobenius_Rstar_mul hA hw1 _).trans
      (mul_le_mul_of_nonneg_left (frobenius_diag_mul (by norm_num) hd X) (by norm_num))
  rw [sandwich_sub]
  exact (norm_add_le _ _).trans ((add_le_add h₁ h₂).trans_eq (by dsimp [X]; ring))

theorem RDR_le (hA : A * Aᵀ = 1) (h : IsUnit (U A w)) (hw : ∀ i, 0 ≤ w i)
    (hw1 : ∀ i, w i ≤ 1) (hd : ∀ i, |v i - μ| ≤ 2) :
    ‖R A w * D v μ * R A w‖ ≤
      5 * ‖R A w - Rstar A w‖ + 9/4 * ‖U A (z w v μ)‖ := by
  exact (norm_le_norm_sub_add _ _).trans
    (add_le_add (RDR_sub_le hA h hw hw1 hd) (Rstar_D_Rstar_le hA hw hw1 v μ))

theorem Λ_error_le (hA : A * Aᵀ = 1) (h : IsUnit (U A w)) (hw : ∀ i, 0 ≤ w i)
    (hw1 : ∀ i, w i ≤ 1) (hd : ∀ i, |v i - μ| ≤ 2) :
    ‖Λ A w v - Λstar A w v μ‖ ≤
      7 * ‖R A w - Rstar A w‖ + 9/4 * ‖U A (z w v μ)‖ := by
  rw [Λ_eq h hw v μ, Λstar, sub_right_comm, ← Matrix.mul_sub]
  refine (norm_sub_le _ _).trans ?_
  have hh : ‖D v μ * (R A w - Rstar A w)‖ ≤ 2 * ‖R A w - Rstar A w‖ :=
    frobenius_diag_mul (by norm_num) hd _
  linarith only [hh, RDR_le hA h hw hw1 hd]

def F (A : Matrix (Fin k) (Fin N) ℝ) := (Aᵀ * A) ⊙ (Aᵀ * A)

theorem schur_trace {Q : Matrix (Fin N) (Fin N) ℝ} (hs : Qᵀ = Q) (u : Fin N → ℝ) :
    (Q * diagonal u * Q * diagonal u).trace = u ⬝ᵥ ((Q ⊙ Q) *ᵥ u) := by
  unfold trace dotProduct
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [diag_apply, mul_diagonal, Matrix.mul_apply, mulVec, dotProduct, Finset.sum_mul,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have he : Q j i = Q i j := congrFun (congrFun hs i) j
  rw [mul_diagonal, hadamard_apply, he]
  ring

/-- The exact deterministic quadratic form to which (polycoordinate) applies. -/
theorem U_sq (A : Matrix (Fin k) (Fin N) ℝ) (u : Fin N → ℝ) :
    ‖U A u‖ ^ 2 = u ⬝ᵥ (F A *ᵥ u) := by
  have hs : (Aᵀ * A)ᵀ = Aᵀ * A := by simp
  have ht : (U A u)ᵀ = U A u := by simp [U, W, Matrix.mul_assoc]
  rw [frobenius_sq, ht, F, ← schur_trace hs, U, W,
    ← Matrix.mul_assoc, trace_mul_comm _ Aᵀ]
  simp only [Matrix.mul_assoc]

theorem F_psd (A : Matrix (Fin k) (Fin N) ℝ) : (F A).PosSemidef := by
  have hp : (Aᵀ * A).PosSemidef := by
    simpa using Matrix.posSemidef_conjTranspose_mul_self A
  exact hp.hadamard hp

theorem F_trace (A : Matrix (Fin k) (Fin N) ℝ) :
    (F A).trace = delta (Weighted.rho A) := by
  simp only [F, trace, diag_apply, hadamard_apply, delta, Weighted.rho, sq]

theorem RDR_sq_le (hA : A * Aᵀ = 1) (h : IsUnit (U A w)) (hw : ∀ i, 0 ≤ w i)
    (hw1 : ∀ i, w i ≤ 1) (hd : ∀ i, |v i - μ| ≤ 2) :
    ‖R A w * D v μ * R A w‖ ^ 2 ≤
      50 * Weighted.traceError A w (T A w) + 81/8 * (z w v μ ⬝ᵥ (F A *ᵥ z w v μ)) := by
  rw [← U_sq]
  nlinarith only [pow_le_pow_left₀ (norm_nonneg _) (RDR_le hA h hw hw1 hd) 2,
    R_error_le hA hw hw1, sq_nonneg (5 * ‖R A w - Rstar A w‖ - 9/4 * ‖U A (z w v μ)‖)]

theorem Λ_error_sq_le (hA : A * Aᵀ = 1) (h : IsUnit (U A w)) (hw : ∀ i, 0 ≤ w i)
    (hw1 : ∀ i, w i ≤ 1) (hd : ∀ i, |v i - μ| ≤ 2) :
    ‖Λ A w v - Λstar A w v μ‖ ^ 2 ≤
      98 * Weighted.traceError A w (T A w) + 81/8 * (z w v μ ⬝ᵥ (F A *ᵥ z w v μ)) := by
  rw [← U_sq]
  nlinarith only [pow_le_pow_left₀ (norm_nonneg _) (Λ_error_le hA h hw hw1 hd) 2,
    R_error_le hA hw hw1, sq_nonneg (7 * ‖R A w - Rstar A w‖ - 9/4 * ‖U A (z w v μ)‖)]


theorem complement_psd (hA : A * Aᵀ = 1) :
    (1 - Aᵀ * A).PosSemidef := by
  have hh : (Aᵀ * A)ᵀ = Aᵀ * A := by simp
  have hp : Aᵀ * A * (Aᵀ * A) = Aᵀ * A := by
    rw [← Matrix.mul_assoc, Matrix.mul_assoc Aᵀ A Aᵀ, hA, Matrix.mul_one]
  have h := Matrix.posSemidef_conjTranspose_mul_self (1 - Aᵀ * A)
  rwa [conjTranspose_eq_transpose_of_trivial, transpose_sub, transpose_one, hh,
    Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, hp, sub_self, sub_zero] at h

theorem F_le_diagonal (hA : A * Aᵀ = 1) :
    (diagonal (Weighted.rho A) - F A).PosSemidef :=
  Weighted.schur_diagonal (complement_psd hA)
    (by simpa using Matrix.posSemidef_conjTranspose_mul_self A)

/-- An operator bound from diagonal domination, also applicable to higher Schur powers. -/
theorem opNorm_of_diagonal {Q : Matrix (Fin N) (Fin N) ℝ} {d : Fin N → ℝ} {m : ℝ}
    (hQ : Q.PosSemidef) (hd : (diagonal d - Q).PosSemidef)
    (hm : 0 ≤ m) (h : ∀ i, d i ≤ m) : Weighted.opNorm Q ≤ m := by
  have hu (x : E N) (hx : ‖x‖ = 1) : x.ofLp ⬝ᵥ (Q *ᵥ x.ofLp) ≤ m := by
    have ht := Weighted.quadratic_nonneg hd x.ofLp
    rw [sub_mulVec, dotProduct_sub, sub_nonneg, Weighted.diagonal_action] at ht
    refine ht.trans ?_
    calc
      _ ≤ m * ∑ i, x i ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ => ?_
        rw [Pi.mul_apply, mul_left_comm, ← sq]
        exact mul_le_mul_of_nonneg_right (h i) (sq_nonneg _)
      _ = m := by rw [← EuclideanSpace.real_norm_sq_eq, hx]; ring
  change ‖Matrix.toEuclideanCLM (𝕜 := ℝ) Q‖ ≤ m
  apply ContinuousLinearMap.opNorm_le_of_re_inner_le hm
  intro x y hx hy
  rw [real_inner_comm, Matrix.inner_toEuclideanCLM]
  change y.ofLp ⬝ᵥ (Q *ᵥ x.ofLp) ≤ m
  linarith only [hu x hx, hu y hy, Weighted.quadratic_young hQ y.ofLp x.ofLp,
    le_abs_self (y.ofLp ⬝ᵥ (Q *ᵥ x.ofLp))]

theorem F_opNorm_le {m : ℝ} (hA : A * Aᵀ = 1) (hm : 0 ≤ m)
    (hr : ∀ i, Weighted.rho A i ≤ m) : Weighted.opNorm (F A) ≤ m :=
  opNorm_of_diagonal (F_psd A) (F_le_diagonal hA) hm hr

theorem F_section (S : Section N k) : Weighted.opNorm (F S.A) ≤ S.m :=
  F_opNorm_le S.rows S.m_pos.le S.ρ_le_m


/-! Exceptional indices in (badindices). The estimate uses only the diagonal
part of the inverse discrepancy and holds even if U is singular. -/

def exceptional (w b : Fin N → ℝ) (m : ℝ) :=
  ∑ i ∈ Finset.univ.filter (fun i => 3 * m < b i), w i * b i ^ 2

theorem exceptional_nonneg (hw : ∀ i, 0 ≤ w i) (b : Fin N → ℝ) (m : ℝ) :
    0 ≤ exceptional w b m :=
  Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (sq_nonneg _)

theorem exceptional_le_error {b ρ : Fin N → ℝ} {m : ℝ} (hm : 0 ≤ m)
    (hw : ∀ i, 0 ≤ w i) (hr : ∀ i, ρ i ≤ m) :
    exceptional w b m ≤ 4 * Weighted.error w b ρ := by
  unfold exceptional Weighted.error Weighted.sqW
  rw [Finset.sum_filter, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [mul_left_comm (4 : ℝ)]
  split_ifs with h
  · refine mul_le_mul_of_nonneg_left ?_ (hw i)
    have hc : b i ≤ 2 * (b i - 3 / 2 * ρ i) := by linarith only [h, hr i]
    nlinarith only [pow_le_pow_left₀ (by linarith only [hm, h]) hc 2]
  · exact mul_nonneg (hw i) (by positivity)

theorem exceptional_le {m : ℝ} (hm : 0 ≤ m) (hw : ∀ i, 0 ≤ w i)
    (hr : ∀ i, Weighted.rho A i ≤ m) :
    exceptional w (l A w) m ≤ 4 * m * Weighted.traceError A w (T A w) := by
  rw [mul_assoc]
  exact (exceptional_le_error hm hw hr).trans
    (mul_le_mul_of_nonneg_left (Weighted.weighted_error_trace (Tangent.T_symm A w) hw hr)
      (by norm_num))

section Integral

variable {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
variable {weights V X : Ω → Fin N → ℝ}

theorem R_error_integral (hA : A * Aᵀ = 1)
    (hw : ∀ᵐ t ∂ν, ∀ i, 0 ≤ weights t i) (hw1 : ∀ᵐ t ∂ν, ∀ i, weights t i ≤ 1)
    (hi : Integrable (fun t => Weighted.traceError A (weights t) (T A (weights t))) ν) :
    (∫ t, ‖R A (weights t) - Rstar A (weights t)‖ ^ 2 ∂ν) ≤
      ∫ t, Weighted.traceError A (weights t) (T A (weights t)) ∂ν := by
  refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => sq_nonneg _) hi ?_
  filter_upwards [hw, hw1] with t hw' hw1'
  exact R_error_le hA hw' hw1'

theorem exceptional_integral {m : ℝ} (hm : 0 ≤ m) (hr : ∀ i, Weighted.rho A i ≤ m)
    (hw : ∀ᵐ t ∂ν, ∀ i, 0 ≤ weights t i)
    (hi : Integrable (fun t => Weighted.traceError A (weights t) (T A (weights t))) ν) :
    (∫ t, exceptional (weights t) (l A (weights t)) m ∂ν) ≤
      4 * m * ∫ t, Weighted.traceError A (weights t) (T A (weights t)) ∂ν := by
  rw [← integral_const_mul]
  refine integral_mono_of_nonneg ?_ (hi.const_mul _) ?_
  · filter_upwards [hw] with t hw'
    exact exceptional_nonneg hw' _ _
  · filter_upwards [hw] with t hw'
    exact exceptional_le hm hw' hr

private theorem integral_le_linear {f g u : Ω → ℝ} {a b : ℝ}
    (hg : Integrable g ν) (hu : Integrable u ν) (hf : ∀ t, 0 ≤ f t)
    (h : ∀ᵐ t ∂ν, f t ≤ a * g t + b * u t) :
    (∫ t, f t ∂ν) ≤ a * (∫ t, g t ∂ν) + b * (∫ t, u t ∂ν) := by
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_add (hg.const_mul _) (hu.const_mul _)]
  exact integral_mono_of_nonneg (Filter.Eventually.of_forall hf)
    ((hg.const_mul _).add (hu.const_mul _)) h

theorem RDR_integral (hA : A * Aᵀ = 1)
    (h : ∀ᵐ t ∂ν, IsUnit (U A (weights t)))
    (hw : ∀ᵐ t ∂ν, ∀ i, 0 ≤ weights t i) (hw1 : ∀ᵐ t ∂ν, ∀ i, weights t i ≤ 1)
    (hd : ∀ᵐ t ∂ν, ∀ i, |V t i - μ| ≤ 2)
    (hi : Integrable (fun t => Weighted.traceError A (weights t) (T A (weights t))) ν)
    (hq : Integrable (fun t => z (weights t) (V t) μ ⬝ᵥ (F A *ᵥ z (weights t) (V t) μ)) ν) :
    (∫ t, ‖R A (weights t) * D (V t) μ * R A (weights t)‖ ^ 2 ∂ν) ≤
      50 * (∫ t, Weighted.traceError A (weights t) (T A (weights t)) ∂ν) +
      81/8 * ∫ t, z (weights t) (V t) μ ⬝ᵥ (F A *ᵥ z (weights t) (V t) μ) ∂ν := by
  refine integral_le_linear hi hq (fun _ => sq_nonneg _) ?_
  filter_upwards [h, hw, hw1, hd] with t h' hw' hw1' hd'
  exact RDR_sq_le hA h' hw' hw1' hd'

theorem Λ_error_integral (hA : A * Aᵀ = 1)
    (h : ∀ᵐ t ∂ν, IsUnit (U A (weights t)))
    (hw : ∀ᵐ t ∂ν, ∀ i, 0 ≤ weights t i) (hw1 : ∀ᵐ t ∂ν, ∀ i, weights t i ≤ 1)
    (hd : ∀ᵐ t ∂ν, ∀ i, |V t i - μ| ≤ 2)
    (hi : Integrable (fun t => Weighted.traceError A (weights t) (T A (weights t))) ν)
    (hq : Integrable (fun t => z (weights t) (V t) μ ⬝ᵥ (F A *ᵥ z (weights t) (V t) μ)) ν) :
    (∫ t, ‖Λ A (weights t) (V t) - Λstar A (weights t) (V t) μ‖ ^ 2 ∂ν) ≤
      98 * (∫ t, Weighted.traceError A (weights t) (T A (weights t)) ∂ν) +
      81/8 * ∫ t, z (weights t) (V t) μ ⬝ᵥ (F A *ᵥ z (weights t) (V t) μ) ∂ν := by
  refine integral_le_linear hi hq (fun _ => sq_nonneg _) ?_
  filter_upwards [h, hw, hw1, hd] with t h' hw' hw1' hd'
  exact Λ_error_sq_le hA h' hw' hw1' hd'


/-- Bounded measurable coordinates suffice for integrability of the polynomial
term. No smoothness or density assumption on the law is used. -/
theorem quadratic_integrable [IsFiniteMeasure ν] {Y : Ω → Fin N → ℝ}
    (A : Matrix (Fin k) (Fin N) ℝ) (hy : Measurable Y)
    (hb : ∀ᵐ t ∂ν, ∀ i, |Y t i| ≤ 2) :
    Integrable (fun t => Y t ⬝ᵥ (F A *ᵥ Y t)) ν := by
  have hm : Measurable (fun t => Y t ⬝ᵥ (F A *ᵥ Y t)) := by
    unfold mulVec dotProduct
    exact Finset.measurable_fun_sum _ fun i _ =>
      ((measurable_pi_apply i).comp hy).mul (Finset.measurable_fun_sum _ fun j _ =>
        measurable_const.mul ((measurable_pi_apply j).comp hy))
  refine (integrable_const (Weighted.opNorm (F A) * (∑ _ : Fin N, (4 : ℝ)))).mono'
    hm.aestronglyMeasurable ?_
  filter_upwards [hb] with t hb'
  rw [Real.norm_eq_abs, abs_of_nonneg (Weighted.quadratic_nonneg (F_psd _) _)]
  refine (Weighted.quadratic_le_opNorm (F_psd _) _).trans
    (mul_le_mul_of_nonneg_left ?_ (Weighted.opNorm_nonneg _))
  exact Finset.sum_le_sum fun i _ => by nlinarith [abs_le.mp (hb' i)]

theorem z_integrable [IsFiniteMeasure ν] (A : Matrix (Fin k) (Fin N) ℝ)
    (mw : Measurable weights) (mv : Measurable V)
    (hw : ∀ᵐ t ∂ν, ∀ i, 0 ≤ weights t i) (hw1 : ∀ᵐ t ∂ν, ∀ i, weights t i ≤ 1)
    (hd : ∀ᵐ t ∂ν, ∀ i, |V t i - μ| ≤ 2) :
    Integrable (fun t => z (weights t) (V t) μ ⬝ᵥ (F A *ᵥ z (weights t) (V t) μ)) ν := by
  refine quadratic_integrable A (Measurable.of_eval fun i =>
    ((measurable_pi_apply i).comp mw).mul
      (((measurable_pi_apply i).comp mv).sub measurable_const)) ?_
  filter_upwards [hw, hw1, hd] with t hw' hw1' hd' i
  rw [z, abs_mul, abs_of_nonneg (hw' i)]
  exact (mul_le_of_le_one_left (abs_nonneg _) (hw1' i)).trans (hd' i)

theorem R_entry_measurable (A : Matrix (Fin k) (Fin N) ℝ) (mw : Measurable weights)
    (i j : Fin N) : Measurable (fun t => R A (weights t) i j) := by
  simp only [R, rootW, mul_diagonal, diagonal_mul]
  exact ((((measurable_pi_apply i).comp mw).sqrt).mul
    (Weighted.normal_entry_measurable A mw i j)).mul (((measurable_pi_apply j).comp mw).sqrt)

theorem Rstar_entry_measurable (A : Matrix (Fin k) (Fin N) ℝ) (mw : Measurable weights)
    (i j : Fin N) : Measurable (fun t => Rstar A (weights t) i j) := by
  simp only [Rstar, rootW, mul_diagonal, diagonal_mul]
  exact ((((measurable_pi_apply i).comp mw).sqrt).mul measurable_const).mul
    (((measurable_pi_apply j).comp mw).sqrt)

theorem Λ_entry_measurable (A : Matrix (Fin k) (Fin N) ℝ) (mw : Measurable weights)
    (mv : Measurable V) (i j : Fin N) :
    Measurable (fun t => Λ A (weights t) (V t) i j) := by
  simp only [Λ, Matrix.mul_apply, Matrix.sub_apply, diagonal_apply]
  refine Finset.measurable_fun_sum _ fun a _ => Measurable.mul ?_ (R_entry_measurable A mw a j)
  refine Finset.measurable_fun_sum _ fun b _ => Measurable.mul
    (measurable_const.sub (R_entry_measurable A mw i b)) ?_
  by_cases h : b = a
  · subst a
    simp only [ite_true]
    exact (measurable_pi_apply b).comp mv
  · simp [h]

theorem Λstar_entry_measurable (A : Matrix (Fin k) (Fin N) ℝ) (mw : Measurable weights)
    (mv : Measurable V) (μ : ℝ) (i j : Fin N) :
    Measurable (fun t => Λstar A (weights t) (V t) μ i j) := by
  simp only [Λstar, D, diagonal_mul]
  exact (((measurable_pi_apply i).comp mv).sub measurable_const).mul
    (Rstar_entry_measurable A mw i j)

theorem sq_frobenius_measurable {M : Ω → Matrix (Fin N) (Fin N) ℝ}
    (hm : ∀ i j, Measurable (fun t => M t i j)) :
    Measurable (fun t => ‖M t‖ ^ 2) := by
  simp only [frobenius_sq_sum]
  exact Finset.measurable_fun_sum _ fun i _ =>
    Finset.measurable_fun_sum _ fun a _ => (hm a i).pow_const 2

theorem R_error_integrable (hA : A * Aᵀ = 1) (mw : Measurable weights)
    (hw : ∀ᵐ t ∂ν, ∀ i, 0 ≤ weights t i) (hw1 : ∀ᵐ t ∂ν, ∀ i, weights t i ≤ 1)
    (hi : Integrable (fun t => Weighted.traceError A (weights t) (T A (weights t))) ν) :
    Integrable (fun t => ‖R A (weights t) - Rstar A (weights t)‖ ^ 2) ν := by
  refine hi.mono' (sq_frobenius_measurable (M := fun t => R A (weights t) - Rstar A (weights t))
    (fun i j => (R_entry_measurable A mw i j).sub
      (Rstar_entry_measurable A mw i j))).aestronglyMeasurable ?_
  filter_upwards [hw, hw1] with t hw' hw1'
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact R_error_le hA hw' hw1'

theorem Λ_error_integrable [IsFiniteMeasure ν] (hA : A * Aᵀ = 1)
    (mw : Measurable weights) (mv : Measurable V)
    (h : ∀ᵐ t ∂ν, IsUnit (U A (weights t)))
    (hw : ∀ᵐ t ∂ν, ∀ i, 0 ≤ weights t i) (hw1 : ∀ᵐ t ∂ν, ∀ i, weights t i ≤ 1)
    (hd : ∀ᵐ t ∂ν, ∀ i, |V t i - μ| ≤ 2)
    (hi : Integrable (fun t => Weighted.traceError A (weights t) (T A (weights t))) ν) :
    Integrable (fun t => ‖Λ A (weights t) (V t) - Λstar A (weights t) (V t) μ‖ ^ 2) ν := by
  have hq := z_integrable A mw mv hw hw1 hd
  refine ((hi.const_mul 98).add (hq.const_mul (81/8))).mono'
    (sq_frobenius_measurable (M := fun t => Λ A (weights t) (V t) -
      Λstar A (weights t) (V t) μ) (fun i j => (Λ_entry_measurable A mw mv i j).sub
      (Λstar_entry_measurable A mw mv μ i j))).aestronglyMeasurable ?_
  filter_upwards [h, hw, hw1, hd] with t h' hw' hw1' hd'
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact Λ_error_sq_le hA h' hw' hw1' hd'


/-- (projreplace) for R. The trace integrand is definitionally the one in
InverseWeight. The law only needs to stay in the closed cube for this part. -/
theorem projreplace_R (S : Section N k) {J : ℝ}
    (hw : ∀ᵐ t ∂ν, ∀ i, 0 ≤ weights t i) (hw1 : ∀ᵐ t ∂ν, ∀ i, weights t i ≤ 1)
    (hi : Integrable (fun t => Weighted.traceError S.A (weights t) (T S.A (weights t))) ν)
    (hj : (∫ t, Weighted.traceError S.A (weights t) (T S.A (weights t)) ∂ν) ≤ J * S.δ) :
    (∫ t, ‖R S.A (weights t) - Rstar S.A (weights t)‖ ^ 2 ∂ν) ≤ J * S.δ :=
  (R_error_integral S.rows hw hw1 hi).trans hj

theorem badindices (S : Section N k) {J : ℝ}
    (hw : ∀ᵐ t ∂ν, ∀ i, 0 ≤ weights t i)
    (hi : Integrable (fun t => Weighted.traceError S.A (weights t) (T S.A (weights t))) ν)
    (hj : (∫ t, Weighted.traceError S.A (weights t) (T S.A (weights t)) ∂ν) ≤ J * S.δ) :
    (∫ t, exceptional (weights t) (l S.A (weights t)) S.m ∂ν) ≤ 4 * J * S.m * S.δ := by
  exact (exceptional_integral S.m_pos.le S.ρ_le_m hw hi).trans
    ((mul_le_mul_of_nonneg_left hj (mul_nonneg (by norm_num) S.m_pos.le)).trans_eq (by ring))

/-- (projreplace) for Λ with just one centered quadratic moment as analytic input. -/
theorem projreplace_Λ [IsFiniteMeasure ν] (S : Section N k) {J B : ℝ}
    (mw : Measurable weights) (mv : Measurable V)
    (h : ∀ᵐ t ∂ν, IsUnit (U S.A (weights t)))
    (hw : ∀ᵐ t ∂ν, ∀ i, 0 ≤ weights t i) (hw1 : ∀ᵐ t ∂ν, ∀ i, weights t i ≤ 1)
    (hd : ∀ᵐ t ∂ν, ∀ i, |V t i - μ| ≤ 2)
    (hi : Integrable (fun t => Weighted.traceError S.A (weights t) (T S.A (weights t))) ν)
    (hj : (∫ t, Weighted.traceError S.A (weights t) (T S.A (weights t)) ∂ν) ≤ J * S.δ)
    (hb : (∫ t, z (weights t) (V t) μ ⬝ᵥ (F S.A *ᵥ z (weights t) (V t) μ) ∂ν) ≤ B * S.δ) :
    (∫ t, ‖Λ S.A (weights t) (V t) - Λstar S.A (weights t) (V t) μ‖ ^ 2 ∂ν) ≤
      (98 * J + 81/8 * B) * S.δ := by
  refine (Λ_error_integral S.rows h hw hw1 hd hi
    (z_integrable S.A mw mv hw hw1 hd)).trans ?_
  linarith only [hj, hb]

end Integral


/-! Reduction from the smooth variable tests in the paper. Parity plays no role
in (projreplace). The normalization 1/3 bounds both the centered test and
its derivative by one. -/

open Set
open scoped ContDiff

def scalarWeight (t : ℝ) := 1 - t ^ 2
def weightedTest (f : ℝ → ℝ) (t : ℝ) := scalarWeight t * f t
def centeredTest (f : ℝ → ℝ) (μ t : ℝ) :=
  (1/3 : ℝ) * (weightedTest f t - μ * scalarWeight t)

section Tests
local notation "I" => Icc (-1 : ℝ) 1
variable {f : ℝ → ℝ} {t : ℝ}

theorem scalarWeight_nonneg (ht : t ∈ I) : 0 ≤ scalarWeight t := by
  unfold scalarWeight
  nlinarith [ht.1, ht.2]

theorem scalarWeight_deriv (x : ℝ) : HasDerivAt scalarWeight (-2 * x) x := by
  unfold scalarWeight
  convert ((hasDerivAt_id' x).pow 2).const_sub 1 using 1
  ring

theorem weightedTest_diff (hf : DifferentiableOn ℝ f I) :
    DifferentiableOn ℝ (weightedTest f) I :=
  (show Differentiable ℝ scalarWeight from fun x =>
    (scalarWeight_deriv x).differentiableAt).differentiableOn.mul hf

theorem weightedTest_bound (hf : DifferentiableOn ℝ f I)
    (hd : ∀ x ∈ I, |derivWithin (weightedTest f) I x| ≤ 1) (ht : t ∈ I) :
    |weightedTest f t| ≤ scalarWeight t := by
  have hb (x) (hx : x ∈ I) : ‖derivWithin (weightedTest f) I x‖ ≤ 1 := by
    rw [Real.norm_eq_abs]
    exact hd x hx
  have he (x) (hx : x ∈ I) (hz : scalarWeight x = 0) : |weightedTest f t| ≤ |t - x| := by
    have h := (convex_Icc (-1 : ℝ) 1).norm_image_sub_le_of_norm_derivWithin_le
      (weightedTest_diff hf) hb hx ht
    have hz' : weightedTest f x = 0 := by rw [weightedTest, hz, zero_mul]
    rwa [hz', sub_zero, one_mul, Real.norm_eq_abs, Real.norm_eq_abs] at h
  rcases le_total t 0 with hl | hr
  · have h := he (-1) (by norm_num) (by norm_num [scalarWeight])
    rw [abs_of_nonneg (sub_nonneg.mpr ht.1)] at h
    unfold scalarWeight
    nlinarith [ht.1]
  · have h := he 1 (by norm_num) (by norm_num [scalarWeight])
    rw [abs_of_nonpos (sub_nonpos.mpr ht.2)] at h
    unfold scalarWeight
    nlinarith [ht.2]

theorem test_bound (hf : DifferentiableOn ℝ f I)
    (hd : ∀ x ∈ I, |derivWithin (weightedTest f) I x| ≤ 1) (ht : t ∈ I) :
    |f t| ≤ 1 := by
  rcases (scalarWeight_nonneg ht).eq_or_lt with he | hp
  · have ht' : |t| = 1 := by
      unfold scalarWeight at he
      nlinarith [abs_nonneg t, sq_abs t]
    have h := hd t ht
    have hm := (scalarWeight_deriv t).hasDerivWithinAt.mul (hf t ht).hasDerivWithinAt
    change |derivWithin (scalarWeight * f) I t| ≤ 1 at h
    rw [hm.derivWithin (uniqueDiffOn_Icc (by norm_num : (-1 : ℝ) < 1) _ ht),
      ← he, zero_mul, add_zero, abs_mul, abs_mul, ht'] at h
    norm_num at h
    linarith
  · have h := weightedTest_bound hf hd ht
    rw [weightedTest, abs_mul, abs_of_pos hp] at h
    exact le_of_mul_le_mul_left (by rwa [mul_one]) hp

theorem mu_bound (hf : DifferentiableOn ℝ f I)
    (hd : ∀ x ∈ I, |derivWithin (weightedTest f) I x| ≤ 1)
    (hmean : mean (weightedTest f) = μ * mean scalarWeight) : |μ| ≤ 1 := by
  have hend : (-1 : ℝ) < 1 := by norm_num
  have hw : ContinuousOn scalarWeight I := by unfold scalarWeight; fun_prop
  have hp : 0 < mean scalarWeight := by
    apply div_pos _ (by norm_num)
    exact intervalIntegral.integral_pos hend hw
      (fun _ hx => scalarWeight_nonneg (Ioc_subset_Icc_self hx))
      ⟨0, by norm_num, by norm_num [scalarWeight]⟩
  have he : |mean (weightedTest f)| ≤ mean scalarWeight := by
    rw [mean, mean, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    apply div_le_div_of_nonneg_right _ (by norm_num)
    exact (intervalIntegral.abs_integral_le_integral_abs hend.le).trans
      (intervalIntegral.integral_mono_on hend.le
        ((weightedTest_diff hf).continuousOn.abs.intervalIntegrable_of_Icc hend.le)
        (hw.intervalIntegrable_of_Icc hend.le) (fun _ ht => weightedTest_bound hf hd ht))
  rw [hmean, abs_mul, abs_of_pos hp] at he
  exact le_of_mul_le_mul_right (by rwa [one_mul]) hp


theorem centeredTest_smooth {n} (hf : ContDiffOn ℝ n f I) (μ : ℝ) :
    ContDiffOn ℝ n (centeredTest f μ) I := by
  unfold centeredTest weightedTest scalarWeight
  fun_prop

theorem centeredTest_mean (hf : ContinuousOn f I)
    (hmean : mean (weightedTest f) = μ * mean scalarWeight) :
    mean (centeredTest f μ) = 0 := by
  have he : (-1 : ℝ) ≤ 1 := by norm_num
  have hw : ContinuousOn scalarWeight I := by unfold scalarWeight; fun_prop
  have hg : ContinuousOn (weightedTest f) I := hw.mul hf
  have hmw : ContinuousOn (fun x => μ * scalarWeight x) I := continuousOn_const.mul hw
  unfold mean centeredTest
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub (hg.intervalIntegrable_of_Icc he)
      (hmw.intervalIntegrable_of_Icc he),
    intervalIntegral.integral_const_mul]
  unfold mean at hmean
  linarith only [hmean]

theorem centeredTest_bound (hf : DifferentiableOn ℝ f I)
    (hd : ∀ x ∈ I, |derivWithin (weightedTest f) I x| ≤ 1)
    (hμ : |μ| ≤ 1) (ht : t ∈ I) :
    |centeredTest f μ t| ≤ 1 := by
  have hw := scalarWeight_nonneg ht
  have hv : scalarWeight t ≤ 1 := sub_le_self _ (sq_nonneg _)
  have hb : |μ * scalarWeight t| ≤ 1 := by
    rw [abs_mul, abs_of_nonneg hw]
    exact (mul_le_of_le_one_left hw hμ).trans hv
  rw [centeredTest, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1/3)]
  linarith only [hb, hv, weightedTest_bound hf hd ht,
    abs_sub (weightedTest f t) (μ * scalarWeight t)]

theorem centeredTest_deriv (hf : DifferentiableOn ℝ f I)
    (hd : ∀ x ∈ I, |derivWithin (weightedTest f) I x| ≤ 1)
    (hμ : |μ| ≤ 1) (ht : t ∈ I) :
    |derivWithin (centeredTest f μ) I t| ≤ 1 := by
  have ht' : |t| ≤ 1 := abs_le.mpr ht
  have hb : |μ * (-2 * t)| ≤ 2 := by
    rw [abs_mul, abs_mul]
    norm_num
    nlinarith [mul_le_of_le_one_left (abs_nonneg t) hμ]
  have he := (((weightedTest_diff hf) t ht).hasDerivWithinAt.sub
    ((scalarWeight_deriv t).hasDerivWithinAt.const_mul μ)).const_mul (1/3 : ℝ)
  have hh : HasDerivWithinAt (centeredTest f μ)
      (1/3 * (derivWithin (weightedTest f) I t - μ * (-2 * t))) I t := he
  rw [hh.derivWithin (uniqueDiffOn_Icc (by norm_num : (-1 : ℝ) < 1) _ ht),
    abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1/3)]
  linarith only [hb, hd t ht, abs_sub (derivWithin (weightedTest f) I t) (μ * (-2 * t))]

end Tests


def eval (f : Fin N → ℝ → ℝ) (x : Fin N → ℝ) (i : Fin N) := f i (x i)

def tests (f : Fin N → ℝ → ℝ) (μ : ℝ) (i : Fin N) := centeredTest (f i) μ

theorem z_eq (x : Fin N → ℝ) (f : Fin N → ℝ → ℝ) (μ : ℝ) :
    z (Tangent.weight x) (eval f x) μ = (3 : ℝ) • eval (tests f μ) x := by
  ext i
  simp only [z, Tangent.weight, Pi.smul_apply, smul_eq_mul, eval, tests, centeredTest,
    weightedTest, scalarWeight]
  ring

theorem quadratic_z (A : Matrix (Fin k) (Fin N) ℝ) (x : Fin N → ℝ)
    (f : Fin N → ℝ → ℝ) (μ : ℝ) :
    z (Tangent.weight x) (eval f x) μ ⬝ᵥ (F A *ᵥ z (Tangent.weight x) (eval f x) μ) =
      9 * (eval (tests f μ) x ⬝ᵥ (F A *ᵥ eval (tests f μ) x)) := by
  rw [z_eq, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  ring

section VariableTests
local notation "I" => Icc (-1 : ℝ) 1

variable {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
variable {X : Ω → Fin N → ℝ} {f : Fin N → ℝ → ℝ}

theorem weight_nonneg {x : Fin N → ℝ} (hx : ∀ i, |x i| < 1) :
    ∀ i, 0 ≤ Tangent.weight x i := fun i => scalarWeight_nonneg (abs_le.mp (hx i).le)

theorem weight_le_one (x : Fin N → ℝ) : ∀ i, Tangent.weight x i ≤ 1 :=
  fun i => sub_le_self _ (sq_nonneg (x i))

theorem weight_measurable (mx : Measurable X) :
    Measurable (fun t => Tangent.weight (X t)) :=
  Measurable.of_eval fun i => measurable_const.sub (((measurable_pi_apply i).comp mx).pow_const 2)

theorem test_eval_aeMeasurable (mx : Measurable X) (hx : ∀ᵐ t ∂ν, ∀ i, |X t i| < 1)
    (hf : ∀ i, ContinuousOn (f i) I) : AEMeasurable (fun t => eval f (X t)) ν := by
  let g : (Fin N → ℝ) → Fin N → ℝ := fun x i => f i (max (-1) (min 1 (x i)))
  have hc : Continuous g := by
    refine continuous_pi fun i => (hf i).comp_continuous (by fun_prop) ?_
    exact fun x => ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  refine (hc.measurable.comp mx).aemeasurable.congr ?_
  filter_upwards [hx] with t ht
  ext i
  change f i (max (-1) (min 1 (X t i))) = f i (X t i)
  rw [min_eq_right (abs_lt.mp (ht i)).2.le, max_eq_right (abs_lt.mp (ht i)).1.le]

theorem test_z_integrable [IsFiniteMeasure ν] (A : Matrix (Fin k) (Fin N) ℝ)
    (mx : Measurable X) (hx : ∀ᵐ t ∂ν, ∀ i, |X t i| < 1)
    (hf : ∀ i, ContinuousOn (f i) I)
    (hd : ∀ᵐ t ∂ν, ∀ i, |eval f (X t) i - μ| ≤ 2) :
    Integrable (fun t => z (Tangent.weight (X t)) (eval f (X t)) μ ⬝ᵥ
      (F A *ᵥ z (Tangent.weight (X t)) (eval f (X t)) μ)) ν := by
  obtain ⟨V, mv, he⟩ := test_eval_aeMeasurable mx hx hf
  have hb : ∀ᵐ t ∂ν, ∀ i, |V t i - μ| ≤ 2 := by
    filter_upwards [he, hd] with t he' hd'
    rwa [← he']
  refine (z_integrable A (weight_measurable mx) mv (hx.mono fun _ hx' => weight_nonneg hx')
    (Filter.Eventually.of_forall fun _ => weight_le_one _) hb).congr ?_
  filter_upwards [he] with t he'
  rw [he']


theorem eval_bound (hx : ∀ᵐ t ∂ν, ∀ i, |X t i| < 1)
    (hf : ∀ i, DifferentiableOn ℝ (f i) I)
    (hd : ∀ i, ∀ x ∈ I, |derivWithin (weightedTest (f i)) I x| ≤ 1) :
    ∀ᵐ t ∂ν, ∀ i, |eval f (X t) i| ≤ 1 :=
  hx.mono fun _ ht i => test_bound (hf i) (hd i) (abs_le.mp (ht i).le)

theorem mu_bound_of_tests (S : Section N k) (hf : ∀ i, DifferentiableOn ℝ (f i) I)
    (hd : ∀ i, ∀ x ∈ I, |derivWithin (weightedTest (f i)) I x| ≤ 1)
    (hmean : ∀ i, mean (weightedTest (f i)) = μ * mean scalarWeight) : |μ| ≤ 1 := by
  let i : Fin N := ⟨0, S.hk.trans S.hdim⟩
  exact mu_bound (hf i) (hd i) (hmean i)

theorem centered_moment (S : Section N k) {M : ℝ} (hM : 0 ≤ M)
    (hp : (∫ t, eval (tests f μ) (X t) ⬝ᵥ (F S.A *ᵥ eval (tests f μ) (X t)) ∂ν) ≤
      2 * (F S.A).trace + 25 * M * S.δ * Weighted.opNorm (F S.A)) :
    (∫ t, z (Tangent.weight (X t)) (eval f (X t)) μ ⬝ᵥ
      (F S.A *ᵥ z (Tangent.weight (X t)) (eval f (X t)) μ) ∂ν) ≤
        9 * (2 + 25 * M * S.m) * S.δ := by
  simp_rw [quadratic_z]
  rw [integral_const_mul]
  have ht : (F S.A).trace = S.δ := F_trace S.A
  rw [ht] at hp
  have hb := mul_le_mul_of_nonneg_left (F_section S)
    (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 25) hM) S.δ_pos.le)
  linarith only [hp, hb]

theorem Λ_eval_integrable [IsFiniteMeasure ν] (S : Section N k)
    (mx : Measurable X) (hx : ∀ᵐ t ∂ν, ∀ i, |X t i| < 1)
    (hf : ∀ i, ContinuousOn (f i) I)
    (hd : ∀ᵐ t ∂ν, ∀ i, |eval f (X t) i - μ| ≤ 2)
    (hi : Integrable (fun t => Weighted.traceError S.A (Tangent.weight (X t))
      (T S.A (Tangent.weight (X t)))) ν) :
    Integrable (fun t => ‖Λ S.A (Tangent.weight (X t)) (eval f (X t)) -
      Λstar S.A (Tangent.weight (X t)) (eval f (X t)) μ‖ ^ 2) ν := by
  obtain ⟨V, mv, he⟩ := test_eval_aeMeasurable mx hx hf
  have hb : ∀ᵐ t ∂ν, ∀ i, |V t i - μ| ≤ 2 := by
    filter_upwards [he, hd] with t he' hd'
    rwa [← he']
  refine (Λ_error_integrable S.rows (weight_measurable mx) mv
    (hx.mono fun _ ht => (Tangent.open_cube_posDef S.rows ht).isUnit)
    (hx.mono fun _ ht => weight_nonneg ht) (Filter.Eventually.of_forall fun _ => weight_le_one _)
    hb hi).congr ?_
  filter_upwards [he] with t he'
  rw [he']

/-- Section form with the single normalized instance of (polycoordinate). -/
theorem projreplace_of_moment [IsFiniteMeasure ν] (S : Section N k) {J M : ℝ}
    (mx : Measurable X) (hx : ∀ᵐ t ∂ν, ∀ i, |X t i| < 1)
    (hf : ∀ i, ContinuousOn (f i) I)
    (hd : ∀ᵐ t ∂ν, ∀ i, |eval f (X t) i - μ| ≤ 2)
    (hi : Integrable (fun t => Weighted.traceError S.A (Tangent.weight (X t))
      (T S.A (Tangent.weight (X t)))) ν)
    (hj : (∫ t, Weighted.traceError S.A (Tangent.weight (X t))
      (T S.A (Tangent.weight (X t))) ∂ν) ≤ J * S.δ)
    (hM : 0 ≤ M)
    (hp : (∫ t, eval (tests f μ) (X t) ⬝ᵥ (F S.A *ᵥ eval (tests f μ) (X t)) ∂ν) ≤
      2 * (F S.A).trace + 25 * M * S.δ * Weighted.opNorm (F S.A)) :
    (∫ t, ‖Λ S.A (Tangent.weight (X t)) (eval f (X t)) -
      Λstar S.A (Tangent.weight (X t)) (eval f (X t)) μ‖ ^ 2 ∂ν) ≤
      (98 * J + 729/8 * (2 + 25 * M * S.m)) * S.δ := by
  refine (Λ_error_integral S.rows
    (hx.mono fun _ ht => (Tangent.open_cube_posDef S.rows ht).isUnit)
    (hx.mono fun _ ht => weight_nonneg ht) (Filter.Eventually.of_forall fun _ => weight_le_one _)
    hd hi (test_z_integrable S.A mx hx hf hd)).trans ?_
  linarith only [hj, centered_moment S hM hp]

/-- Reduction under the paper's variable-test assumptions. The polynomial
coordinate inequality is needed only for the fixed Schur square F. -/
theorem projreplace_of_polycoordinate [IsFiniteMeasure ν] (S : Section N k) {J M : ℝ}
    (mx : Measurable X) (hx : ∀ᵐ t ∂ν, ∀ i, |X t i| < 1)
    (hf : ∀ i, ContDiffOn ℝ 1 (f i) I)
    (hd : ∀ i, ∀ x ∈ I, |derivWithin (weightedTest (f i)) I x| ≤ 1)
    (hmean : ∀ i, mean (weightedTest (f i)) = μ * mean scalarWeight)
    (hi : Integrable (fun t => Weighted.traceError S.A (Tangent.weight (X t))
      (T S.A (Tangent.weight (X t)))) ν)
    (hj : (∫ t, Weighted.traceError S.A (Tangent.weight (X t))
      (T S.A (Tangent.weight (X t))) ∂ν) ≤ J * S.δ)
    (hM : 0 ≤ M)
    (hp : ∀ p : Fin N → ℝ → ℝ, (∀ i, ContDiffOn ℝ 1 (p i) I) →
      (∀ i, mean (p i) = 0) → (∀ i, ∀ x ∈ I, |p i x| ≤ 1) →
      (∀ i, ∀ x ∈ I, |derivWithin (p i) I x| ≤ 1) →
      (∫ t, eval p (X t) ⬝ᵥ (F S.A *ᵥ eval p (X t)) ∂ν) ≤
        2 * (F S.A).trace + 25 * M * S.δ * Weighted.opNorm (F S.A)) :
    (∫ t, ‖Λ S.A (Tangent.weight (X t)) (eval f (X t)) -
      Λstar S.A (Tangent.weight (X t)) (eval f (X t)) μ‖ ^ 2 ∂ν) ≤
      (98 * J + 729/8 * (2 + 25 * M * S.m)) * S.δ := by
  have hdiff (i) := (hf i).differentiableOn (by simp)
  have hm := mu_bound_of_tests S hdiff hd hmean
  have hbound := (eval_bound hx hdiff hd).mono fun _ ht => D_bound ht hm
  exact projreplace_of_moment S mx hx (fun i => (hf i).continuousOn) hbound hi hj hM
    (hp (tests f μ) (fun i => centeredTest_smooth (hf i) μ)
      (fun i => centeredTest_mean (hf i).continuousOn (hmean i))
      (fun i _ ht => centeredTest_bound (hdiff i) (hd i) hm ht)
      (fun i _ ht => centeredTest_deriv (hdiff i) (hd i) hm ht))


/-- Scalar coordinate derivatives in the fixed Schur-square test. -/
def dEval (g : Fin N → ℝ → ℝ) (x : Fin N → ℝ) (i : Fin N) :=
  derivWithin (g i) I (x i)

def polyD (A : Matrix (Fin k) (Fin N) ℝ) (p u : Fin N → ℝ → ℝ) (x : Fin N → ℝ) :=
  Weighted.polyDiv (Tangent.weight x) x (eval u x) (dEval u x)
    (eval p x) (dEval p x) (P A (Tangent.weight x)) (F A)

theorem weightedTest_deriv {g : ℝ → ℝ} (hg : DifferentiableOn ℝ g I)
    {t : ℝ} (ht : t ∈ I) :
    derivWithin (weightedTest g) I t = scalarWeight t * derivWithin g I t - 2 * t * g t := by
  have h := (scalarWeight_deriv t).hasDerivWithinAt.mul (hg t ht).hasDerivWithinAt
  change derivWithin (scalarWeight * g) I t = _
  rw [h.derivWithin (uniqueDiffOn_Icc (by norm_num : (-1 : ℝ) < 1) _ ht)]
  ring

/-- This form of the primitive identity is exactly Primitives.u_diagonal.
No estimate on the unweighted derivative of u is needed. -/
theorem primitive_bound {g p : ℝ → ℝ} (hg : DifferentiableOn ℝ g I)
    (he : ∀ t ∈ I, scalarWeight t * derivWithin g I t - 2 * t * g t = p t)
    (hp : ∀ t ∈ I, |p t| ≤ 1) {t : ℝ} (ht : t ∈ I) : |g t| ≤ 1 :=
  test_bound hg (fun x hx => by rw [weightedTest_deriv hg hx, he x hx]; exact hp x hx) ht

theorem primitive_deriv_bound {g p : ℝ → ℝ} (hg : DifferentiableOn ℝ g I)
    (he : ∀ t ∈ I, scalarWeight t * derivWithin g I t - 2 * t * g t = p t)
    (hp : ∀ t ∈ I, |p t| ≤ 1) {t : ℝ} (ht : t ∈ I) :
    |scalarWeight t * derivWithin g I t| ≤ 3 := by
  rw [sub_eq_iff_eq_add.mp (he t ht)]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have ht' : |t| ≤ 1 := abs_le.mpr ht
  have hb := mul_le_of_le_one_right (abs_nonneg t) (primitive_bound hg he hp ht)
  linarith only [hp t ht, ht', hb]

/-- Discharge the moment hypothesis using Weighted.polycoordinate. Only the
single divergence integral for F and its primitive enters this estimate. -/
theorem moment_of_divergence [IsProbabilityMeasure ν] (S : Section N k)
    {M : ℝ} {p u : Fin N → ℝ → ℝ}
    (hx : ∀ᵐ t ∂ν, ∀ i, |X t i| < 1)
    (hp : ∀ i, ∀ t ∈ I, |p i t| ≤ 1)
    (hdp : ∀ i, ∀ t ∈ I, |derivWithin (p i) I t| ≤ 1)
    (hu : ∀ i, DifferentiableOn ℝ (u i) I)
    (he : ∀ i, ∀ t ∈ I, scalarWeight t * derivWithin (u i) I t - 2 * t * u i t = p i t)
    (hi : Integrable (fun t => Tangent.Mstar S.A (Tangent.weight (X t))) ν)
    (hM : (∫ t, Tangent.Mstar S.A (Tangent.weight (X t)) ∂ν) ≤ M * S.δ)
    (hid : Integrable (fun t => polyD S.A p u (X t)) ν)
    (hdiv : (∫ t, polyD S.A p u (X t) ∂ν) = 0) :
    (∫ t, eval p (X t) ⬝ᵥ (F S.A *ᵥ eval p (X t)) ∂ν) ≤
      2 * (F S.A).trace + 25 * M * S.δ * Weighted.opNorm (F S.A) := by
  exact Weighted.polycoordinate (ρ := S.ρ) (W := fun t => Tangent.weight (X t))
    (X := X) (V := fun t => eval u (X t)) (dV := fun t => dEval u (X t))
    (Z := fun t => eval p (X t)) (dZ := fun t => dEval p (X t))
    (A := fun t => P S.A (Tangent.weight (X t))) (M := M)
    (F_psd S.A) (Filter.Eventually.of_forall fun _ => Tangent.P_symm _ _)
    (hx.mono fun _ ht => Tangent.PWP (Tangent.open_cube_posDef S.rows ht).isUnit)
    (hx.mono fun _ ht => weight_nonneg ht) (Filter.Eventually.of_forall fun _ => weight_le_one _)
    (hx.mono fun _ ht i => (ht i).le)
    (hx.mono fun _ ht i => he i _ (abs_le.mp (ht i).le))
    (hx.mono fun _ ht i => primitive_bound (hu i) (he i) (hp i) (abs_le.mp (ht i).le))
    (hx.mono fun _ ht i => primitive_deriv_bound (hu i) (he i) (hp i) (abs_le.mp (ht i).le))
    (hx.mono fun _ ht i => hdp i _ (abs_le.mp (ht i).le)) hi hM hid hdiv

/-- Reduction to inverse-weight bounds and a single test of the divergence identity. -/
theorem projreplace_of_divergence [IsProbabilityMeasure ν] (S : Section N k)
    {J M : ℝ} {u : Fin N → ℝ → ℝ}
    (mx : Measurable X) (hx : ∀ᵐ t ∂ν, ∀ i, |X t i| < 1)
    (hf : ∀ i, ContDiffOn ℝ 1 (f i) I)
    (hd : ∀ i, ∀ x ∈ I, |derivWithin (weightedTest (f i)) I x| ≤ 1)
    (hmean : ∀ i, mean (weightedTest (f i)) = μ * mean scalarWeight)
    (hi : Integrable (fun t => Weighted.traceError S.A (Tangent.weight (X t))
      (T S.A (Tangent.weight (X t)))) ν)
    (hj : (∫ t, Weighted.traceError S.A (Tangent.weight (X t))
      (T S.A (Tangent.weight (X t))) ∂ν) ≤ J * S.δ)
    (hiM : Integrable (fun t => Tangent.Mstar S.A (Tangent.weight (X t))) ν)
    (hM : (∫ t, Tangent.Mstar S.A (Tangent.weight (X t)) ∂ν) ≤ M * S.δ)
    (hu : ∀ i, DifferentiableOn ℝ (u i) I)
    (he : ∀ i, ∀ t ∈ I, scalarWeight t * derivWithin (u i) I t - 2 * t * u i t = tests f μ i t)
    (hid : Integrable (fun t => polyD S.A (tests f μ) u (X t)) ν)
    (hdiv : (∫ t, polyD S.A (tests f μ) u (X t) ∂ν) = 0) :
    (∫ t, ‖Λ S.A (Tangent.weight (X t)) (eval f (X t)) -
      Λstar S.A (Tangent.weight (X t)) (eval f (X t)) μ‖ ^ 2 ∂ν) ≤
      (98 * J + 729/8 * (2 + 25 * M * S.m)) * S.δ := by
  have hdiff (i) := (hf i).differentiableOn (by simp)
  have hm := mu_bound_of_tests S hdiff hd hmean
  have hbound := (eval_bound hx hdiff hd).mono fun _ ht => D_bound ht hm
  have hm0 : 0 ≤ M := by
    apply nonneg_of_mul_nonneg_left _ S.δ_pos
    refine le_trans (integral_nonneg_of_ae ?_) hM
    filter_upwards [hx] with t ht
    exact Weighted.sqW_nonneg (weight_nonneg ht) (l S.A (Tangent.weight (X t)))
  exact projreplace_of_moment S mx hx (fun i => (hf i).continuousOn) hbound hi hj hm0
    (moment_of_divergence S hx (fun i _ ht => centeredTest_bound (hdiff i) (hd i) hm ht)
      (fun i _ ht => centeredTest_deriv (hdiff i) (hd i) hm ht) hu he hiM hM hid hdiv)

end VariableTests


/-! Exact hypotheses of the cubic replacement estimate, with the common
constants 2 and 8 in (projreplace), including the transposed test. -/

open scoped MatrixOrder in
theorem psd_entry_sq {Q : Matrix (Fin N) (Fin N) ℝ} (h : Q.PosSemidef)
    (i j : Fin N) : Q i j ^ 2 ≤ Q i i * Q j j := by
  let B := CFC.sqrt Q
  have he : B * Bᵀ = Q := by
    have hs : Bᵀ = B := by
      rw [← conjTranspose_eq_transpose_of_trivial]
      exact (CFC.sqrt_nonneg Q).posSemidef.isHermitian
    rw [hs, CFC.sqrt_mul_sqrt_self Q h.nonneg]
  rw [← he]
  simpa only [Matrix.mul_apply, transpose_apply, sq] using
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun a => B i a) (fun a => B j a)

theorem P_entry_sq (A : Matrix (Fin k) (Fin N) ℝ) (hw : ∀ i, 0 ≤ w i) (i j : Fin N) :
    P A w i j ^ 2 ≤ l A w i * l A w j :=
  psd_entry_sq (Tangent.P_psd A hw) i j

theorem P₀_entry_sq (S : Section N k) (i j : Fin N) :
    S.P i j ^ 2 ≤ S.ρ i * S.ρ j :=
  psd_entry_sq (show S.P.PosSemidef by
    simpa [Section.P] using Matrix.posSemidef_conjTranspose_mul_self S.A) i j

theorem P₀_row_sq (S : Section N k) (i : Fin N) :
    ∑ j, S.P i j ^ 2 = S.ρ i :=
  projection_row_sq S.projection_symm S.projection_sq i

theorem R_entry_le (h : IsUnit (U A w)) (hw : ∀ i, 0 ≤ w i) (i j : Fin N) :
    |R A w i j| ≤ 2 * Real.sqrt (w i * l A w i * (w j * l A w j)) :=
  (R_entry h hw i j).trans (le_mul_of_one_le_left (Real.sqrt_nonneg _) (by norm_num))

theorem R_row_col_le (h : IsUnit (U A w)) (hw : ∀ i, 0 ≤ w i) (i : Fin N) :
    ∑ j, (R A w i j ^ 2 + R A w j i ^ 2) ≤ 8 * (w i * l A w i) := by
  rw [R_row_col h hw]
  exact mul_le_mul_of_nonneg_right (by norm_num) (mul_nonneg (hw i) (Tangent.l_nonneg A hw i))

theorem Λ_row_col_le (h : IsUnit (U A w)) (hw : ∀ i, 0 ≤ w i)
    (hv : ∀ i, |v i| ≤ 1) (i : Fin N) :
    ∑ j, (Λ A w v i j ^ 2 + Λ A w v j i ^ 2) ≤ 8 * (w i * l A w i) :=
  (Λ_row_col h hw hv i).trans
    (mul_le_mul_of_nonneg_right (by norm_num) (mul_nonneg (hw i) (Tangent.l_nonneg A hw i)))

theorem Λ_transpose_entry (h : IsUnit (U A w)) (hw : ∀ i, 0 ≤ w i)
    (hv : ∀ i, |v i| ≤ 1) (i j : Fin N) :
    |(Λ A w v)ᵀ i j| ≤ 2 * Real.sqrt (w i * l A w i * (w j * l A w j)) := by
  rw [transpose_apply, mul_comm (w i * l A w i)]
  exact Λ_entry h hw hv j i

theorem Λ_transpose_row_col (h : IsUnit (U A w)) (hw : ∀ i, 0 ≤ w i)
    (hv : ∀ i, |v i| ≤ 1) (i : Fin N) :
    ∑ j, ((Λ A w v)ᵀ i j ^ 2 + (Λ A w v)ᵀ j i ^ 2) ≤ 8 * (w i * l A w i) := by
  simp only [transpose_apply, add_comm ((Λ A w v) _ i ^ 2)]
  exact Λ_row_col_le h hw hv i

theorem transpose_error (Y Y' : Matrix (Fin N) (Fin N) ℝ) :
    ‖Yᵀ - Y'ᵀ‖ ^ 2 = ‖Y - Y'‖ ^ 2 := by
  rw [← transpose_sub, frobenius_norm_transpose]


theorem Rstar_entry (A : Matrix (Fin k) (Fin N) ℝ) (hw : ∀ i, 0 ≤ w i)
    (i j : Fin N) :
    Rstar A w i j = Real.sqrt (w i * w j) * (3/2 * (Aᵀ * A) i j) := by
  rw [Rstar, rootW, mul_diagonal, diagonal_mul, Pstar, Matrix.smul_apply,
    smul_eq_mul, Real.sqrt_mul (hw i)]
  ring

theorem Λstar_entry (A : Matrix (Fin k) (Fin N) ℝ) (hw : ∀ i, 0 ≤ w i)
    (v : Fin N → ℝ) (μ : ℝ) (i j : Fin N) :
    Λstar A w v μ i j =
      (v i - μ) * (Real.sqrt (w i * w j) * (3/2 * (Aᵀ * A) i j)) := by
  rw [Λstar, D, diagonal_mul, Rstar_entry A hw]

theorem Λ_diag_error (h : IsUnit (U A w)) (hw : ∀ i, 0 ≤ w i)
    (v : Fin N → ℝ) (μ : ℝ) (i : Fin N) :
    Λ A w v i i - (v i - μ) * w i * l A w i = -(R A w * D v μ * R A w) i i := by
  rw [Λ_eq h hw v μ, Matrix.sub_apply, D, diagonal_mul, R_diag A hw]
  ring

/-! The compression itself can be used in the diagonal estimate after
(projreplace). The following two bounds avoid a second triangle inequality. -/
section Compression
variable {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsFiniteMeasure ν]
variable {weights V X : Ω → Fin N → ℝ} {f : Fin N → ℝ → ℝ}

theorem RDR_integrable (hA : A * Aᵀ = 1) (mw : Measurable weights) (mv : Measurable V)
    (h : ∀ᵐ t ∂ν, IsUnit (U A (weights t)))
    (hw : ∀ᵐ t ∂ν, ∀ i, 0 ≤ weights t i) (hw1 : ∀ᵐ t ∂ν, ∀ i, weights t i ≤ 1)
    (hd : ∀ᵐ t ∂ν, ∀ i, |V t i - μ| ≤ 2)
    (hi : Integrable (fun t => Weighted.traceError A (weights t) (T A (weights t))) ν) :
    Integrable (fun t => ‖R A (weights t) * D (V t) μ * R A (weights t)‖ ^ 2) ν := by
  have hm (i j : Fin N) :
      Measurable (fun t => (R A (weights t) * D (V t) μ * R A (weights t)) i j) := by
    simp only [D, Matrix.mul_apply, diagonal_apply]
    refine Finset.measurable_fun_sum _ fun a _ => Measurable.mul ?_ (R_entry_measurable A mw a j)
    refine Finset.measurable_fun_sum _ fun b _ => (R_entry_measurable A mw i b).mul ?_
    by_cases hba : b = a
    · subst a
      simp only [ite_true]
      exact ((measurable_pi_apply b).comp mv).sub measurable_const
    · simp [hba]
  have hq := z_integrable A mw mv hw hw1 hd
  refine ((hi.const_mul 50).add (hq.const_mul (81/8))).mono'
    (sq_frobenius_measurable (M := fun t => R A (weights t) * D (V t) μ * R A (weights t))
      hm).aestronglyMeasurable ?_
  filter_upwards [h, hw, hw1, hd] with t h' hw' hw1' hd'
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact RDR_sq_le hA h' hw' hw1' hd'

theorem RDR_of_moment (S : Section N k) {J M : ℝ}
    (mx : Measurable X) (hx : ∀ᵐ t ∂ν, ∀ i, |X t i| < 1)
    (hf : ∀ i, ContinuousOn (f i) (Icc (-1) 1))
    (hd : ∀ᵐ t ∂ν, ∀ i, |eval f (X t) i - μ| ≤ 2)
    (hi : Integrable (fun t => Weighted.traceError S.A (Tangent.weight (X t))
      (T S.A (Tangent.weight (X t)))) ν)
    (hj : (∫ t, Weighted.traceError S.A (Tangent.weight (X t))
      (T S.A (Tangent.weight (X t))) ∂ν) ≤ J * S.δ)
    (hM : 0 ≤ M)
    (hp : (∫ t, eval (tests f μ) (X t) ⬝ᵥ (F S.A *ᵥ eval (tests f μ) (X t)) ∂ν) ≤
      2 * (F S.A).trace + 25 * M * S.δ * Weighted.opNorm (F S.A)) :
    (∫ t, ‖R S.A (Tangent.weight (X t)) * D (eval f (X t)) μ *
      R S.A (Tangent.weight (X t))‖ ^ 2 ∂ν) ≤
        (50 * J + 729/8 * (2 + 25 * M * S.m)) * S.δ := by
  refine (RDR_integral S.rows
    (hx.mono fun _ ht => (Tangent.open_cube_posDef S.rows ht).isUnit)
    (hx.mono fun _ ht => weight_nonneg ht) (Filter.Eventually.of_forall fun _ => weight_le_one _)
    hd hi (test_z_integrable S.A mx hx hf hd)).trans ?_
  linarith only [hj, centered_moment S hM hp]

end Compression

end CubeSections.Projection

