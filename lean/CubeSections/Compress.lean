-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeSections.Geometry
public import CubeSections.AW
public import CubeSections.MZero
@[expose] public section
noncomputable section
namespace CubeSections.Compress

open Matrix MeasureTheory Tangent Cutoff LinearIdentity
open scoped Matrix ContDiff Matrix.Norms.Frobenius

/-! §8, compression of the normal correction.

For a unit vector v, put z = AWv, D = I − (3/2)U and let Eₚ denote the
average T-quadratic form of D^p z. If y is the mean squared length of z
and x = E₀ − (3/2)y, Cauchy–Schwarz gives x² ≤ E₀ E₁ and E₁² ≤ E₀ E₂.
Since E₀ ≤ 1, this yields x² ≤ E₂ + 3yE₁. We can now sum using (det-AW)
and the Gram moments. Only the compressed average is diagonalized. -/

variable {N k d : ℕ}

theorem absorb {x y L : ℝ} (h : x ^ 2 ≤ (x + 3/2 * y) * L) :
    x ^ 2 ≤ L ^ 2 + 3 * y * L := by
  nlinarith only [h, sq_nonneg (x - L)]

open scoped MatrixOrder in
theorem trace_prod_nonneg {H K : Matrix (Fin N) (Fin N) ℝ}
    (hH : H.PosSemidef) (hK : K.PosSemidef) : 0 ≤ (H * K).trace := by
  let R := CFC.sqrt K
  have hs : Rᵀ = R := by
    rw [← conjTranspose_eq_transpose_of_trivial]
    exact (CFC.sqrt_nonneg K).posSemidef.isHermitian
  have hr : R * R = K := CFC.sqrt_mul_sqrt_self K hK.nonneg
  have hp := hH.conjTranspose_mul_mul_same R
  rw [conjTranspose_eq_transpose_of_trivial, hs] at hp
  rw [← hr, ← Matrix.mul_assoc, trace_mul_comm, ← Matrix.mul_assoc]
  exact hp.trace_nonneg

theorem complement_psd {R : Matrix (Fin N) (Fin d) ℝ} (hR : Rᵀ * R = 1) :
    (1 - R * Rᵀ).PosSemidef := by
  have hp := Matrix.posSemidef_conjTranspose_mul_self (1 - R * Rᵀ)
  rw [conjTranspose_eq_transpose_of_trivial, transpose_sub, transpose_one, transpose_mul,
    transpose_transpose, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one,
    Matrix.mul_assoc R Rᵀ, ← Matrix.mul_assoc Rᵀ, hR, Matrix.one_mul, sub_self, sub_zero] at hp
  exact hp

theorem trace_compress_le {R : Matrix (Fin N) (Fin d) ℝ} (hR : Rᵀ * R = 1)
    {F : Matrix (Fin N) (Fin N) ℝ} (hF : F.PosSemidef) :
    (Rᵀ * F * R).trace ≤ F.trace := by
  have h := trace_prod_nonneg hF (complement_psd hR)
  rw [Matrix.mul_sub, Matrix.mul_one, trace_sub, ← Matrix.mul_assoc, trace_mul_comm (F * R),
    ← Matrix.mul_assoc, sub_nonneg] at h
  exact h

theorem column_form (R : Matrix (Fin N) (Fin d) ℝ) (H : Matrix (Fin N) (Fin N) ℝ)
    (i : Fin d) : (Rᵀ * H * R) i i = R.col i ⬝ᵥ (H *ᵥ R.col i) := by
  rw [Matrix.mul_assoc, Matrix.mul_apply]
  rfl

theorem col_unit {R : Matrix (Fin N) (Fin d) ℝ} (hR : Rᵀ * R = 1) (i : Fin d) :
    R.col i ⬝ᵥ R.col i = 1 := by
  change (Rᵀ * R) i i = 1
  rw [hR, one_apply_eq]

theorem frobenius_diagonalize {H : Matrix (Fin d) (Fin d) ℝ} (hs : H.IsHermitian) :
    ∃ O : Matrix (Fin d) (Fin d) ℝ, Oᵀ * O = 1 ∧
      ‖H‖ ^ 2 = ∑ i, (Oᵀ * H * O) i i ^ 2 := by
  let O : Matrix (Fin d) (Fin d) ℝ := hs.eigenvectorUnitary
  have ho : Oᵀ * O = 1 := by
    rw [← conjTranspose_eq_transpose_of_trivial]
    exact Unitary.coe_star_mul_self hs.eigenvectorUnitary
  refine ⟨O, ho, ?_⟩
  let a := hs.eigenvalues
  have he : H = O * diagonal a * Oᵀ := by
    rw [← conjTranspose_eq_transpose_of_trivial]
    exact hs.spectral_theorem
  have ht : Hᵀ = H := by rw [← conjTranspose_eq_transpose_of_trivial]; exact hs
  have hd : Oᵀ * H * O = diagonal a := by
    rw [he, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ho, Matrix.one_mul, Matrix.mul_assoc,
      ho, Matrix.mul_one]
  have hf : ‖H‖ ^ 2 = (H * Hᵀ).trace := by simpa using Matrix.frobenius_norm_sq_eq_trace H
  rw [hf, ht, hd, he, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc _ Oᵀ O,
    ho, Matrix.mul_one, Matrix.mul_assoc O (diagonal _), diagonal_mul_diagonal,
    trace_mul_comm, ← Matrix.mul_assoc, ho, Matrix.one_mul, trace_diagonal]
  simp only [diagonal_apply_eq, sq]

section Pointwise

variable {A : Matrix (Fin k) (Fin N) ℝ} {x : Fin N → ℝ}

/-- Relative error of U around its reference value. -/
def D (A : Matrix (Fin k) (Fin N) ℝ) (x : Fin N → ℝ) :=
  (1 : Matrix (Fin k) (Fin k) ℝ) - (3/2 : ℝ) • U A (weight x)

def Z (A : Matrix (Fin k) (Fin N) ℝ) (x : Fin N → ℝ) := A * W (weight x)

def energy (A : Matrix (Fin k) (Fin N) ℝ) (x : Fin N → ℝ) (v : Fin N → ℝ) (p : ℕ) :=
  let z := D A x ^ p *ᵥ (Z A x *ᵥ v)
  z ⬝ᵥ (T A (weight x) *ᵥ z)

theorem D_symm (A : Matrix (Fin k) (Fin N) ℝ) (x : Fin N → ℝ) :
    (D A x)ᵀ = D A x := by
  simp only [D, U, W, transpose_sub, transpose_one, transpose_smul, transpose_mul,
    transpose_transpose, diagonal_transpose, Matrix.mul_assoc]

theorem TD (h : IsUnit (U A (weight x))) :
    T A (weight x) * D A x = T A (weight x) - (3/2 : ℝ) • (1 : Matrix (Fin k) (Fin k) ℝ) := by
  rw [D, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul, TU h]

theorem commute_DT (h : IsUnit (U A (weight x))) :
    Commute (D A x) (T A (weight x)) := by
  change D A x * _ = _ * D A x
  rw [TD h, D, Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul, UT h]

theorem pullback (B : Matrix (Fin k) (Fin N) ℝ) (H : Matrix (Fin k) (Fin k) ℝ)
    (v : Fin N → ℝ) :
    (B *ᵥ v) ⬝ᵥ (H *ᵥ (B *ᵥ v)) = v ⬝ᵥ ((Bᵀ * H * B) *ᵥ v) := by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec v, vecMul_transpose]

theorem W_le (x v : Fin N → ℝ) : v ⬝ᵥ (W (weight x) *ᵥ v) ≤ v ⬝ᵥ v := by
  refine Finset.sum_le_sum fun i _ => ?_
  rw [W, mulVec_diagonal]
  nlinarith only [mul_nonneg (sub_nonneg.mpr (weight_le_one x i)) (sq_nonneg (v i))]

theorem U_le (hA : A * Aᵀ = 1) (x : Fin N → ℝ) (z : Fin k → ℝ) :
    z ⬝ᵥ (U A (weight x) *ᵥ z) ≤ z ⬝ᵥ z := by
  have hh := W_le x (Aᵀ *ᵥ z)
  rw [pullback, transpose_transpose] at hh
  apply hh.trans
  calc
    _ = z ⬝ᵥ ((A * Aᵀ) *ᵥ z) := by
      rw [← mulVec_mulVec, dotProduct_mulVec z, mulVec_transpose]
    _ ≤ _ := by rw [hA, one_mulVec]

theorem contract (hA : A * Aᵀ = 1) (h : IsUnit (U A (weight x))) (z : Fin k → ℝ) :
    (D A x *ᵥ z) ⬝ᵥ (T A (weight x) *ᵥ (D A x *ᵥ z)) ≤ z ⬝ᵥ (T A (weight x) *ᵥ z) := by
  have hd : (D A x)ᵀ * T A (weight x) * D A x =
      T A (weight x) - (3/2 : ℝ) • (1 : Matrix (Fin k) (Fin k) ℝ) - (3/2 : ℝ) • D A x := by
    rw [D_symm, (commute_DT h).eq, TD h, Matrix.sub_mul, Matrix.smul_mul,
      Matrix.one_mul, TD h]
  rw [pullback, hd]
  simp only [D, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul]
  have hz : 0 ≤ z ⬝ᵥ z := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  linarith only [hz, U_le hA x z]

theorem energy_nonneg (A : Matrix (Fin k) (Fin N) ℝ) (hx : ∀ i, |x i| < 1)
    (v : Fin N → ℝ) (p : ℕ) : 0 ≤ energy A x v p :=
  quad_nonneg (T_psd A (weight_nonneg (cube_sq hx))) _

theorem energy_zero (A : Matrix (Fin k) (Fin N) ℝ) (x v : Fin N → ℝ) :
    energy A x v 0 = v ⬝ᵥ (WPW A x *ᵥ v) := by
  simp only [energy, pow_zero, one_mulVec, pullback, Z, WPW, P, W, transpose_mul,
    diagonal_transpose, Matrix.mul_assoc]

theorem energy_le (hA : A * Aᵀ = 1) (hx : ∀ i, |x i| < 1)
    (v : Fin N → ℝ) (p : ℕ) : energy A x v p ≤ v ⬝ᵥ v := by
  have hu := (open_cube_posDef hA hx).isUnit
  induction p with
  | zero =>
    rw [energy_zero]
    exact (quad_le (B_psd hu (weight_nonneg (cube_sq hx))) v).trans (W_le x v)
  | succ p ih =>
    apply le_trans _ ih
    simp only [energy, pow_succ', ← mulVec_mulVec]
    exact contract hA hu _

/-- The matrix for the p-th energy is T times an even power of D. -/
def kernel (A : Matrix (Fin k) (Fin N) ℝ) (x : Fin N → ℝ) (p : ℕ) :=
  (D A x ^ p)ᵀ * T A (weight x) * D A x ^ p

theorem kernel_eq (h : IsUnit (U A (weight x))) (p : ℕ) :
    kernel A x p = T A (weight x) * D A x ^ (p + p) := by
  rw [kernel, transpose_pow, D_symm, ((commute_DT h).pow_left p).eq, Matrix.mul_assoc, pow_add]

theorem kernel_psd (A : Matrix (Fin k) (Fin N) ℝ) (hx : ∀ i, |x i| < 1) (p : ℕ) :
    (kernel A x p).PosSemidef := by
  rw [kernel, ← conjTranspose_eq_transpose_of_trivial]
  exact (T_psd A (weight_nonneg (cube_sq hx))).conjTranspose_mul_mul_same _

theorem energy_kernel (A : Matrix (Fin k) (Fin N) ℝ) (x v : Fin N → ℝ) (p : ℕ) :
    energy A x v p = (Z A x *ᵥ v) ⬝ᵥ (kernel A x p *ᵥ (Z A x *ᵥ v)) :=
  pullback _ _ _

theorem gram_dominates (A : Matrix (Fin k) (Fin N) ℝ) (hx : ∀ i, |x i| < 1) :
    (U A (weight x) - Z A x * (Z A x)ᵀ).PosSemidef := by
  have hw : (W (weight x) - W (weight x) * W (weight x)).PosSemidef := by
    rw [W, diagonal_mul_diagonal, diagonal_sub]
    apply posSemidef_diagonal_iff.mpr
    intro i
    nlinarith only [mul_nonneg (weight_nonneg (cube_sq hx) i)
      (sub_nonneg.mpr (weight_le_one x i))]
  simpa only [U, Z, W, transpose_mul, diagonal_transpose, conjTranspose_eq_transpose_of_trivial,
    Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc] using hw.mul_mul_conjTranspose_same A

/-- Sum the energies over any orthonormal family, before integration. -/
theorem sum_energy_le (hA : A * Aᵀ = 1) (hx : ∀ i, |x i| < 1)
    {R : Matrix (Fin N) (Fin d) ℝ} (hR : Rᵀ * R = 1) (p : ℕ) :
    (∑ i, energy A x (R.col i) p) ≤ (D A x ^ (p + p)).trace := by
  have hp := kernel_psd A hx p
  have hu := (open_cube_posDef hA hx).isUnit
  have hz := hp.conjTranspose_mul_mul_same (Z A x)
  rw [conjTranspose_eq_transpose_of_trivial] at hz
  have ht := trace_prod_nonneg hp (gram_dominates A hx)
  rw [Matrix.mul_sub, trace_sub, sub_nonneg, ← Matrix.mul_assoc _ (Z A x),
    trace_mul_comm (kernel A x p * Z A x), ← Matrix.mul_assoc] at ht
  have he : (kernel A x p * U A (weight x)).trace = (D A x ^ (p + p)).trace := by
    rw [kernel_eq hu, trace_mul_comm, ← Matrix.mul_assoc, UT hu, Matrix.one_mul]
  rw [he] at ht
  refine le_trans ?_ ((trace_compress_le hR hz).trans ht)
  refine le_of_eq (Finset.sum_congr rfl fun i _ => ?_)
  rw [diag_apply, column_form, energy_kernel, pullback]

end Pointwise

/-- Cauchy–Schwarz for three scalar integrands forming a positive 2 × 2 matrix.
Only the three entries of that matrix have to be integrable. -/
theorem integral_cs {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {a b c : Ω → ℝ}
    (ha : Integrable a μ) (hb : Integrable b μ) (hc : Integrable c μ)
    (h₀ : 0 ≤ᵐ[μ] a) (h₁ : 0 ≤ᵐ[μ] c)
    (h : ∀ᵐ w ∂μ, b w ^ 2 ≤ a w * c w) :
    (∫ w, b w ∂μ) ^ 2 ≤ (∫ w, a w ∂μ) * ∫ w, c w ∂μ := by
  have hp (t : ℝ) : 0 ≤ (∫ w, a w ∂μ) * (t * t) +
      (2 * (∫ w, b w ∂μ)) * t + (∫ w, c w ∂μ) := by
    have hi : Integrable (fun w => a w * (t * t) + 2 * b w * t) μ :=
      (ha.mul_const _).add ((hb.const_mul _).mul_const _)
    rw [← integral_mul_const, ← integral_const_mul, ← integral_mul_const,
      ← integral_add (ha.mul_const _) ((hb.const_mul _).mul_const _), ← integral_add hi hc]
    apply integral_nonneg_of_ae
    filter_upwards [h₀, h₁, h] with w hw hv he
    change 0 ≤ a w at hw
    change 0 ≤ c w at hv
    change 0 ≤ a w * (t * t) + 2 * b w * t + c w
    rcases hw.eq_or_lt with hh | hh
    · rw [← hh, zero_mul] at he
      have hz : b w = 0 := by nlinarith only [he]
      simpa only [← hh, hz, zero_mul, mul_zero, zero_add] using hv
    · by_contra! ht
      nlinarith only [mul_neg_of_pos_of_neg hh ht, he, sq_nonneg (a w * t + b w)]
  have hd := discrim_le_zero hp
  unfold discrim at hd
  linarith only [hd]

section Average

variable (S : Section N k)

/-- The entrywise average in the linear identity. -/
def M : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j => ∫ z, WPW S.A (S.X z) i j ∂S.law

/-- The p = 0, 1, 2 cases are the mean T-energy of z, Dz and D²z. -/
def avgEnergy (v : Fin N → ℝ) (p : ℕ) :=
  ∫ w, energy S.A (S.X w) v p ∂S.law

theorem M_symm : (M S)ᵀ = M S := by
  ext i j
  simp only [M, Matrix.of_apply, transpose_apply]
  apply integral_congr_ae
  filter_upwards with w
  have he : (WPW S.A (S.X w))ᵀ = WPW S.A (S.X w) := by
    simp only [WPW, transpose_mul, P_symm, W, diagonal_transpose, Matrix.mul_assoc]
  exact congrFun (congrFun he i) j

theorem avgEnergy_zero (v : Fin N → ℝ) : avgEnergy S v 0 = v ⬝ᵥ (M S *ᵥ v) := by
  have hi (i j : Fin N) := ((integrable_WPW S i j).const_mul (v i)).mul_const (v j)
  have he (H : Matrix (Fin N) (Fin N) ℝ) :
      v ⬝ᵥ (H *ᵥ v) = ∑ i, ∑ j, v i * H i j * v j := by
    simp only [mulVec, dotProduct, Finset.mul_sum, mul_assoc]
  simp only [avgEnergy, energy_zero, he, M, of_apply]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => hi i j)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ (fun j _ => hi i j)]
  simp only [integral_mul_const, integral_const_mul]

theorem Z_quad (A : Matrix (Fin k) (Fin N) ℝ) (x v : Fin N → ℝ) :
    (Z A x *ᵥ v) ⬝ᵥ (Z A x *ᵥ v) =
      (weight x * v) ⬝ᵥ ((Aᵀ * A) *ᵥ (weight x * v)) := by
  have he : W (weight x) *ᵥ v = weight x * v := by ext i; rw [W, mulVec_diagonal]; rfl
  rw [Z, ← mulVec_mulVec, he, ← mulVec_mulVec, dotProduct_mulVec (weight x * v),
    vecMul_transpose]

theorem M₀_quad (v : Fin N → ℝ) : v ⬝ᵥ (AW.M₀ S *ᵥ v) =
    ∫ w, (Z S.A (S.X w) *ᵥ v) ⬝ᵥ (Z S.A (S.X w) *ᵥ v) ∂S.law := by
  simp only [AW.M₀_quad, Z_quad, Section.P]

theorem integrable_Z_quad (v : Fin N → ℝ) :
    Integrable (fun w => (Z S.A (S.X w) *ᵥ v) ⬝ᵥ (Z S.A (S.X w) *ᵥ v)) S.law := by
  simp only [Z_quad]
  exact AW.integrable_form S (fun w => weight (S.X w)) (AW.integrable_M₀_entry S) v

section Smooth

open scoped Matrix.Norms.Operator

theorem smooth_D (A : Matrix (Fin k) (Fin N) ℝ) (x : Fin N → ℝ) :
    ContDiffAt ℝ ∞ (D A) x :=
  contDiffAt_const.sub ((smooth_U A x).const_smul (3/2 : ℝ))

private theorem smooth_apply {x : Fin N → ℝ} {f : (Fin N → ℝ) → Matrix (Fin k) (Fin k) ℝ}
    {v : (Fin N → ℝ) → Fin k → ℝ} (hf : ContDiffAt ℝ ∞ f x) (hv : ContDiffAt ℝ ∞ v x) :
    ContDiffAt ℝ ∞ (fun y => f y *ᵥ v y) x := by
  apply contDiffAt_pi.mpr
  intro i
  simp only [mulVec, dotProduct]
  exact ContDiffAt.sum fun j _ => (smooth_entry hf i j).mul (contDiffAt_pi.mp hv j)

theorem continuousAt_energy {A : Matrix (Fin k) (Fin N) ℝ} {x : Fin N → ℝ}
    (hu : IsUnit (U A (weight x))) (v : Fin N → ℝ) (p : ℕ) :
    ContinuousAt (fun y => energy A y v p) x := by
  have hz : ContDiffAt ℝ ∞ (fun y => Z A y *ᵥ v) x := by
    simp only [Z, ← mulVec_mulVec]
    apply contDiffAt_pi.mpr
    intro i
    simp only [mulVec, dotProduct]
    exact ContDiffAt.sum fun j _ => contDiffAt_const.mul
      (contDiffAt_pi.mp (smooth_mulVec (smooth_W x) (v := fun _ => v) contDiffAt_const) j)
  have hd := smooth_apply ((smooth_D A x).pow p) hz
  apply ContDiffAt.continuousAt (𝕜 := ℝ) (n := ∞)
  simp only [energy, dotProduct]
  exact ContDiffAt.sum fun i _ => (contDiffAt_pi.mp hd i).mul
    (contDiffAt_pi.mp (smooth_apply (smooth_T hu) hd) i)

theorem integrable_trace_D (p : ℕ) :
    Integrable (fun w => (D S.A (S.X w) ^ p).trace) S.law := by
  have ht : Continuous (fun x => (D S.A x ^ p).trace) := by
    apply continuous_iff_continuousAt.mpr
    intro x
    exact (ContDiffAt.sum fun i _ => smooth_entry ((smooth_D S.A x).pow p) i i).continuousAt
  exact S.integral_continuous (ht.comp S.X_cont)

end Smooth

theorem integrable_energy (v : Fin N → ℝ) (p : ℕ) :
    Integrable (fun w => energy S.A (S.X w) v p) S.law := by
  refine (integrable_const (v ⬝ᵥ v)).mono' (ae_meas S.measurable_X (ae_unit S)
    (fun _ hu => continuousAt_energy hu v p)) ?_
  filter_upwards [S.ae_open] with w hw
  rw [Real.norm_eq_abs, abs_of_nonneg (energy_nonneg _ hw _ _)]
  exact energy_le S.rows hw v p

theorem avgEnergy_nonneg (v : Fin N → ℝ) (p : ℕ) : 0 ≤ avgEnergy S v p :=
  integral_nonneg_of_ae (S.ae_open.mono fun _ hx => energy_nonneg S.A hx v p)

theorem avgEnergy_le (v : Fin N → ℝ) (p : ℕ) : avgEnergy S v p ≤ v ⬝ᵥ v := by
  have h := integral_mono_ae (integrable_energy S v p) (integrable_const (v ⬝ᵥ v))
    (S.ae_open.mono fun _ hx => energy_le S.rows hx v p)
  rwa [integral_const, probReal_univ, one_smul] at h

theorem sum_avgEnergy_le {R : Matrix (Fin N) (Fin d) ℝ} (hR : Rᵀ * R = 1) (p : ℕ) :
    (∑ i, avgEnergy S (R.col i) p) ≤ ∫ w, (D S.A (S.X w) ^ (p + p)).trace ∂S.law := by
  have hi (i : Fin d) (_ : i ∈ Finset.univ) := integrable_energy S (R.col i) p
  unfold avgEnergy
  rw [← integral_finsetSum _ hi]
  exact integral_mono_ae (integrable_finsetSum _ hi) (integrable_trace_D S _)
    (S.ae_open.mono fun _ hx => sum_energy_le S.rows hx hR p)

theorem mixed_energy {A : Matrix (Fin k) (Fin N) ℝ} {x : Fin N → ℝ}
    (hx : ∀ i, |x i| < 1) (v : Fin N → ℝ) (p : ℕ) :
    ((Z A x *ᵥ v) ⬝ᵥ ((T A (weight x) * D A x ^ p) *ᵥ (Z A x *ᵥ v))) ^ 2 ≤
      energy A x v 0 * energy A x v p := by
  rw [← mulVec_mulVec]
  simpa only [energy, pow_zero, one_mulVec] using
    mixed_sq_le (T_psd A (weight_nonneg (cube_sq hx)))
      (Z A x *ᵥ v) (D A x ^ p *ᵥ (Z A x *ᵥ v))

theorem energy_ae_nonneg (v : Fin N → ℝ) (p : ℕ) :
    0 ≤ᵐ[S.law] fun w => energy S.A (S.X w) v p :=
  S.ae_open.mono fun _ hx => energy_nonneg S.A hx v p

/-- The second use of Cauchy–Schwarz converts a square of an expectation
to an energy with doubled exponent. -/
theorem avgEnergy_sq_le (v : Fin N → ℝ) (p : ℕ) :
    avgEnergy S v p ^ 2 ≤ avgEnergy S v 0 * avgEnergy S v (p + p) := by
  apply integral_cs (integrable_energy S v 0) (integrable_energy S v p)
    (integrable_energy S v (p + p)) (energy_ae_nonneg S v 0) (energy_ae_nonneg S v (p + p))
  filter_upwards [S.ae_open] with w hx
  rw [energy_kernel _ _ _ p, kernel_eq (open_cube_posDef S.rows hx).isUnit]
  exact mixed_energy hx v (p + p)

/-- The first use of Cauchy–Schwarz keeps the full T-energy on the right. -/
theorem difference_sq_le (v : Fin N → ℝ) :
    (avgEnergy S v 0 - 3/2 * (v ⬝ᵥ (AW.M₀ S *ᵥ v))) ^ 2 ≤
      avgEnergy S v 0 * avgEnergy S v 1 := by
  have hi := integrable_energy S v 0
  have hj := (integrable_Z_quad S v).const_mul (3/2 : ℝ)
  rw [M₀_quad, avgEnergy, ← integral_const_mul, ← integral_sub hi hj]
  apply integral_cs hi (hi.sub' hj) (integrable_energy S v 1)
    (energy_ae_nonneg S v 0) (energy_ae_nonneg S v 1)
  filter_upwards [S.ae_open] with w hx
  have h := mixed_energy hx v 1 (A := S.A)
  rw [pow_one, TD (open_cube_posDef S.rows hx).isUnit, sub_mulVec, smul_mulVec,
    one_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul] at h
  simpa only [energy, pow_zero, one_mulVec] using h

theorem deviation_sq_le (v : Fin N → ℝ) (hv : v ⬝ᵥ v = 1) :
    (v ⬝ᵥ ((M S - (3/2 : ℝ) • AW.M₀ S) *ᵥ v)) ^ 2 ≤
      avgEnergy S v 2 + 3 * (v ⬝ᵥ (AW.M₀ S *ᵥ v)) * avgEnergy S v 1 := by
  rw [sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul, ← avgEnergy_zero]
  have h₂ : avgEnergy S v 1 ^ 2 ≤ avgEnergy S v 2 := by
    refine (avgEnergy_sq_le S v 1).trans ?_
    exact mul_le_of_le_one_left (avgEnergy_nonneg S v 2) ((avgEnergy_le S v 0).trans_eq hv)
  refine le_trans (absorb (L := avgEnergy S v 1) (y := v ⬝ᵥ (AW.M₀ S *ᵥ v)) ?_)
    (add_le_add h₂ le_rfl)
  rw [sub_add_cancel]
  exact difference_sq_le S v

end Average

section Compression

variable (S : Section N k)

/-- Apply (det-AW) only to the second term. The F term costs its trace
because the mean energy is at most one on unit vectors. -/
theorem deviation_unit (hm : S.m < 1/2) (v : Fin N → ℝ)
    (hv : v ⬝ᵥ v = 1) (hk : S.A *ᵥ v = 0) :
    (v ⬝ᵥ ((M S - (3/2 : ℝ) • AW.M₀ S) *ᵥ v)) ^ 2 ≤
      avgEnergy S v 2 + 12/5 * S.m * avgEnergy S v 1 + 3/5 * (v ⬝ᵥ (AW.F S *ᵥ v)) := by
  have h := AW.det_AW_separate S hm v hk
  rw [hv, mul_one] at h
  have hf := mul_le_of_le_one_right (quad_nonneg (AW.F_psd S hm) v)
    ((avgEnergy_le S v 1).trans_eq hv)
  apply (deviation_sq_le S v hv).trans
  linarith only [hf, mul_le_mul_of_nonneg_right h (avgEnergy_nonneg S v 1)]

theorem sum_deviation_le (hm : S.m < 1/2) {R : Matrix (Fin N) (Fin d) ℝ}
    (hR : Rᵀ * R = 1) (hk : S.A * R = 0) :
    (∑ i, (Rᵀ * (M S - (3/2 : ℝ) • AW.M₀ S) * R) i i ^ 2) ≤
      (∫ w, (D S.A (S.X w) ^ 4).trace ∂S.law) +
        12/5 * S.m * (∫ w, (D S.A (S.X w) ^ 2).trace ∂S.law) +
        3/5 * (AW.F S).trace := by
  have h (i : Fin d) :
      (Rᵀ * (M S - (3/2 : ℝ) • AW.M₀ S) * R) i i ^ 2 ≤
        avgEnergy S (R.col i) 2 + 12/5 * S.m * avgEnergy S (R.col i) 1 +
        3/5 * (Rᵀ * AW.F S * R) i i := by
    rw [column_form, column_form]
    apply deviation_unit S hm _ (col_unit hR i)
    rw [← col_mul_eq_mulVec_col, hk]
    rfl
  apply (Finset.sum_le_sum fun i _ => h i).trans
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  exact add_le_add (add_le_add (sum_avgEnergy_le S hR 2)
    (mul_le_mul_of_nonneg_left (sum_avgEnergy_le S hR 1)
      (mul_nonneg (by norm_num) S.m_pos.le)))
    (mul_le_mul_of_nonneg_left (trace_compress_le hR (AW.F_psd S hm)) (by norm_num))

theorem correction_hermitian :
    (S.Qᵀ * (M S - (3/2 : ℝ) • AW.M₀ S) * S.Q).IsHermitian := by
  have hs : (AW.M₀ S)ᵀ = AW.M₀ S := by
    rw [← conjTranspose_eq_transpose_of_trivial]
    exact (AW.M₀_psd S).isHermitian
  simp only [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial, transpose_mul,
    transpose_transpose, transpose_sub, transpose_smul, M_symm, hs, Matrix.mul_assoc]

/-- Diagonalize only the compressed mean. We never split the spectrum of U. -/
theorem compression_raw (hm : S.m < 1/2) :
    ‖S.Qᵀ * (M S - (3/2 : ℝ) • AW.M₀ S) * S.Q‖ ^ 2 ≤
      (∫ w, (D S.A (S.X w) ^ 4).trace ∂S.law) +
        12/5 * S.m * (∫ w, (D S.A (S.X w) ^ 2).trace ∂S.law) +
        3/5 * (AW.F S).trace := by
  obtain ⟨O, ho, he⟩ := frobenius_diagonalize (correction_hermitian S)
  have hr : (S.Q * O)ᵀ * (S.Q * O) = 1 := by
    rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc S.Qᵀ, S.Q_orth, Matrix.one_mul, ho]
  have hk : S.A * (S.Q * O) = 0 := by rw [← Matrix.mul_assoc, S.Q_ker, Matrix.zero_mul]
  rw [he]
  simpa only [transpose_mul, Matrix.mul_assoc] using sum_deviation_le S hm hr hk

theorem D_eq (A : Matrix (Fin k) (Fin N) ℝ) (x : Fin N → ℝ) :
    D A x = (-3/2 : ℝ) • MomentTest.V A x := by
  unfold D MomentTest.V
  module

theorem trace_D_eq (A : Matrix (Fin k) (Fin N) ℝ) (x : Fin N → ℝ) (p : ℕ) :
    (D A x ^ p).trace = (-3/2 : ℝ) ^ p * (MomentTest.V A x ^ p).trace := by
  rw [D_eq, smul_pow, trace_smul, smul_eq_mul]

/-- Constant for the difference between the averaged normal correction and (3/2) M₀. -/
def constant (m₀ : ℝ) : ℝ :=
  81/16 * MomentTest.fourthConstant m₀ +
    24/5 * (2 / (1 - Real.sqrt (2*m₀)) + 1/2)^2 +
    6 * (2 / (1 - Real.sqrt (2*m₀)))^2

theorem constant_pos {m₀ : ℝ} (hm₀ : 0 ≤ m₀) : 0 < constant m₀ := by
  unfold constant MomentTest.fourthConstant
  positivity

/-- §8, first part of (det-M), in the section's own orthonormal coordinates. -/
theorem compression {m₀ : ℝ} (hm : S.m ≤ m₀) (h₀ : m₀ < 1/2) :
    ‖S.Qᵀ * (M S - (3/2 : ℝ) • MZero.M₀ S) * S.Q‖ ^ 2 ≤
      constant m₀ * S.m * S.δ := by
  rw [← show AW.M₀ S = MZero.M₀ S from rfl]
  refine (compression_raw S (hm.trans_lt h₀)).trans ?_
  simp only [trace_D_eq, integral_const_mul]
  refine (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left (MomentTest.gram_fourth S hm h₀) (by norm_num))
    (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (MomentTest.gram_second S hm h₀) (by norm_num))
      (mul_nonneg (by norm_num) S.m_pos.le)))
    (mul_le_mul_of_nonneg_left (AW.F_trace_le S hm h₀) (by norm_num))).trans_eq ?_
  unfold constant
  ring

/-- Using the fixed-projection approximation finishes (det-M). -/
def detMConstant (m₀ : ℝ) : ℝ := 2 * constant m₀ + 9/2 * MZero.constant m₀

theorem detMConstant_pos {m₀ : ℝ} (hm₀ : 0 ≤ m₀) : 0 < detMConstant m₀ :=
  add_pos (mul_pos (by norm_num) (constant_pos hm₀))
    (mul_pos (by norm_num) (MZero.constant_pos m₀))

/-- Equation (det-M) with the WPW integral from the linear identity. -/
theorem det_M {m₀ : ℝ} (hm : S.m ≤ m₀) (h₀ : m₀ < 1/2) :
    ‖S.Qᵀ * (M S - (2/15 : ℝ) • diagonal S.ρ) * S.Q‖ ^ 2 ≤
      detMConstant m₀ * S.m * S.δ := by
  refine (MZero.normal_correction_le S hm h₀ (M S)).trans ?_
  have h := mul_le_mul_of_nonneg_left (compression S hm h₀) (by norm_num : (0 : ℝ) ≤ 2)
  exact (add_le_add h (le_refl ((9/2 * MZero.constant m₀) * S.m * S.δ))).trans_eq (by
    unfold detMConstant
    ring)

end Compression

end CubeSections.Compress
