-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeSections.Primitives
public import CubeSections.Covariance
public import CubeSections.Tangent
@[expose] public section
noncomputable section
open Matrix MeasureTheory Real Set Filter
open scoped Matrix ENNReal
namespace CubeSections.Section
variable {N k : ℕ} (S : Section N k)

def frame := Primitives.sectionFrame S.A S.coord
def Q : Matrix (Fin N) (Fin (N-k)) ℝ := Matrix.toEuclideanLin.symm S.frame.toLinearMap
def law : Measure (E (N-k)) := (volume S.K)⁻¹ • volume.restrict S.K
def X (x : E (N-k)) : Fin N → ℝ := (S.embed x).ofLp

instance : IsProbabilityMeasure S.law where
  measure_univ := by
    have hn : volume S.K ≠ 0 := (measureReal_ne_zero_iff S.compact.measure_lt_top.ne).mp S.vol_pos.ne'
    rw [law, smul_apply, smul_eq_mul, Measure.restrict_apply_univ,
      ENNReal.inv_mul_cancel hn S.compact.measure_lt_top.ne]

theorem law_integral (f : E (N-k) → ℝ) :
    (∫ z, f z ∂S.law) = (∫ z in S.K, f z) / S.vol := by
  rw [law, integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul, div_eq_inv_mul]
  rfl

theorem measurable_X : Measurable S.X :=
  (PiLp.continuous_ofLp 2 _ |>.comp S.continuous_embed).measurable

theorem ae_open : ∀ᵐ x ∂S.law, ∀ i, |S.X x i| < 1 := by
  apply Measure.ae_smul_measure
  filter_upwards [Primitives.ae_open_cube S.frame] with x hx
  exact fun i => abs_lt.mpr (hx i)

theorem X_ker (x : E (N-k)) : S.A *ᵥ S.X x = 0 := by
  have h := (S.coord x).property
  change S.A.toEuclideanLin (S.embed x) = 0 at h
  exact congrArg WithLp.ofLp h

theorem trace_cov : S.cov.trace = ∫ x, ‖x‖^2 ∂S.law := by
  have hi (i : Fin (N-k)) : IntegrableOn (fun x : E (N-k) => x i ^ 2) S.K :=
    ContinuousOn.integrableOn_compact S.compact (by fun_prop)
  rw [S.law_integral]
  simp_rw [EuclideanSpace.real_norm_sq_eq]
  rw [integral_finsetSum _ (fun i _ => hi i), Finset.sum_div]
  simp [Matrix.trace, cov, sq]

theorem D_identity : S.D = N - 3 * ∫ x, (S.X x ⬝ᵥ S.X x) ∂S.law := by
  rw [D, S.trace_cov]
  congr 2
  apply integral_congr_ae
  filter_upwards with x
  rw [← S.embed_norm x, EuclideanSpace.real_norm_sq_eq]
  simp [X, dotProduct, sq]

theorem Q_lin : S.Q.toEuclideanLin = S.frame.toLinearMap :=
  Matrix.toEuclideanLin.apply_symm_apply _

theorem Q_apply (x : E (N-k)) : S.Q *ᵥ x.ofLp = S.X x := by
  exact congrArg WithLp.ofLp (LinearMap.congr_fun S.Q_lin x)

theorem Q_orth : S.Qᵀ * S.Q = 1 := by
  apply Matrix.toEuclideanLin.injective
  change Matrix.toLpLin 2 2 (S.Qᵀ * S.Q) = Matrix.toLpLin 2 2 1
  rw [Matrix.toLpLin_mul 2 2 2, Matrix.toLpLin_one]
  change S.Qᵀ.toEuclideanLin.comp S.Q.toEuclideanLin = LinearMap.id
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
    S.Q_lin]
  apply LinearMap.ext
  intro x
  apply ext_inner_left ℝ
  intro y
  rw [LinearMap.comp_apply, LinearMap.id_apply, LinearMap.adjoint_inner_right]
  exact S.frame.inner_map_map y x

theorem Q_ker : S.A * S.Q = 0 := by
  apply Matrix.toEuclideanLin.injective
  rw [map_zero]
  change Matrix.toLpLin 2 2 (S.A * S.Q) = 0
  rw [Matrix.toLpLin_mul 2 2 2]
  change S.A.toEuclideanLin.comp S.Q.toEuclideanLin = 0
  rw [S.Q_lin]
  exact LinearMap.ext fun x => (S.coord x).property

theorem Q_projection : S.Q * S.Qᵀ = 1 - S.Aᵀ * S.A :=
  Tangent.section_frame_projection S.rows S.Q_orth S.Q_ker (Nat.add_sub_of_le S.hdim.le)

def region : Set (Fin (N-k) → ℝ) := {x | ∀ i, |(S.Q *ᵥ x) i| ≤ 1}

theorem K_region : WithLp.ofLp ⁻¹' S.region = S.K := by
  ext x
  change (∀ i, |(S.Q *ᵥ x.ofLp) i| ≤ 1) ↔ _
  rw [S.Q_apply]
  rfl

theorem law_eq_region (f : (Fin (N-k) → ℝ) → ℝ) :
    (∫ z, f z.ofLp ∂S.law) = (∫ x in S.region, f x) / S.vol := by
  rw [S.law_integral, ← S.K_region]
  congr 1
  exact (PiLp.volume_preserving_ofLp (Fin (N-k))).setIntegral_preimage_emb
    (MeasurableEquiv.toLp 2 _).symm.measurableEmbedding f S.region

end CubeSections.Section
