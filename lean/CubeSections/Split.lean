-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeSections.Geometry
@[expose] public section
noncomputable section

namespace CubeSections.Split

open MeasureTheory Matrix
open scoped Matrix RealInnerProductSpace

variable {N k : ℕ} (S : Section N k)

/-- The normal vector with prescribed image under the row matrix. -/
def lift (y : E k) : E N := S.Aᵀ.toEuclideanLin y

/-- Coordinates along the kernel of the row matrix and its orthogonal complement. -/
def join (x : E (N-k)) (y : E k) : E N := S.embed x + lift S y

@[simp] theorem A_embed (x : E (N-k)) : S.A.toEuclideanLin (S.embed x) = 0 :=
  (S.coord x).property

@[simp] theorem A_lift (y : E k) : S.A.toEuclideanLin (lift S y) = y := by
  change ((Matrix.toLpLin 2 2 S.A).comp (Matrix.toLpLin 2 2 S.Aᵀ)) y = y
  rw [← Matrix.toLpLin_mul, S.rows, Matrix.toLpLin_one, LinearMap.id_apply]

@[simp] theorem A_join (x : E (N-k)) (y : E k) :
    S.A.toEuclideanLin (join S x y) = y := by
  rw [join, map_add, A_embed, A_lift, zero_add]

@[simp] theorem join_zero (x : E (N-k)) : join S x 0 = S.embed x := by
  rw [join, lift, map_zero, add_zero]

theorem inner_lift (z : E N) (y : E k) :
    ⟪z, lift S y⟫ = ⟪S.A.toEuclideanLin z, y⟫ := by
  rw [lift, ← Matrix.conjTranspose_eq_transpose_of_trivial,
    Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right]

theorem inner_embed_lift (x : E (N-k)) (y : E k) :
    ⟪S.embed x, lift S y⟫ = 0 := by
  rw [inner_lift, A_embed, inner_zero_left]

@[simp] theorem norm_lift (y : E k) : ‖lift S y‖ = ‖y‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← real_inner_self_eq_norm_sq, inner_lift, A_lift, real_inner_self_eq_norm_sq]

theorem norm_join_sq (x : E (N-k)) (y : E k) :
    ‖join S x y‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
  simp only [join, sq,
    norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ (inner_embed_lift S x y),
    S.embed_norm, norm_lift]

/-- With the Euclidean product norm, the coordinate map is a linear isometry. -/
def joinIsometry : WithLp 2 (E (N-k) × E k) →ₗᵢ[ℝ] E N where
  toLinearMap :=
    let e := (LinearMap.ker S.A.toEuclideanLin).subtype.comp S.coord.toLinearEquiv.toLinearMap
    (e.coprod S.Aᵀ.toEuclideanLin).comp (WithLp.linearEquiv 2 ℝ _).toLinearMap
  norm_map' p := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [WithLp.prod_norm_sq_eq_of_L2]
    exact norm_join_sq S p.fst p.snd

/-- Equal dimensions give surjectivity without a choice of coordinates on the normal space. -/
def joinEquiv : WithLp 2 (E (N-k) × E k) ≃ₗᵢ[ℝ] E N :=
  (joinIsometry S).toLinearIsometryEquiv (by
    rw [(WithLp.linearEquiv 2 ℝ (E (N-k) × E k)).finrank_eq, Module.finrank_prod,
      finrank_euclideanSpace_fin, finrank_euclideanSpace_fin, finrank_euclideanSpace_fin]
    exact Nat.sub_add_cancel S.hdim.le)

@[simp] theorem joinEquiv_apply (p : WithLp 2 (E (N-k) × E k)) :
    joinEquiv S p = join S p.fst p.snd := rfl

/-- The same coordinates on the ordinary product, for use with product measure. -/
def joinMeasurableEquiv : (E (N-k) × E k) ≃ᵐ E N :=
  (MeasurableEquiv.toLp 2 _).trans (joinEquiv S).toMeasurableEquiv

@[simp] theorem joinMeasurableEquiv_apply (p : E (N-k) × E k) :
    joinMeasurableEquiv S p = join S p.1 p.2 := rfl

theorem measurableEmbedding_join :
    MeasurableEmbedding (fun p : E (N-k) × E k => join S p.1 p.2) :=
  (joinMeasurableEquiv S).measurableEmbedding

theorem measurePreserving_join :
    MeasurePreserving (fun p : E (N-k) × E k => join S p.1 p.2) volume volume :=
  (joinEquiv S).measurePreserving.comp (WithLp.volume_preserving_toLp (E (N-k)) (E k))

theorem integrable_join_iff (F : E N → ℝ) :
    Integrable (fun p : E (N-k) × E k => F (join S p.1 p.2)) ↔ Integrable F :=
  (measurePreserving_join S).integrable_comp_emb (measurableEmbedding_join S) (g := F)

/-- Orthogonal change of variables with unit volume factor, for arbitrary real integrands. -/
theorem integral_join (F : E N → ℝ) :
    (∫ z : E N, F z) = ∫ p : E (N-k) × E k, F (join S p.1 p.2) :=
  ((measurePreserving_join S).integral_comp (measurableEmbedding_join S) F).symm

/-- Integrate along each affine section first, then in the normal variable. -/
theorem integral_join_fubini (F : E N → ℝ) (hF : Integrable F) :
    (∫ z : E N, F z) = ∫ y : E k, ∫ x : E (N-k), F (join S x y) :=
  (integral_join S F).trans (integral_prod_symm _ ((integrable_join_iff S F).mpr hF))

theorem continuous_lift : Continuous (lift S) :=
  S.Aᵀ.toEuclideanLin.continuous_of_finiteDimensional

theorem continuous_join : Continuous (fun p : E (N-k) × E k => join S p.1 p.2) :=
  (S.continuous_embed.comp continuous_fst).add ((continuous_lift S).comp continuous_snd)

theorem weight_join (s : ℝ) (x : E (N-k)) (y : E k) :
    S.weight s (join S x y) = Real.exp (-‖y‖ ^ 2 / (2 * s)) := by
  rw [Section.weight, A_join]

theorem norm_le_norm_join (x : E (N-k)) (y : E k) : ‖x‖ ≤ ‖join S x y‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), norm_join_sq]
  exact le_add_of_nonneg_right (sq_nonneg _)

/-- Pull back a restricted integral, without imposing measurability on the set. -/
theorem setIntegral_join (F : E N → ℝ) (D : Set (E N)) :
    (∫ z in D, F z) =
      ∫ p in {p : E (N-k) × E k | join S p.1 p.2 ∈ D}, F (join S p.1 p.2) :=
  ((measurePreserving_join S).setIntegral_preimage_emb (measurableEmbedding_join S) F D).symm

theorem integrableOn_join_iff (F : E N → ℝ) (D : Set (E N)) :
    IntegrableOn (fun p : E (N-k) × E k => F (join S p.1 p.2))
      {p | join S p.1 p.2 ∈ D} ↔ IntegrableOn F D :=
  (measurePreserving_join S).integrableOn_comp_preimage (measurableEmbedding_join S)
    (f := F) (s := D)

end CubeSections.Split
