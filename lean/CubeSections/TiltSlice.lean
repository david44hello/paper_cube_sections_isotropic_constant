-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeSections.Geometry
public import CubeSections.Slice
public import CubeSections.Split
public import CubeSections.Tilt
@[expose] public section
noncomputable section
namespace CubeSections.TiltSlice

open MeasureTheory Set Filter Real CubeSections.Tilt
open scoped Topology ENNReal

variable {N k q : ℕ} {s : ℝ}

/-! Regroup the appended coordinates by row. This makes the q variables in
one scalar sum a single block. -/

def pack (N k q : ℕ) : (E N × (Fin k → E q)) ≃L[ℝ] E (N + q*k) :=
  let e : E (N + q*k) ≃ₗ[ℝ] E N × (Fin k → E q) :=
    { toFun := fun z => (original z, fun j => WithLp.toLp 2 fun a => z (extra N a j))
      invFun := fun p => Tilt.join p.1 (fun a => WithLp.toLp 2 fun j => p.2 j a)
      left_inv := fun z => join_coords z
      right_inv := by
        rintro ⟨x, y⟩
        apply Prod.ext
        · exact original_join _ _
        · ext j a
          exact append_extra _ _ _ _
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  e.symm.toContinuousLinearEquiv

@[simp] theorem original_pack (x : E N) (y : Fin k → E q) :
    original (pack N k q (x,y)) = x := original_join _ _

@[simp] theorem pack_extra (x : E N) (y : Fin k → E q) (a : Fin q) (j : Fin k) :
    pack N k q (x,y) (extra N a j) = y j a := append_extra _ _ _ _

def blocks (k q : ℕ) : Set (Fin k → E q) := univ.pi (fun _ => cube q)

theorem preimage_cube (N k q : ℕ) :
    pack N k q ⁻¹' cube (N+q*k) = cube N ×ˢ blocks k q := by
  ext ⟨x,y⟩
  simp only [mem_preimage, mem_cube_iff, original_pack, mem_prod, blocks, mem_univ_pi]
  change (_ ∧ ∀ a j, |pack N k q (x,y) (extra N a j)| ≤ 1) ↔
    (_ ∧ ∀ j a, |y j a| ≤ 1)
  simp only [pack_extra]
  exact and_congr_right fun _ => forall_comm

theorem blocks_vol (k q : ℕ) : volume.real (blocks k q) = (2:ℝ)^(q*k) := by
  rw [Measure.real, blocks, volume_pi_pi, ENNReal.toReal_prod]
  rw [Finset.prod_const, ← Measure.real, cube_vol, Finset.card_univ, Fintype.card_fin, pow_mul]
/-- Regrouping the coordinates preserves volume. Haar uniqueness reduces the
normalization to the volume of the cube. -/
theorem measurePreserving_pack (N k q : ℕ) :
    MeasurePreserving (pack N k q) volume volume := by
  let e := pack N k q
  let μ := Measure.map e volume
  have hpi : Measure.IsAddHaarMeasure (volume : Measure (Fin k → E q)) :=
    Measure.pi.isAddHaarMeasure (fun _ : Fin k => (volume : Measure (E q)))
  have hp : Measure.IsAddHaarMeasure (volume : Measure (E N × (Fin k → E q))) :=
    Measure.prod.instIsAddHaarMeasure (volume : Measure (E N)) (volume : Measure (Fin k → E q))
  have : Measure.IsAddHaarMeasure μ := e.isAddHaarMeasure_map volume
  refine ⟨e.continuous.measurable, ?_⟩
  change μ = volume
  have he := Measure.isAddLeftInvariant_eq_smul μ volume
  have hv : μ.real (cube (N+q*k)) = (2:ℝ)^(N+q*k) := by
    rw [Measure.real, show μ = Measure.map (pack N k q) volume from rfl,
      Measure.map_apply e.continuous.measurable cube_closed.measurableSet, preimage_cube,
      ← Measure.real, Measure.volume_eq_prod, measureReal_prod_prod, cube_vol, blocks_vol, pow_add]
  let c := Measure.addHaarScalarFactor μ volume
  have hc : (c : ℝ) = 1 := by
    have h : μ.real (cube (N+q*k)) = (c:ℝ) * volume.real (cube (N+q*k)) := by
      conv => lhs; rw [he]
      simp [Measure.real, c]
    rw [hv, cube_vol] at h
    exact mul_right_cancel₀ (by positivity : (2:ℝ)^(N+q*k) ≠ 0) (by rw [← h, one_mul])
  have hc' : c = 1 := by exact_mod_cast hc
  change μ = c • volume at he
  rw [hc', one_smul] at he
  exact he

theorem integral_pack {F : E (N+q*k) → ℝ} (hF : IntegrableOn F (cube _)) :
    (∫ z in cube (N+q*k), F z) =
      ∫ x in cube N, ∫ y in blocks k q, F (pack N k q (x,y)) := by
  have he : MeasurableEmbedding (pack N k q) :=
    (pack N k q).toHomeomorph.toMeasurableEquiv.measurableEmbedding
  have hi := ((measurePreserving_pack N k q).integrableOn_comp_preimage he).mpr hF
  rw [← (measurePreserving_pack N k q).setIntegral_preimage_emb he]
  rw [preimage_cube, Measure.volume_eq_prod] at hi ⊢
  exact setIntegral_prod (F ∘ pack N k q) hi

theorem integral_blocks (f : Fin k → E q → ℝ) :
    (∫ y in blocks k q, ∏ j, f j (y j)) = ∏ j, ∫ u in cube q, f j u := by
  rw [blocks, volume_pi, Measure.restrict_pi_pi]
  exact integral_fintype_prod_eq_prod (E := fun _ => E q) f

def rowSum (s : ℝ) (u : E q) : ℝ := √(3*s/q) * ∑ a, u a

variable (S : Section N k)

theorem normal_pack (hs : 0 ≤ s) (hq : 0 < q) (x : E N) (y : Fin k → E q) (j : Fin k) :
    (enlarged S hs q).A.toEuclideanLin (pack N k q (x,y)) j =
      (S.A.toEuclideanLin x j + rowSum s (y j)) / √(1+3*s) := by
  rw [enlarged_A S hs hq, matrix_apply, original_pack]
  simp only [noise, rowSum, copyVec, WithLp.ofLp_toLp, pack_extra]

/-- The full product identity before taking the width of a tube to zero. -/
theorem integral_product (hs : 0 ≤ s) (hq : 0 < q) (F : E N → ℝ) (H : Fin k → ℝ → ℝ)
    (hi : IntegrableOn (fun z => (∏ j, H j (√(1+3*s) *
        (enlarged S hs q).A.toEuclideanLin z j)) * F (original z)) (cube _)) :
    (∫ z in cube (N+q*k), (∏ j, H j (√(1+3*s) *
        (enlarged S hs q).A.toEuclideanLin z j)) * F (original z)) =
      ∫ x in cube N, (∏ j, ∫ u in cube q, H j (S.A.toEuclideanLin x j + rowSum s u)) * F x := by
  have hc : √(1+3*s) ≠ 0 := by positivity
  rw [integral_pack hi]
  apply integral_congr_ae
  filter_upwards with x
  simp only [normal_pack S hs hq, mul_div_cancel₀ _ hc, original_pack]
  rw [integral_mul_const]
  exact congrArg (· * F x) (integral_blocks (fun j u => H j (S.A.toEuclideanLin x j + rowSum s u)))

theorem continuous_original :
    Continuous (original : E (N+q*k) → E N) :=
  continuous_fst.comp (pack N k q).symm.continuous

/-- A single added row at positive smoothing time, with the row normalization
of the enlarged matrix included. The row integral uses unnormalized volume. -/
def smoothRow (s r : ℝ) (q : ℕ) (b : ℝ) : ℝ :=
  ∫ u in cube q, exp (-((b + rowSum s u) / √(1+3*s))^2 / (2*r))

theorem integral_weight (hs : 0 ≤ s) (hq : 0 < q) (r : ℝ) {F : E N → ℝ}
    (hF : ContinuousOn F (cube N)) :
    (∫ z in cube (N+q*k), (enlarged S hs q).weight r z * F (original z)) =
    ∫ x in cube N, (∏ j, smoothRow s r q (S.A.toEuclideanLin x j)) * F x := by
  let T := enlarged S hs q
  let H := fun (_ : Fin k) (t : ℝ) => exp (-(t / √(1+3*s))^2 / (2*r))
  have hc : √(1+3*s) ≠ 0 := by positivity
  have he (z : E (N+q*k)) :
      T.weight r z = ∏ j, H j (√(1+3*s) * T.A.toEuclideanLin z j) := by
    simp only [H, mul_div_cancel_left₀ _ hc, ← Real.exp_sum, ← Finset.sum_div,
      Finset.sum_neg_distrib, Section.weight, EuclideanSpace.real_norm_sq_eq]
  have hA := T.A.toEuclideanLin.continuous_of_finiteDimensional
  have hw : Continuous (T.weight r) := by unfold Section.weight; fun_prop
  have hi := (hw.continuousOn.mul (hF.comp continuous_original.continuousOn
    (show MapsTo (original : E (N+q*k) → E N) (cube _) (cube N) from
      fun z hz => (mem_cube_iff z).mp hz |>.1))).integrableOn_compact (μ := volume) cube_compact
  change (∫ z in cube _, T.weight r z * F (original z)) = _
  change IntegrableOn (fun z => T.weight r z * F (original z)) (cube _) at hi
  simp only [he] at hi ⊢
  exact integral_product S hs hq F H hi

/-! A cube in the normal space tests all rows at once. -/

def box (k : ℕ) (r : ℝ) : Set (E k) := {y | ∀ j, y j ∈ Icc (-r) r}

theorem box_compact (k : ℕ) (r : ℝ) : IsCompact (box k r) := by
  have he : box k r = WithLp.toLp 2 '' (univ.pi fun _ : Fin k => Icc (-r) r) := by
    ext y
    constructor
    · exact fun h => ⟨y.ofLp, mem_univ_pi.mpr h, rfl⟩
    · rintro ⟨y,h,rfl⟩
      exact mem_univ_pi.mp h
  rw [he]
  exact (isCompact_univ_pi fun _ => isCompact_Icc).image
    (WithLp.linearEquiv 2 ℝ (Fin k → ℝ)).symm.toLinearMap.continuous_of_finiteDimensional

theorem integral_box (r : ℝ) (f : Fin k → ℝ → ℝ) :
    (∫ y in box k r, ∏ j, f j (y j)) = ∏ j, ∫ t in Icc (-r) r, f j t := by
  have he : WithLp.toLp 2 ⁻¹' box k r = univ.pi (fun _ : Fin k => Icc (-r) r) := by
    ext y
    exact mem_univ_pi.symm
  rw [← (PiLp.volume_preserving_toLp (Fin k)).setIntegral_preimage_emb
    (MeasurableEquiv.toLp 2 _).measurableEmbedding, he, volume_pi, Measure.restrict_pi_pi]
  exact integral_fintype_prod_eq_prod (E := fun _ => ℝ) f

def window (r t : ℝ) : ℝ := (Icc (-r) r).indicator (fun _ => 1) t

theorem prod_window (r : ℝ) (y : E k) :
    (∏ j, window r (y j)) = (box k r).indicator (fun _ => (1:ℝ)) y := by
  by_cases h : y ∈ box k r
  · rw [indicator_of_mem h]
    exact Finset.prod_eq_one fun j _ => indicator_of_mem (h j) _
  · rw [indicator_of_notMem h]
    obtain ⟨j,hj⟩ := not_forall.mp (show ¬∀ j, y j ∈ Icc (-r) r from h)
    exact Finset.prod_eq_zero (Finset.mem_univ j) (indicator_of_notMem hj _)

/-- The scalar density identity is only needed on closed intervals. -/
def ScalarDensity (s : ℝ) (q : ℕ) (g : ℝ → ℝ) : Prop :=
  ∀ a b : ℝ, (∫ u in cube q, (Icc a b).indicator (fun _ => (1:ℝ)) (rowSum s u)) =
    (2:ℝ)^q * ∫ t in Icc a b, g t

variable {g : ℝ → ℝ}

theorem integral_window (hd : ScalarDensity s q g) (r b : ℝ) :
    (∫ u in cube q, window r (b + rowSum s u)) =
      (2:ℝ)^q * ∫ t in Icc (-r) r, g (t-b) := by
  have he (t : ℝ) : b+t ∈ Icc (-r) r ↔ t ∈ Icc (-r-b) (r-b) := by
    simp only [mem_Icc]
    constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith
  have hw (t : ℝ) : window r (b+t) =
      (Icc (-r-b) (r-b)).indicator (fun _ => (1:ℝ)) t := by
    simp only [window, indicator, he]
  simp_rw [hw]
  rw [hd, ← integral_indicator measurableSet_Icc, ← integral_sub_right_eq_self _ b,
    ← integral_indicator measurableSet_Icc]
  apply congrArg ((2:ℝ)^q * ·)
  apply integral_congr_ae
  filter_upwards with t
  have ht := he (t-b)
  rw [show b + (t-b) = t by ring] at ht
  by_cases h : t ∈ Icc (-r) r
  · rw [indicator_of_mem h, indicator_of_mem (ht.mp h)]
  · rw [indicator_of_notMem h, indicator_of_notMem (mt ht.mpr h)]

variable {M : ℕ}

def tube (T : Section M k) (c r : ℝ) (F : E M → ℝ) (z : E M) : ℝ :=
  (∏ j, window r (c * T.A.toEuclideanLin z j)) * F z

theorem tube_eq (T : Section M k) (c r : ℝ) (F : E M → ℝ) :
    tube T c r F = {z | c • T.A.toEuclideanLin z ∈ box k r}.indicator F := by
  funext z
  change (∏ j, window r ((c • T.A.toEuclideanLin z) j)) * F z = _
  rw [prod_window]
  by_cases h : c • T.A.toEuclideanLin z ∈ box k r <;> simp [h]

theorem tube_integrable (T : Section M k) (c r : ℝ) {F : E M → ℝ}
    (hF : Continuous F) : IntegrableOn (tube T c r F) (cube M) := by
  have hA := T.A.toEuclideanLin.continuous_of_finiteDimensional
  rw [tube_eq]
  exact (hF.continuousOn.integrableOn_compact cube_compact).indicator
    ((box_compact k r).measurableSet.preimage ((continuous_const (y := c)).smul hA).measurable)

def shifted (g : ℝ → ℝ) (y : E k) (x : E N) : ℝ :=
  ∏ j, g (y j - S.A.toEuclideanLin x j)

theorem continuous_shifted (hg : Continuous g) :
    Continuous (fun p : E k × E N => shifted S g p.1 p.2) := by
  have hA := S.A.toEuclideanLin.continuous_of_finiteDimensional
  unfold shifted
  fun_prop

def densityTest (g : ℝ → ℝ) (F : E N → ℝ) (y : E k) : ℝ :=
  ∫ x in cube N, shifted S g y x * F x

theorem continuous_densityTest (hg : Continuous g) {F : E N → ℝ} (hF : Continuous F) :
    Continuous (densityTest S g F) :=
  continuous_parametric_integral_of_continuous
    (f := fun y x => shifted S g y x * F x)
    ((continuous_shifted S hg).mul (hF.comp continuous_snd)) cube_compact

/-- The row formula for a tube of positive width, expressed with the density
of the sum in one row. No limit or division by a tube volume enters here. -/
theorem tube_density (hs : 0 ≤ s) (hq : 0 < q) (hg : Continuous g)
    (hd : ScalarDensity s q g) {F : E N → ℝ} (hF : Continuous F) (r : ℝ) :
    (∫ z in cube (N+q*k), tube (enlarged S hs q) √(1+3*s) r (F ∘ original) z) =
      ((2:ℝ)^q)^k * ∫ y in box k r, densityTest S g F y := by
  have hi := tube_integrable (enlarged S hs q) √(1+3*s) r (hF.comp continuous_original)
  have hi' : Integrable (Function.uncurry (fun y x => shifted S g y x * F x))
      ((volume.restrict (box k r)).prod (volume.restrict (cube N))) := by
    rw [Measure.prod_restrict]
    exact ((continuous_shifted S hg).mul (hF.comp continuous_snd)).continuousOn.integrableOn_compact
      ((box_compact k r).prod cube_compact)
  refine (integral_product S hs hq F (fun _ => window r) hi).trans ?_
  unfold densityTest
  rw [integral_integral_swap hi', ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  rw [integral_mul_const, show (∫ y in box k r, shifted S g y x) =
      ∏ j, ∫ t in Icc (-r) r, g (t - S.A.toEuclideanLin x j) from
        integral_box r (fun j t => g (t - S.A.toEuclideanLin x j))]
  simp only [integral_window hd, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, mul_assoc]

/-! Orthogonal coordinates on the enlarged kernel. The only possible
discontinuities of a cube indicator on the central fiber are on its faces. -/

variable (T : Section M k)

def fiber (F : E M → ℝ) (y : E k) : ℝ :=
  ∫ v : E (M-k), (cube M).indicator F (Split.join T v y)

theorem fiber_zero (F : E M → ℝ) :
    fiber T F 0 = ∫ v in T.K, F (T.embed v) := by
  rw [fiber, ← integral_indicator T.compact.measurableSet]
  apply integral_congr_ae
  filter_upwards with v
  rw [Split.join_zero]
  by_cases hv : v ∈ T.K
  · rw [indicator_of_mem hv, indicator_of_mem (show T.embed v ∈ cube M from hv)]
  · rw [indicator_of_notMem hv, indicator_of_notMem (show T.embed v ∉ cube M from hv)]

theorem measurable_fiber {F : E M → ℝ} (hF : Continuous F) : Measurable (fiber T F) :=
  ((hF.measurable.indicator cube_closed.measurableSet).comp
    (Split.continuous_join T).measurable).stronglyMeasurable.integral_prod_left'.measurable

theorem ae_embed_ne (i : Fin M) {c : ℝ} (hc : c ≠ 0) :
    ∀ᵐ v : E (M-k), T.embed v i ≠ c := by
  let D : AffineSubspace ℝ (E (M-k)) :=
    { carrier := {v | T.embed v i = c}
      smul_vsub_vadd_mem' := by
        intro r a b v ha hb hv
        change T.embed a i = c at ha
        change T.embed b i = c at hb
        change T.embed v i = c at hv
        change T.embed (r • (a - b) + v) i = c
        simp [Section.embed] at ha hb hv ⊢
        simp [ha, hb, hv] }
  have hD : D ≠ ⊤ := by
    intro he
    have h : (0 : E (M-k)) ∈ D := by rw [he]; exact AffineSubspace.mem_top _ _ _
    change T.embed 0 i = c at h
    exact hc (by simpa [Section.embed] using h.symm)
  rw [ae_iff]
  simp only [not_not]
  exact Measure.addHaar_affineSubspace volume D hD

theorem ae_stable :
    ∀ᵐ v : E (M-k), ∀ᶠ y in 𝓝 (0 : E k), Split.join T v y ∈ cube M ↔ T.embed v ∈ cube M := by
  have h₁ := ae_all_iff.mpr fun i => ae_embed_ne T i (c := 1) one_ne_zero
  have h₂ := ae_all_iff.mpr fun i => ae_embed_ne T i (c := -1) (by norm_num)
  filter_upwards [h₁, h₂] with v hv₁ hv₂
  have hj : Continuous (Split.join T v) := continuous_const.add (Split.continuous_lift T)
  by_cases h : T.embed v ∈ cube M
  · have he (i : Fin M) : ∀ᶠ y in 𝓝 (0 : E k), |Split.join T v y i| < 1 := by
      have hl : |T.embed v i| < 1 := abs_lt.mpr
        ⟨lt_of_le_of_ne (abs_le.mp (h i)).1 (hv₂ i).symm,
          lt_of_le_of_ne (abs_le.mp (h i)).2 (hv₁ i)⟩
      have hc : Continuous (fun y => |Split.join T v y i|) := by fun_prop
      exact hc.continuousAt.eventually (gt_mem_nhds (by simpa using hl))
    filter_upwards [eventually_all.mpr he] with y hy
    exact iff_of_true (fun i => (hy i).le) h
  · have hz : Split.join T v 0 ∈ (cube M)ᶜ := by rw [Split.join_zero]; exact h
    filter_upwards [hj.continuousAt (cube_closed.isOpen_compl.mem_nhds hz)] with y hy
    exact iff_of_false hy h

theorem continuousAt_fiber {F : E M → ℝ} (hF : Continuous F) :
    ContinuousAt (fiber T F) 0 := by
  obtain ⟨B,hB⟩ := cube_compact.exists_bound_of_continuousOn hF.continuousOn
  let D := Metric.closedBall (0 : E (M-k)) √(M:ℝ)
  let b := D.indicator fun _ => |B|
  have hb : Integrable b := (integrable_indicator_iff measurableSet_closedBall).mpr
    (integrableOn_const (isCompact_closedBall _ _).measure_lt_top.ne)
  let f (y : E k) (v : E (M-k)) := (cube M).indicator F (Split.join T v y)
  have hm (y : E k) : AEStronglyMeasurable (f y) volume :=
    ((hF.measurable.indicator cube_closed.measurableSet).comp
      (T.continuous_embed.add (continuous_const (y := Split.lift T y))).measurable).aestronglyMeasurable
  refine tendsto_integral_filter_of_dominated_convergence (F := f) (f := f 0) b
    (.of_forall hm) ?_ hb ?_
  · filter_upwards with y
    filter_upwards with v
    by_cases h : Split.join T v y ∈ cube M
    · have hv : v ∈ D := Metric.mem_closedBall.mpr (by
        rw [dist_zero_right]; exact (Split.norm_le_norm_join T v y).trans (cube_norm h))
      unfold f b
      rw [indicator_of_mem h, indicator_of_mem hv]
      exact (hB _ h).trans (le_abs_self _)
    · unfold f b
      rw [indicator_of_notMem h, norm_zero]
      exact indicator_nonneg (fun _ _ => abs_nonneg _) v
  · filter_upwards [ae_stable T] with v hv
    have hj : Continuous (Split.join T v) := continuous_const.add (Split.continuous_lift T)
    unfold f
    by_cases h : T.embed v ∈ cube M
    · rw [indicator_of_mem (show Split.join T v 0 ∈ cube M by simpa using h)]
      refine ((hF.comp hj).tendsto 0).congr' ?_
      filter_upwards [hv] with y hy using (indicator_of_mem (hy.mpr h) F).symm
    · rw [indicator_of_notMem (show Split.join T v 0 ∉ cube M by simpa using h)]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hv] with y hy using (indicator_of_notMem (mt hy.mp h) F).symm

theorem tube_fiber {c : ℝ} (hc : 0 < c) {F : E M → ℝ} (hF : Continuous F) (r : ℝ) :
    (∫ z in cube M, tube T c r F z) =
      (c^k)⁻¹ * ∫ y in box k r, fiber T F (c⁻¹ • y) := by
  let G := (cube M).indicator (tube T c r F)
  have hi : Integrable G := (integrable_indicator_iff cube_closed.measurableSet).mpr
    (tube_integrable T c r hF)
  let H := (box k r).indicator (fun y => fiber T F (c⁻¹ • y))
  have he := Measure.integral_comp_smul_of_nonneg volume H c (hR := hc.le)
  rw [finrank_euclideanSpace_fin, smul_eq_mul] at he
  rw [← integral_indicator cube_closed.measurableSet, Split.integral_join_fubini T G hi,
    ← integral_indicator (box_compact k r).measurableSet, ← he]
  apply integral_congr_ae
  filter_upwards with y
  unfold H
  by_cases hy : c • y ∈ box k r
  · rw [indicator_of_mem hy, inv_smul_smul₀ hc.ne', fiber]
    apply integral_congr_ae
    filter_upwards with v
    unfold G
    rw [tube_eq]
    simp [indicator, hy]
  · rw [indicator_of_notMem hy]
    unfold G
    rw [tube_eq]
    simp [indicator, hy]

theorem smul_mem_box {r : ℝ} (hr : 0 < r) (y : E k) :
    r • y ∈ box k r ↔ y ∈ cube k := by
  change (∀ j, r * y j ∈ Icc (-r) r) ↔ ∀ j, |y j| ≤ 1
  apply forall_congr'
  intro j
  rw [mem_Icc, ← abs_le, abs_mul, abs_of_pos hr]
  simpa only [mul_one] using (mul_le_mul_iff_right₀ hr (b := |y j|) (c := 1))

theorem scale_box_integral {r : ℝ} (hr : 0 < r) (H : E k → ℝ) :
    (r^k)⁻¹ * (∫ y in box k r, H y) = ∫ u in cube k, H (r • u) := by
  have he := Measure.integral_comp_smul_of_nonneg volume ((box k r).indicator H) r (hR := hr.le)
  rw [finrank_euclideanSpace_fin, smul_eq_mul, integral_indicator (box_compact k r).measurableSet] at he
  rw [← he, ← integral_indicator cube_closed.measurableSet]
  apply integral_congr_ae
  filter_upwards with u
  by_cases hu : u ∈ cube k
  · rw [indicator_of_mem hu, indicator_of_mem ((smul_mem_box hr u).mpr hu)]
  · rw [indicator_of_notMem hu, indicator_of_notMem (mt (smul_mem_box hr u).mp hu)]

/-- For a measurable function continuous at zero, averages over shrinking
cubes, normalized here by the radius to the power k, converge to 2^k times its value at zero. -/
theorem box_limit {H : E k → ℝ} (hm : Measurable H) (hc : ContinuousAt H 0) :
    Tendsto (fun r : ℝ => (r^k)⁻¹ * ∫ y in box k r, H y)
      (𝓝[>] 0) (𝓝 ((2:ℝ)^k * H 0)) := by
  have hδ : ∀ᶠ y in 𝓝 (0 : E k), ‖H y‖ < ‖H 0‖ + 1 :=
    hc.norm.eventually (gt_mem_nhds (by linarith))
  obtain ⟨δ,hδp,hball⟩ := Metric.mem_nhds_iff.mp hδ
  have ht : Tendsto (fun r : ℝ => ‖r‖ * √(k:ℝ)) (𝓝[>] 0) (𝓝 0) := by
    simpa using (show Continuous (fun r : ℝ => ‖r‖ * √(k:ℝ)) by fun_prop).continuousWithinAt
      (s := Ioi 0) (x := 0) |>.tendsto
  have he : (2:ℝ)^k * H 0 = ∫ _ in cube k, H 0 := by
    rw [setIntegral_const, cube_vol, smul_eq_mul]
  rw [he]
  refine Tendsto.congr' (f₁ := fun r : ℝ => ∫ u in cube k, H (r • u))
    (Eventually.mono self_mem_nhdsWithin fun r hr => (scale_box_integral hr H).symm) ?_
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => ‖H 0‖ + 1) ?_ ?_
    (integrableOn_const cube_compact.measure_lt_top.ne) ?_
  · filter_upwards with r
    exact (hm.comp (show Measurable (fun u : E k => r • u) by fun_prop)).aestronglyMeasurable
  · filter_upwards [ht.eventually (gt_mem_nhds hδp)] with r hr
    filter_upwards [ae_restrict_mem cube_closed.measurableSet] with u hu
    have hx : r • u ∈ Metric.ball (0 : E k) δ := by
      rw [Metric.mem_ball, dist_zero_right, norm_smul]
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (cube_norm hu) (norm_nonneg _)) hr
    exact le_of_lt (hball hx)
  · filter_upwards with u
    have hu : Tendsto (fun r : ℝ => r • u) (𝓝[>] 0) (𝓝 0) := by
      simpa using (show Continuous (fun r : ℝ => r • u) by fun_prop).continuousWithinAt
        (s := Ioi 0) (x := 0) |>.tendsto
    exact hc.tendsto.comp hu

theorem eq_at_zero_of_integral_box {H G : E k → ℝ} (hm : Measurable H)
    (hc : ContinuousAt H 0) (hG : Continuous G) {J : ℝ}
    (he : ∀ r : ℝ, (∫ y in box k r, H y) = J * ∫ y in box k r, G y) :
    H 0 = J * G 0 := by
  have hl := box_limit hm hc
  have hr := (box_limit hG.measurable hG.continuousAt).const_mul J
  have ht : Tendsto (fun r : ℝ => (r^k)⁻¹ * ∫ y in box k r, H y) (𝓝[>] 0)
      (𝓝 (J * ((2:ℝ)^k * G 0))) := by
    refine hr.congr' ?_
    filter_upwards with r
    rw [he, mul_left_comm]
  have h := tendsto_nhds_unique hl ht
  rw [mul_left_comm J] at h
  exact mul_left_cancel₀ (by positivity : (2:ℝ)^k ≠ 0) h

/-- Coarea in the repeated identity blocks, including the full Jacobian.
The factor from undoing row normalization is independent of the test. -/
theorem integral_section (hs : 0 ≤ s) (hq : 0 < q) (hg : Continuous g)
    (hd : ScalarDensity s q g) {F : E N → ℝ} (hF : Continuous F) :
    (∫ v in (enlarged S hs q).K, F (original ((enlarged S hs q).embed v))) =
      ((√(1+3*s))^k * ((2:ℝ)^q)^k) * ∫ x in cube N, prodDensity S g x * F x := by
  let U := enlarged S hs q
  let c := √(1+3*s)
  have hc : 0 < c := by unfold c; positivity
  let H := fun y : E k => fiber U (F ∘ original) (c⁻¹ • y)
  have hF' : Continuous (F ∘ (original : E (N+q*k) → E N)) := hF.comp continuous_original
  have hlin : Continuous (fun y : E k => c⁻¹ • y) := by fun_prop
  have hm : Measurable H := (measurable_fiber U hF').comp hlin.measurable
  have hH : ContinuousAt H 0 := by
    apply ContinuousAt.comp (g := fiber U (F ∘ original)) (f := fun y : E k => c⁻¹ • y)
    · simpa using continuousAt_fiber U hF'
    · exact hlin.continuousAt
  have he (r : ℝ) : (∫ y in box k r, H y) =
      (c^k * ((2:ℝ)^q)^k) * ∫ y in box k r, densityTest S g F y := by
    have ht := tube_density S hs hq hg hd hF r
    rw [tube_fiber U hc hF' r] at ht
    rw [mul_assoc]
    exact (inv_mul_eq_iff_eq_mul₀ (pow_ne_zero k hc.ne')).mp ht
  have h := eq_at_zero_of_integral_box hm hH (continuous_densityTest S hg hF) he
  simpa only [H, smul_zero, fiber_zero, Function.comp_apply, densityTest, shifted, PiLp.zero_apply,
    zero_sub, prodDensity, U, c] using h

theorem volume_section (hs : 0 ≤ s) (hq : 0 < q) (hg : Continuous g)
    (hd : ScalarDensity s q g) :
    (enlarged S hs q).vol =
      ((√(1+3*s))^k * ((2:ℝ)^q)^k) * ∫ x in cube N, prodDensity S g x := by
  simpa only [setIntegral_const, smul_eq_mul, mul_one, Section.vol] using
    integral_section S hs hq hg hd (continuous_const (y := (1:ℝ)))

theorem avg_sliced (hs : 0 ≤ s) (hq : 0 < q) (hg : Continuous g)
    (hd : ScalarDensity s q g) {F : E N → ℝ} (hF : ContinuousOn F (cube N)) :
    (enlarged S hs q).avg (fun z => F (original z)) = sliced S g F := by
  let f : C(cube N, ℝ) := ⟨_, continuousOn_iff_continuous_domRestrict.mp hF⟩
  obtain ⟨G,hG⟩ := ContinuousMap.exists_restrict_eq cube_closed f
  have he : EqOn G F (cube N) := fun x hx => DFunLike.congr_fun hG ⟨x,hx⟩
  refine Tilt.avg_eq_sliced S _ F ?_ (volume_section S hs hq hg hd)
  have hl : (∫ v in (enlarged S hs q).K, F (original ((enlarged S hs q).embed v))) =
      ∫ v in (enlarged S hs q).K, G (original ((enlarged S hs q).embed v)) := by
    apply setIntegral_congr_fun (Section.compact _).measurableSet
    exact fun v hv => (he ((mem_cube_iff _).mp hv).1).symm
  rw [hl, integral_section S hs hq hg hd G.continuous]
  congr 1
  apply setIntegral_congr_fun cube_closed.measurableSet
  exact fun x hx => congrArg (prodDensity S g x * ·) (he hx)

/-- The exact coordinate identity required in `Tilt.marginal_of_slicing`. -/
theorem coord_sliced (hs : 0 < s) (hq : 0 < q) (hg : Continuous g)
    (hd : ScalarDensity s q g) (i : Fin N) {f : ℝ → ℝ} (hf : ContinuousOn f (Icc (-1) 1)) :
    (enlarged S hs.le q).avg (fun z => f (z (old q k i))) =
      sliced S g (fun x => f (x i)) :=
  avg_sliced S hs.le hq hg hd (F := fun x => f (x i))
    (hf.comp (by fun_prop : ContinuousOn (fun x : E N => x i) (cube N))
      (fun _ hx => abs_le.mp (hx i)))

/-! Interface to a scalar pushforward theorem. -/

def uniformCube (q : ℕ) : Measure (E q) :=
  (volume (cube q))⁻¹ • volume.restrict (cube q)

theorem integral_row_of_map (hg : Measurable g) (hn : ∀ t, 0 ≤ g t)
    (hd : (uniformCube q).map (rowSum s) = volume.withDensity (fun t => ENNReal.ofReal (g t)))
    {φ : ℝ → ℝ} (hφ : Measurable φ) :
    (∫ u in cube q, φ (rowSum s u)) = (2:ℝ)^q * ∫ t, g t * φ t := by
  have hm : Measurable (rowSum s : E q → ℝ) := by unfold rowSum; fun_prop
  have he := integral_map (μ := uniformCube q) hm.aemeasurable hφ.aestronglyMeasurable
  rw [hd, integral_withDensity_eq_integral_toReal_smul hg.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top), uniformCube, integral_smul_measure,
    ENNReal.toReal_inv, ← Measure.real, cube_vol] at he
  simp only [ENNReal.toReal_ofReal (hn _), smul_eq_mul] at he
  exact (inv_mul_eq_iff_eq_mul₀ (by positivity : (2:ℝ)^q ≠ 0)).mp he.symm

theorem ScalarDensity.of_map (hg : Measurable g) (hn : ∀ t, 0 ≤ g t)
    (hd : (uniformCube q).map (rowSum s) = volume.withDensity (fun t => ENNReal.ofReal (g t))) :
    ScalarDensity s q g := by
  intro a b
  rw [integral_row_of_map hg hn hd (φ := (Icc a b).indicator (fun _ => (1:ℝ)))
    (measurable_const.indicator measurableSet_Icc), ← integral_indicator measurableSet_Icc]
  apply congrArg ((2:ℝ)^q * ·)
  apply integral_congr_ae
  filter_upwards with t
  by_cases h : t ∈ Icc a b <;> simp [h]

/-- One row of the Gaussian-weighted integral after the scalar change of law. -/
theorem smoothRow_of_map (hg : Measurable g) (hn : ∀ t, 0 ≤ g t)
    (hd : (uniformCube q).map (rowSum s) = volume.withDensity (fun t => ENNReal.ofReal (g t)))
    (r b : ℝ) :
    smoothRow s r q b =
      (2:ℝ)^q * ∫ t : ℝ, g t * exp (-((b+t) / √(1+3*s))^2 / (2*r)) :=
  integral_row_of_map hg hn hd (φ := fun t => exp (-((b+t) / √(1+3*s))^2 / (2*r)))
    (by fun_prop)

/-- Fixed-q slicing from the normalized scalar pushforward. -/
theorem coord_sliced_of_map (hs : 0 < s) (hq : 0 < q) (hg : Continuous g)
    (hn : ∀ t, 0 ≤ g t)
    (hd : (uniformCube q).map (rowSum s) = volume.withDensity (fun t => ENNReal.ofReal (g t)))
    (i : Fin N) {f : ℝ → ℝ} (hf : ContinuousOn f (Icc (-1) 1)) :
    (enlarged S hs.le q).avg (fun z => f (z (old q k i))) =
      sliced S g (fun x => f (x i)) :=
  coord_sliced S hs hq hg (ScalarDensity.of_map hg.measurable hn hd) i hf

/-- The slicing argument of `Tilt.marginal_of_slicing`. It does not require
a bound on the original normal weights. -/
theorem hslice {m₀ : ℝ} {d : ℝ → ℕ → ℝ → ℝ}
    (hc : ∀ s, 0 < s → ∀ q, 4 ≤ q → Continuous (d s q))
    (hd : ∀ s, 0 < s → ∀ q, 4 ≤ q → ScalarDensity s q (d s q)) :
    ∀ {N k : ℕ} (S : Section N k), S.m ≤ m₀ →
      ∀ {s : ℝ} (hs : 0 < s) (i : Fin N) (f : ℝ → ℝ), IsTest f →
      ∀ᶠ q : ℕ in atTop, (enlarged S hs.le q).avg (fun z => f (z (old q k i))) =
        sliced S (d s q) (fun x => f (x i)) := by
  intro N k S _ s hs i f hf
  filter_upwards [eventually_ge_atTop 4] with q hq
  exact coord_sliced S hs (by omega) (hc s hs q hq) (hd s hs q hq) i hf.1.continuousOn

end CubeSections.TiltSlice
