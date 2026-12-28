-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeSections.Law
public import CubeSections.Volume
@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter
open scoped Topology
namespace CubeSections.Section
variable {N k : ℕ} (S : Section N k)

/-- The indicator is eventually constant at almost every point of the central slice. -/
theorem ae_stable : ∀ᵐ x ∂(volume : Measure (E (N-k))),
    ∀ᶠ y in 𝓝 (0:E k), (Split.join S x y ∈ cube N ↔ x ∈ S.K) := by
  have hae : ∀ᵐ x ∂(volume : Measure (E (N-k))), x ∈ S.K → ∀ i, |S.embed x i| < 1 := by
    rw [← ae_restrict_iff' S.compact.measurableSet]
    filter_upwards [Primitives.ae_open_cube S.frame] with x hx
    exact fun i => abs_lt.mpr (hx i)
  filter_upwards [hae] with x hx
  have hj : Continuous (Split.join S x) := continuous_const.add (Split.continuous_lift S)
  by_cases h : x ∈ S.K
  · have h₀ (i : Fin N) : ∀ᶠ y in 𝓝 (0:E k), |Split.join S x y i| < 1 := by
      have hc : Continuous (fun y => |Split.join S x y i|) := by fun_prop
      exact hc.continuousAt.eventually (gt_mem_nhds (by simpa using hx h i))
    filter_upwards [eventually_all.mpr h₀] with y hy
    exact iff_of_true (fun i => (hy i).le) h
  · have h₀ : Split.join S x 0 ∈ (cube N)ᶜ := by rw [Split.join_zero]; exact h
    filter_upwards [hj.continuousAt (cube_closed.isOpen_compl.mem_nhds h₀)] with y hy
    exact iff_of_false hy h

def fiberTest (F : E N → ℝ) (y : E k) :=
  ∫ x : E (N-k), (cube N).indicator F (Split.join S x y)

theorem measurable_fiberTest {F : E N → ℝ} (hf : Continuous F) : Measurable (S.fiberTest F) := by
  have hc := ((hf.measurable.indicator cube_closed.measurableSet).comp
    (Split.continuous_join S).measurable).stronglyMeasurable
  exact hc.integral_prod_left'.measurable

theorem fiberTest_zero (F : E N → ℝ) :
    S.fiberTest F 0 = ∫ x in S.K, F (S.embed x) := by
  rw [fiberTest, ← integral_indicator S.compact.measurableSet]
  apply integral_congr_ae
  filter_upwards with x
  rw [Split.join_zero]
  by_cases h : x ∈ S.K
  · rw [indicator_of_mem h, indicator_of_mem (show S.embed x ∈ cube N from h)]
  · rw [indicator_of_notMem h, indicator_of_notMem (show S.embed x ∉ cube N from h)]

theorem fiberTest_control {F : E N → ℝ} (hf : Continuous F) :
    ContinuousAt (S.fiberTest F) 0 ∧ ∃ C : ℝ, ∀ y, ‖S.fiberTest F y‖ ≤ C := by
  obtain ⟨B, hb⟩ := cube_compact.exists_bound_of_continuousOn hf.continuousOn
  let R := Metric.closedBall (0 : E (N-k)) √(N:ℝ)
  let b := R.indicator (fun _ => |B|)
  have hi : Integrable b := (integrable_indicator_iff measurableSet_closedBall).mpr
    (integrableOn_const (isCompact_closedBall _ _).measure_lt_top.ne)
  let f (y : E k) (x : E (N-k)) := (cube N).indicator F (Split.join S x y)
  have hm (y : E k) : AEStronglyMeasurable (f y) volume :=
    ((hf.measurable.indicator cube_closed.measurableSet).comp
      (S.continuous_embed.add continuous_const).measurable).aestronglyMeasurable
  have hbd (y : E k) (x : E (N-k)) : ‖f y x‖ ≤ b x := by
    by_cases h : Split.join S x y ∈ cube N
    · have hx : x ∈ R := Metric.mem_closedBall.mpr (by
        rw [dist_zero_right]; exact (Split.norm_le_norm_join S x y).trans (cube_norm h))
      unfold f b
      rw [indicator_of_mem h, indicator_of_mem hx]
      exact (hb _ h).trans (le_abs_self _)
    · unfold f b
      rw [indicator_of_notMem h, norm_zero]
      exact indicator_nonneg (fun _ _ => abs_nonneg _) x
  refine ⟨?_, ∫ x, b x, fun y => norm_integral_le_of_norm_le hi (ae_of_all _ (hbd y))⟩
  refine tendsto_integral_filter_of_dominated_convergence (F := f) (f := f 0) b
    (Eventually.of_forall hm) (Eventually.of_forall fun y => ae_of_all _ (hbd y)) hi ?_
  filter_upwards [S.ae_stable] with x hx
  have hj : Continuous (Split.join S x) := continuous_const.add (Split.continuous_lift S)
  by_cases h : x ∈ S.K
  · have h₀ : Split.join S x 0 ∈ cube N := by rw [Split.join_zero]; exact h
    unfold f
    rw [indicator_of_mem h₀]
    refine ((hf.comp hj).tendsto 0).congr' ?_
    filter_upwards [hx] with y hy using (indicator_of_mem (hy.mpr h) F).symm
  · have h₀ : Split.join S x 0 ∉ cube N := by rw [Split.join_zero]; exact h
    unfold f
    rw [indicator_of_notMem h₀]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hx] with y hy using (indicator_of_notMem (mt hy.mp h) F).symm

def scaledTest (F : E N → ℝ) (s : ℝ) :=
  (∫ x in cube N, S.weight s x * F x) / (√s)^k

theorem scaledTest_eq {F : E N → ℝ} (hf : Continuous F) {s : ℝ} (hs : 0 < s) :
    S.scaledTest F s = ∫ y : E k, gaussian y * S.fiberTest F (√s • y) := by
  let g := fun x => S.weight s x * F x
  have hg : Continuous g := (Endpoint.weight_cont S.A.toEuclideanLin s).mul hf
  have hi : Integrable ((cube N).indicator g) := (integrable_indicator_iff cube_closed.measurableSet).mpr
    (hg.continuousOn.integrableOn_compact cube_compact)
  let f (y : E k) := ∫ x : E (N-k), (cube N).indicator g (Split.join S x y)
  have he := Measure.integral_comp_smul_of_nonneg volume f (√s) (hR := sqrt_nonneg _)
  rw [finrank_euclideanSpace_fin, smul_eq_mul, ← div_eq_inv_mul] at he
  change (∫ x in cube N, g x) / (√s)^k = _
  rw [← integral_indicator cube_closed.measurableSet, Split.integral_join_fubini S _ hi]
  refine he.symm.trans ?_
  apply integral_congr_ae
  filter_upwards with y
  rw [fiberTest, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  by_cases h : Split.join S x (√s • y) ∈ cube N
  · rw [indicator_of_mem h, indicator_of_mem h]
    unfold g gaussian
    rw [Split.weight_join, norm_smul, Real.norm_eq_abs, abs_of_nonneg (sqrt_nonneg _),
      mul_pow, sq_sqrt hs.le]
    congr 2
    field_simp
  · rw [indicator_of_notMem h, indicator_of_notMem h, mul_zero]

theorem scaledTest_limit {F : E N → ℝ} (hf : Continuous F) :
    Tendsto (S.scaledTest F) (𝓝[>] 0) (𝓝 ((2*π)^((k:ℝ)/2) * S.fiberTest F 0)) := by
  let f (s : ℝ) (y : E k) := gaussian y * S.fiberTest F (√s • y)
  obtain ⟨hc, C, hb⟩ := S.fiberTest_control hf
  have hm (s : ℝ) : AEStronglyMeasurable (f s) volume := by
    have hg : Continuous (gaussian : E k → ℝ) := by unfold gaussian; fun_prop
    exact (hg.measurable.mul ((S.measurable_fiberTest hf).comp
      (show Measurable (fun y : E k => √s • y) by fun_prop))).aestronglyMeasurable
  have he : S.scaledTest F =ᶠ[𝓝[>] 0] fun s => ∫ y, f s y := by
    filter_upwards [self_mem_nhdsWithin] with s hs using S.scaledTest_eq hf hs
  rw [← gaussian_integral k, ← integral_mul_const]
  refine Tendsto.congr' he.symm (tendsto_integral_filter_of_dominated_convergence
    (fun y => gaussian y * C) (Eventually.of_forall hm) ?_ ((gaussian_integrable k).mul_const C) ?_)
  · filter_upwards with s
    filter_upwards with y
    have hg : 0 ≤ gaussian y := (exp_pos _).le
    dsimp only [f]
    rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg hg]
    exact mul_le_mul_of_nonneg_left (hb _) hg
  · filter_upwards with y
    have ht : Tendsto (fun s : ℝ => √s • y) (𝓝[>] 0) (𝓝 0) := by
      simpa using (show Continuous (fun s : ℝ => √s • y) by fun_prop).continuousWithinAt
        (s := Ioi 0) (x := 0) |>.tendsto
    exact tendsto_const_nhds.mul (hc.tendsto.comp ht)

theorem tilted_limit {F : E N → ℝ} (hf : Continuous F) :
    Tendsto (fun s => S.tilted s F) (𝓝[>] 0) (𝓝 (S.avg F)) := by
  have hv := S.vol_pos
  have hg : 0 < (2*π)^((k:ℝ)/2) := by positivity
  have ht := (S.scaledTest_limit hf).div S.scaledMass_limit (mul_pos hg hv).ne'
  rw [mul_div_mul_left _ _ hg.ne', S.fiberTest_zero] at ht
  refine ht.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hp : 0 < s := hs
  simp only [Pi.div_apply, scaledTest, scaledMass, tilted, ite_eq_right hp.ne']
  rw [div_div_div_cancel_right₀ (by positivity : (√s)^k ≠ 0)]
  rfl

end CubeSections.Section
