-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import CubeSections.Geometry
public import CubeSections.Tangent

@[expose] public section

noncomputable section

namespace CubeSections.Divergence

open MeasureTheory Matrix Filter Topology Set
open scoped ContDiff NNReal
open CubeSections.Tangent

/-! §3. Zero flux on an intersection of closed half-spaces.
We start with integration by parts on the whole space. Intersecting with one more
half-space is justified by a smooth cutoff on its outside. -/

variable {n N : ℕ} {F : (Fin n → ℝ) → Fin n → ℝ}

theorem coordDiv_eq_sum (hF : Differentiable ℝ F) (x : Fin n → ℝ) :
    coordDiv F x = ∑ i, fderiv ℝ (fun y => F y i) x (Pi.single i 1) := by
  refine Finset.sum_congr rfl fun i _ => ?_
  have hi : HasDerivAt (coordLine x i) (Pi.single i (1 : ℝ)) 0 := by
    simpa only [coordLine, one_smul] using!
      ((hasDerivAt_id' (0 : ℝ)).smul_const (Pi.single i (1 : ℝ))).const_add x
  have hd : Differentiable ℝ (fun y => F y i) := (differentiable_apply i).comp hF
  exact ((hd x).hasFDerivAt.comp_hasDerivAt_of_eq 0 hi (coordLine_zero x i).symm).deriv

theorem continuous_coordDiv (hF : ContDiff ℝ 1 F) : Continuous (coordDiv F) := by
  rw [funext (coordDiv_eq_sum (hF.differentiable one_ne_zero))]
  refine continuous_finsetSum _ fun i _ => ?_
  have hd : ContDiff ℝ 1 (fun y => F y i) := (contDiff_apply ℝ (fun _ : Fin n => ℝ) i).comp hF
  exact (hd.continuous_fderiv one_ne_zero).clm_apply continuous_const

theorem integrable_partial {g : (Fin n → ℝ) → ℝ} (hg : ContDiff ℝ 1 g)
    (hc : HasCompactSupport g) (v : Fin n → ℝ) :
    Integrable (fun x => fderiv ℝ g x v) := by
  exact ((hg.continuous_fderiv one_ne_zero).clm_apply continuous_const).integrable_of_hasCompactSupport
    (hc.fderiv_apply ℝ v)

theorem integral_partial {g : (Fin n → ℝ) → ℝ} (hg : ContDiff ℝ 1 g)
    (hc : HasCompactSupport g) (v : Fin n → ℝ) :
    (∫ x, fderiv ℝ g x v) = 0 := by
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (μ := volume) (f := fun _ => (1 : ℝ)) (g := g) (v := v)
    (by simp) (by simpa using integrable_partial hg hc v)
    (by simpa using hg.continuous.integrable_of_hasCompactSupport (μ := volume) hc)
    (fun _ _ => differentiableAt_const _) (fun x _ => hg.differentiable one_ne_zero x)
  simpa using h

theorem integral_coordDiv (hF : ContDiff ℝ 1 F) (hc : HasCompactSupport F) :
    (∫ x, coordDiv F x) = 0 := by
  have hd (i : Fin n) : ContDiff ℝ 1 (fun y => F y i) := (contDiff_apply ℝ (fun _ : Fin n => ℝ) i).comp hF
  have hs (i : Fin n) : HasCompactSupport (fun y => F y i) :=
    hc.comp_left (g := fun z : Fin n → ℝ => z i) rfl
  simp_rw [coordDiv_eq_sum (hF.differentiable one_ne_zero)]
  rw [integral_finsetSum _ fun i _ => integrable_partial (hd i) (hs i) _]
  exact Finset.sum_eq_zero fun i _ => integral_partial (hd i) (hs i) _

variable (L : (Fin n → ℝ) →L[ℝ] ℝ)

/-- The sole extra term in the product rule is the normal component of the field
times the derivative of the scalar profile. -/
theorem coordDiv_profile (hF : Differentiable ℝ F) {u : ℝ → ℝ}
    (x : Fin n → ℝ) {du : ℝ} (hu : HasDerivAt u du (L x)) :
    coordDiv (fun y => u (L y) • F y) x =
      u (L x) * coordDiv F x + du * L (F x) := by
  have hs : ∑ i, F x i • Pi.single i (1 : ℝ) = F x := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  have he : L (F x) = ∑ i, F x i * L (Pi.single i 1) := by
    simpa only [map_sum, map_smul, smul_eq_mul] using (congrArg L hs).symm
  unfold coordDiv
  rw [he, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hi : HasDerivAt (coordLine x i) (Pi.single i (1 : ℝ)) 0 := by
    simpa only [coordLine, one_smul] using!
      ((hasDerivAt_id' (0 : ℝ)).smul_const (Pi.single i (1 : ℝ))).const_add x
  have hL := L.hasFDerivAt.comp_hasDerivAt_of_eq 0 hi (coordLine_zero x i).symm
  have hd : DifferentiableAt ℝ (fun t => F (coordLine x i t) i) 0 :=
    ((differentiable_apply i).comp hF _).comp 0 hi.differentiableAt
  have hp := (hu.comp_of_eq 0 hL (by simp)).fun_mul hd.hasDerivAt
  simp only [Function.comp_apply, coordLine_zero] at hp
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [hp.deriv]
  ring

/-- Cut off on the *outside* of the closed half-space, so convergence holds
even at points where one or more constraints are equalities. -/
def profile (s : ℝ) : ℝ := Real.smoothTransition (2 - s)

theorem smooth_profile : ContDiff ℝ 1 profile :=
  (Real.smoothTransition.contDiff (n := 1)).comp (contDiff_const.sub contDiff_id)

theorem profile_left {s : ℝ} (hs : s < 1) : profile =ᶠ[𝓝 s] fun _ => 1 := by
  filter_upwards [gt_mem_nhds hs] with t ht
  exact Real.smoothTransition.one_of_one_le (by linarith)

theorem profile_right {s : ℝ} (hs : 2 < s) : profile =ᶠ[𝓝 s] fun _ => 0 := by
  filter_upwards [lt_mem_nhds hs] with t ht
  exact Real.smoothTransition.zero_of_nonpos (by linarith)

theorem profile_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ s, |deriv profile s * s| ≤ C := by
  have h : Continuous fun s => deriv profile s * s :=
    smooth_profile.continuous_deriv_one.mul continuous_id
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (1 : ℝ)) (b := 2)).exists_bound_of_continuousOn
    h.continuousOn
  refine ⟨max C 0, le_max_right _ _, fun s => ?_⟩
  rcases lt_or_ge s 1 with hs | hs
  · rw [(profile_left hs).deriv_eq, deriv_const, zero_mul, abs_zero]
    exact le_max_right _ _
  rcases le_or_gt s 2 with ht | ht
  · exact le_trans (by simpa only [Real.norm_eq_abs] using hC s ⟨hs, ht⟩) (le_max_left C 0)
  rw [(profile_right ht).deriv_eq, deriv_const, zero_mul, abs_zero]
  exact le_max_right _ _

def cut (j : ℕ) (s : ℝ) : ℝ := profile (j * (s - 1))

theorem smooth_cut (j : ℕ) : ContDiff ℝ 1 (cut j) :=
  smooth_profile.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))

theorem deriv_cut (j : ℕ) (s : ℝ) :
    deriv (cut j) s = deriv profile (j * (s - 1)) * j := by
  have hd := ((smooth_profile.differentiable one_ne_zero) ((j : ℝ) * (s - 1))).hasDerivAt
  have h := hd.comp s (((hasDerivAt_id' s).sub_const 1).const_mul (j : ℝ))
  rw [mul_one] at h
  exact h.deriv

theorem cut_left (j : ℕ) {s : ℝ} (hs : s ≤ 1) :
    cut j s = 1 ∧ deriv (cut j) s = 0 := by
  have h := profile_left ((mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg j)
    (sub_nonpos.mpr hs)).trans_lt zero_lt_one)
  exact ⟨h.eq_of_nhds, by rw [deriv_cut, h.deriv_eq, deriv_const, zero_mul]⟩

theorem cut_right {s : ℝ} (hs : 1 < s) :
    ∀ᶠ j in atTop, cut j s = 0 ∧ deriv (cut j) s = 0 := by
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_gt_atTop (2 / (s - 1)))] with j hj
  have h := profile_right ((div_lt_iff₀ (sub_pos.mpr hs)).mp hj)
  exact ⟨h.eq_of_nhds, by rw [deriv_cut, h.deriv_eq, deriv_const, zero_mul]⟩

/-- Dividing an exterior point by its height gives a point of the hyperplane.
The resulting estimate does not require the normal to have unit length. -/
theorem normal_bound {g : (Fin n → ℝ) → ℝ} {K : ℝ≥0} (hg : LipschitzWith K g)
    (hz : ∀ y, L y = 1 → g y = 0) (x : Fin n → ℝ) (hx : 1 < L x) :
    |g x| ≤ (K : ℝ) * ((L x - 1) * ‖x‖) := by
  have hpos : 0 < L x := zero_lt_one.trans hx
  let y := (L x)⁻¹ • x
  have hy : L y = 1 := by simp only [y, map_smul, smul_eq_mul, inv_mul_cancel₀ hpos.ne']
  have he : x - y = (L x - 1) • y := by
    rw [sub_smul, one_smul, show L x • y = x from smul_inv_smul₀ hpos.ne' x]
  have hnorm : ‖y‖ ≤ ‖x‖ := by
    unfold y
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos)]
    exact mul_le_of_le_one_left (norm_nonneg x) (inv_le_one_of_one_le₀ hx.le)
  have hdist : dist x y ≤ (L x - 1) * ‖x‖ := by
    rw [dist_eq_norm, he, norm_smul, Real.norm_eq_abs, abs_of_pos (sub_pos.mpr hx)]
    exact mul_le_mul_of_nonneg_left hnorm (sub_nonneg.mpr hx.le)
  simpa only [hz y hy, dist_zero_right, Real.norm_eq_abs] using hg.dist_le_mul_of_le hdist

theorem cross_bound {g : (Fin n → ℝ) → ℝ} {K : ℝ≥0} (hg : LipschitzWith K g)
    (hz : ∀ y, L y = 1 → g y = 0) {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ s, |deriv profile s * s| ≤ C) (j : ℕ) (x : Fin n → ℝ) :
    |deriv (cut j) (L x) * g x| ≤ C * K * ‖x‖ := by
  rcases le_or_gt (L x) 1 with hx | hx
  · rw [(cut_left j hx).2, zero_mul, abs_zero]
    positivity
  have ht := normal_bound L hg hz x hx
  rw [abs_mul, deriv_cut]
  calc
    _ ≤ |deriv profile (j * (L x - 1)) * j| * ((K : ℝ) * ((L x - 1) * ‖x‖)) :=
      mul_le_mul_of_nonneg_left ht (abs_nonneg _)
    _ = |deriv profile (j * (L x - 1)) * (j * (L x - 1))| * (K : ℝ) * ‖x‖ := by
      rw [← mul_assoc (deriv profile _) (j : ℝ) (L x - 1),
        abs_mul (_ * (j : ℝ)) (L x - 1), abs_of_pos (sub_pos.mpr hx)]
      ring
    _ ≤ _ := by gcongr; exact hb _

theorem coordDiv_cut_eq (hF : ContDiff ℝ 1 F) (j : ℕ) (x : Fin n → ℝ) :
    coordDiv (fun y => cut j (L y) • F y) x =
      cut j (L x) * coordDiv F x + deriv (cut j) (L x) * L (F x) :=
  coordDiv_profile L (hF.differentiable one_ne_zero) x
    (((smooth_cut j).differentiable one_ne_zero) (L x)).hasDerivAt

theorem coordDiv_cut_eventually (hF : ContDiff ℝ 1 F) (x : Fin n → ℝ) :
    ∀ᶠ j in atTop, coordDiv (fun y => cut j (L y) • F y) x =
      {y | L y ≤ 1}.indicator (coordDiv F) x := by
  by_cases hx : L x ≤ 1
  · filter_upwards with j
    rw [coordDiv_cut_eq L hF, (cut_left j hx).1, (cut_left j hx).2,
      one_mul, zero_mul, add_zero, indicator_of_mem hx]
  filter_upwards [cut_right (lt_of_not_ge hx)] with j hj
  rw [coordDiv_cut_eq L hF, hj.1, hj.2, zero_mul, zero_mul, add_zero, indicator_of_notMem hx]

/-- A single half-space can be imposed under any further restriction of volume.
Tangency at height one absorbs the growth of the derivatives of the cutoffs. -/
theorem tendsto_integral_coordDiv_cut (s : Set (Fin n → ℝ))
    (hF : ContDiff ℝ 1 F) (hc : HasCompactSupport F)
    (hz : ∀ y, L y = 1 → L (F y) = 0) :
    Tendsto (fun j : ℕ => ∫ x in s, coordDiv (fun y => cut j (L y) • F y) x)
      atTop (𝓝 (∫ x in s ∩ {y | L y ≤ 1}, coordDiv F x)) := by
  obtain ⟨C, hC, hb⟩ := profile_bound
  obtain ⟨K, hK⟩ := ContDiff.lipschitzWith_of_hasCompactSupport
    (hc.comp_left (g := L) (map_zero L)) (L.contDiff.comp hF) one_ne_zero
  let B (x : Fin n → ℝ) := |coordDiv F x| + C * K * ‖x‖
  have hB : Continuous B :=
    (continuous_coordDiv hF).abs.add (continuous_const.mul continuous_norm)
  have hcomp : IsCompact (tsupport F) := hc
  have hint : Integrable ((tsupport F).indicator B) volume :=
    (integrable_indicator_iff hcomp.measurableSet).mpr
      (hB.continuousOn.integrableOn_compact hcomp)
  have hmeas : MeasurableSet {y | L y ≤ 1} :=
    (isClosed_le L.continuous continuous_const).measurableSet
  rw [← setIntegral_indicator hmeas]
  refine tendsto_integral_of_dominated_convergence ((tsupport F).indicator B)
    (fun j => (continuous_coordDiv (((smooth_cut j).comp L.contDiff).smul hF)).aestronglyMeasurable)
    hint.restrict (fun j => ae_of_all _ fun x => ?_) (ae_of_all _ fun x => ?_)
  · by_cases hx : x ∈ tsupport F
    · rw [indicator_of_mem hx, Real.norm_eq_abs, coordDiv_cut_eq L hF]
      have hu : |cut j (L x)| ≤ 1 := by
        unfold cut profile
        rw [abs_of_nonneg (Real.smoothTransition.nonneg _)]
        exact Real.smoothTransition.le_one _
      exact (abs_add_le _ _).trans (add_le_add
        (by rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) hu)
        (cross_bound L hK hz hC hb j x))
    rw [indicator_of_notMem hx]
    have he : (fun y => cut j (L y) • F y) =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hx] with y hy
      simp [hy]
    rw [coordDiv_congr he]
    simp [coordDiv]
  · exact tendsto_const_nhds.congr' ((coordDiv_cut_eventually L hF x).mono fun _ h => h.symm)

variable {ι : Type*} (A : ι → (Fin n → ℝ) →L[ℝ] ℝ)

/-- Repeated or vacuous inequalities are allowed. The region need not be bounded
when the field has compact support. -/
theorem integral_coordDiv_finset (t : Finset ι) (hF : ContDiff ℝ 1 F)
    (hc : HasCompactSupport F) (hz : ∀ i ∈ t, ∀ x, A i x = 1 → A i (F x) = 0) :
    (∫ x in {y | ∀ i ∈ t, A i y ≤ 1}, coordDiv F x) = 0 := by
  classical
  induction t using Finset.induction_on generalizing F with
  | empty => simpa using integral_coordDiv hF hc
  | @insert i t _ ih =>
    have he : {y | ∀ a ∈ insert i t, A a y ≤ 1} =
        {y | ∀ a ∈ t, A a y ≤ 1} ∩ {y | A i y ≤ 1} := by
      ext y
      simp [and_comm]
    rw [he]
    have hlim := tendsto_integral_coordDiv_cut (A i) {y | ∀ a ∈ t, A a y ≤ 1}
      hF hc (hz i (Finset.mem_insert_self _ _))
    refine tendsto_nhds_unique hlim (tendsto_const_nhds.congr' (Eventually.of_forall fun j => ?_))
    symm
    apply ih (((smooth_cut j).comp (A i).contDiff).smul hF)
      (hc.smul_left (f := fun y => cut j (A i y)))
    intro a ha y hy
    change A a (cut j (A i y) • F y) = 0
    rw [map_smul, hz a (Finset.mem_insert_of_mem ha) y hy, smul_zero]

/-- Zero flux on a bounded intersection of half-spaces with right hand side one.
A compactly supported bump leaves the field unchanged in a neighborhood
of the entire region. -/
theorem integral_coordDiv_polyhedron [Fintype ι]
    (hb : Bornology.IsBounded {y | ∀ i, A i y ≤ 1})
    (hF : ContDiff ℝ 1 F) (hz : ∀ i x, A i x = 1 → A i (F x) = 0) :
    (∫ x in {y | ∀ i, A i y ≤ 1}, coordDiv F x) = 0 := by
  obtain ⟨r, hr, hsub⟩ := hb.subset_ball_lt 0 0
  let φ : ContDiffBump (0 : Fin n → ℝ) := ⟨r, r + 1, hr, lt_add_one r⟩
  let G (x : Fin n → ℝ) := φ x • F x
  have hG : ContDiff ℝ 1 G := (φ.contDiff (n := 1)).smul hF
  have hc : HasCompactSupport G := φ.hasCompactSupport.smul_right (f' := F)
  have hzG (i : ι) (_ : i ∈ Finset.univ) (x : Fin n → ℝ) (hx : A i x = 1) :
      A i (G x) = 0 := by simp only [G, map_smul, hz i x hx, smul_zero]
  have hm : MeasurableSet {y | ∀ i, A i y ≤ 1} := by
    simp only [Set.ofPred_forall]
    exact (isClosed_iInter fun i => isClosed_le (A i).continuous continuous_const).measurableSet
  calc
    _ = ∫ x in {y | ∀ i, A i y ≤ 1}, coordDiv G x := by
      refine setIntegral_congr_fun hm fun x hx => coordDiv_congr ?_
      filter_upwards [φ.eventuallyEq_one_of_mem_ball (hsub hx)] with y hy
      simp [G, hy]
    _ = 0 := by simpa using integral_coordDiv_finset A Finset.univ hG hc hzG

/-- Two inequalities per slab. No independence or normalization of their normals
is needed. -/
theorem integral_coordDiv_slabs [Fintype ι]
    (hb : Bornology.IsBounded {y | ∀ i, |A i y| ≤ 1})
    (hF : ContDiff ℝ 1 F) (hz : ∀ x i, |A i x| = 1 → A i (F x) = 0) :
    (∫ x in {y | ∀ i, |A i y| ≤ 1}, coordDiv F x) = 0 := by
  let D : ι ⊕ ι → (Fin n → ℝ) →L[ℝ] ℝ := Sum.elim A (fun i => -A i)
  have he : {y | ∀ i, |A i y| ≤ 1} = {y | ∀ a, D a y ≤ 1} := by
    ext y
    have hn (i : ι) : (-A i) y ≤ 1 ↔ -1 ≤ A i y := neg_le
    simp only [Set.mem_ofPred_eq, abs_le, forall_and, Sum.forall, D, Sum.elim_inl,
      Sum.elim_inr, hn]
    exact and_comm
  rw [he] at hb ⊢
  apply integral_coordDiv_polyhedron D hb hF
  rintro (i | i) x hx
  · change A i x = 1 at hx
    exact hz x i (by rw [hx, abs_one])
  · change -(A i x) = 1 at hx
    change -(A i (F x)) = 0
    rw [hz x i (by rw [← abs_neg, hx, abs_one]), neg_zero]

variable {Q : Matrix (Fin N) (Fin n) ℝ}

/-- The left inverse maps the ambient closed cube onto a set containing
the pullback of the cube. -/
theorem bounded_cube_preimage (hQ : Qᵀ * Q = 1) :
    Bornology.IsBounded {x : Fin n → ℝ | ∀ i, |(Q *ᵥ x) i| ≤ 1} := by
  let R := Qᵀ.mulVecLin.toContinuousLinearMap
  have hK : IsCompact (Set.Icc (fun _ : Fin N => (-1 : ℝ)) (fun _ => 1)) := isCompact_Icc
  apply (hK.image R.continuous).isBounded.subset
  intro x hx
  refine ⟨Q *ᵥ x, ⟨fun i => (abs_le.mp (hx i)).1, fun i => (abs_le.mp (hx i)).2⟩, ?_⟩
  change Qᵀ *ᵥ (Q *ᵥ x) = x
  rw [mulVec_mulVec, hQ, one_mulVec]

/-- Divergence formula in the coordinates of an orthonormal section frame,
with ordinary product Lebesgue measure. -/
theorem integral_coordDiv_zero (hQ : Qᵀ * Q = 1) (hF : ContDiff ℝ ∞ F)
    (hzero : ∀ (x : Fin n → ℝ) (i : Fin N), |(Q *ᵥ x) i| = 1 →
      (Qᵀ *ᵥ Pi.single i 1) ⬝ᵥ F x = 0) :
    (∫ x in {x : Fin n → ℝ | ∀ i, |(Q *ᵥ x) i| ≤ 1}, coordDiv F x) = 0 := by
  let A (i : Fin N) : (Fin n → ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj i).comp Q.mulVecLin.toContinuousLinearMap
  apply integral_coordDiv_slabs A (bounded_cube_preimage hQ) (hF.of_le (by simp))
  intro x i hx
  have h := hzero x i hx
  rw [dotProduct_comm, dotProduct_transpose_mulVec, dotProduct_comm, dotProduct_single_one] at h
  exact h

end CubeSections.Divergence
