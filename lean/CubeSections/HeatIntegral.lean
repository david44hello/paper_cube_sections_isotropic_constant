-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import CubeSections.Analysis

@[expose] public section

noncomputable section

namespace CubeSections.HeatIntegral

open Set Filter MeasureTheory
open scoped Topology

/-! Integration of the lower profiles from §2.
All integrals are over positive times. The value assigned to the integrand at zero
is irrelevant. -/

/-- Split at `a`. The head needs only a constant floor. On the tail,
the derivative of a decreasing primitive tending to zero provides the floor. -/
theorem integral_lower_of_tail {f F g : ℝ → ℝ} {a A : ℝ}
    (ha : 0 ≤ a) (hf : IntegrableOn f (Ioi 0))
    (hhead : ∀ s ∈ Ioc 0 a, -A ≤ f s)
    (htail : ∀ s ∈ Ioi a, g s ≤ f s)
    (hd : ∀ s ∈ Ici a, HasDerivAt F (g s) s)
    (hg : ∀ s ∈ Ioi a, g s ≤ 0) (hlim : Tendsto F atTop (𝓝 0)) :
    -A * a - F a ≤ ∫ s in Ioi 0, f s := by
  have hi := hf.mono_set (Ioi_subset_Ioi ha)
  have h₁ := setIntegral_ge_of_const_le_real measurableSet_Ioc measure_Ioc_lt_top.ne
    hhead (hf.mono_set Ioc_subset_Ioi_self)
  rw [Real.volume_real_Ioc_of_le ha, sub_zero] at h₁
  have h₂ := setIntegral_mono_on (integrableOn_Ioi_deriv_of_nonpos' hd hg hlim)
    hi measurableSet_Ioi htail
  rw [integral_Ioi_of_hasDerivAt_of_nonpos' hd hg hlim] at h₂
  rw [← intervalIntegral.integral_interval_add_Ioi hf hi, intervalIntegral.integral_of_le ha]
  linarith only [h₁, h₂]

/-- Primitive of the inverse-square lower profile. -/
theorem hasDerivAt_inv_tail {s : ℝ} (hs : 0 < s) (B : ℝ) :
    HasDerivAt (fun t => B / t) (-(B / s ^ 2)) s := by
  simpa [Pi.div_def, neg_div] using (hasDerivAt_const s B).div (hasDerivAt_id' s) hs.ne'

/-- Constant floor up to a free cutoff and inverse-square floor thereafter. -/
theorem integral_lower_inv_sq {f : ℝ → ℝ} {a A B : ℝ}
    (ha : 0 < a) (hB : 0 ≤ B) (hf : IntegrableOn f (Ioi 0))
    (hhead : ∀ s ∈ Ioc 0 a, -A ≤ f s)
    (htail : ∀ s ∈ Ioi a, -(B / s ^ 2) ≤ f s) :
    -A * a - B / a ≤ ∫ s in Ioi 0, f s := by
  refine integral_lower_of_tail (F := fun s => B / s) (g := fun s => -(B / s ^ 2))
    ha.le hf hhead htail ?_ (fun _ _ => neg_nonpos.mpr (by positivity))
    (tendsto_const_nhds.div_atTop tendsto_id)
  exact fun _ hs => hasDerivAt_inv_tail (ha.trans_le hs) B

/-- Integrate the minimum exactly by splitting at a crossing of the two terms. -/
theorem integral_min_inv_sq {A B a : ℝ} (hA : 0 ≤ A) (ha : 0 < a) (hab : A * a ^ 2 = B) :
    (∫ s in Ioi (0 : ℝ), min A (B / s ^ 2)) = A * a + B / a := by
  have hB : 0 ≤ B := hab ▸ mul_nonneg hA (sq_nonneg a)
  have hhead : EqOn (fun s => min A (B / s ^ 2)) (fun _ => A) (Ioc 0 a) := by
    intro s hs
    exact min_eq_left ((le_div_iff₀ (pow_pos hs.1 2)).mpr
      ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs.1.le hs.2 2) hA).trans_eq hab))
  have htail : EqOn (fun s => min A (B / s ^ 2)) (fun s => B / s ^ 2) (Ioi a) := by
    intro s hs
    exact min_eq_right ((div_le_iff₀ (pow_pos (ha.trans hs) 2)).mpr
      (hab.symm.trans_le (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha.le hs.out.le 2) hA)))
  have hd : ∀ s ∈ Ici a, HasDerivAt (fun t => -(B / t)) (B / s ^ 2) s := by
    intro s hs
    simpa only [Pi.neg_def, neg_neg] using (hasDerivAt_inv_tail (ha.trans_le hs) B).neg
  have ht : Tendsto (fun s : ℝ => -(B / s)) atTop (𝓝 0) := by
    simpa only [neg_zero] using
      (show Tendsto (fun s : ℝ => B / s) atTop (𝓝 0) from
        tendsto_const_nhds.div_atTop tendsto_id).neg
  have hp : ∀ s ∈ Ioi a, 0 ≤ B / s ^ 2 := fun s _ => by positivity
  have hi : IntegrableOn (fun _ => A) (Ioc 0 a) := integrableOn_const measure_Ioc_lt_top.ne
  have hj := integrableOn_Ioi_deriv_of_nonneg' hd hp ht
  rw [← Ioc_union_Ioi_eq_Ioi ha.le, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
    (hi.congr_fun hhead.symm measurableSet_Ioc) (hj.congr_fun htail.symm measurableSet_Ioi),
    setIntegral_congr_fun measurableSet_Ioc hhead, setIntegral_congr_fun measurableSet_Ioi htail,
    setIntegral_const, Real.volume_real_Ioc_of_le ha.le, smul_eq_mul,
    integral_Ioi_of_hasDerivAt_of_nonneg' hd hp ht]
  ring

/-- The exact general loss integral, also valid for zero parameters. -/
theorem integral_general_profile {k δ : ℝ} (hk : 0 ≤ k) (hδ : 0 ≤ δ) :
    (∫ s in Ioi (0 : ℝ), min (3 * k) (27 * δ / (64 * s ^ 2))) =
      9 / 4 * Real.sqrt (k * δ) := by
  rcases hk.eq_or_lt with rfl | hk
  · have h : ∀ s : ℝ, 0 ≤ 27 * δ / (64 * s ^ 2) := fun _ => by positivity
    simp [min_eq_left (h _)]
  rcases hδ.eq_or_lt with rfl | hδ
  · simp [min_eq_right (show 0 ≤ 3 * k by positivity)]
  let a := 3 * Real.sqrt (k * δ) / (8 * k)
  have ha : 0 < a := by unfold a; positivity
  have hsqrt := Real.sq_sqrt (mul_pos hk hδ).le
  have hab : 3 * k * a ^ 2 = 27 * δ / 64 := by
    unfold a
    field_simp
    nlinarith only [hsqrt]
  simp_rw [← div_div (27 * δ) 64]
  rw [integral_min_inv_sq (by positivity) ha hab]
  unfold a
  field_simp
  nlinarith only [hsqrt]

theorem integrableOn_general_profile {k δ : ℝ} (hk : 0 ≤ k) (hδ : 0 ≤ δ) :
    IntegrableOn (fun s : ℝ => min (3 * k) (27 * δ / (64 * s ^ 2))) (Ioi 0) := by
  rcases hk.eq_or_lt with rfl | hk
  · have h : ∀ s : ℝ, 0 ≤ 27 * δ / (64 * s ^ 2) := fun _ => by positivity
    simp [min_eq_left (h _)]
  rcases hδ.eq_or_lt with rfl | hδ
  · simp [min_eq_right (show 0 ≤ 3 * k by positivity)]
  by_contra h
  have he := integral_general_profile hk.le hδ.le
  rw [integral_undef h] at he
  exact (show 0 < 9 / 4 * Real.sqrt (k * δ) by positivity).ne he

/-- General estimate with the optimized cutoff, including vanishing coefficients. -/
theorem integral_lower_general {f : ℝ → ℝ} {k δ : ℝ}
    (hk : 0 ≤ k) (hδ : 0 ≤ δ) (hf : IntegrableOn f (Ioi 0))
    (hp : ∀ s : ℝ, 0 < s → -min (3 * k) (27 * δ / (64 * s ^ 2)) ≤ f s) :
    -(9 / 4) * Real.sqrt (k * δ) ≤ ∫ s in Ioi 0, f s := by
  have h := setIntegral_mono_on (integrableOn_general_profile hk hδ).neg hf
    measurableSet_Ioi (fun s hs => hp s hs)
  simpa only [Pi.neg_def, integral_neg, integral_general_profile hk hδ, neg_mul] using h

/-- Positive-time tail primitive for the term with one power of time. -/
def logTail (s : ℝ) : ℝ := Real.log (1 + 1 / (3 * s)) - 1 / (1 + 3 * s)

theorem hasDerivAt_logTail {s : ℝ} (hs : 0 < s) :
    HasDerivAt logTail (-(1 / (s * (1 + 3 * s) ^ 2))) s := by
  have h₁ := (hasDerivAt_id' s).const_mul (3 : ℝ)
  have h₂ := (hasDerivAt_const s (1 : ℝ)).div h₁ (by dsimp; positivity)
  have h₃ := (h₂.const_add 1).log (by simp only [Pi.div_apply]; positivity)
  have h₄ := (hasDerivAt_const s (1 : ℝ)).div (h₁.const_add 1) (by dsimp; positivity)
  convert h₃.sub h₄ using 1
  · rfl
  simp only [Pi.div_apply]
  field_simp
  ring

theorem tendsto_logTail : Tendsto logTail atTop (𝓝 0) := by
  have h : Tendsto (fun s : ℝ => 3 * s) atTop atTop :=
    tendsto_id.const_mul_atTop (by norm_num)
  have h₁ : Tendsto (fun s : ℝ => 1 + 1 / (3 * s)) atTop (𝓝 (1 + 0)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.div_atTop h)
  have h₂ : Tendsto (fun s : ℝ => 1 / (1 + 3 * s)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_left _ _ h)
  unfold logTail
  simpa only [add_zero, Real.log_one, sub_zero] using (h₁.log (by norm_num)).sub h₂

/-- The numerical logarithm bound from §2, certified by the exponential series. -/
theorem log_bound : Real.log (1 + 2 / (3 * 0.006)) < 4.72 := by
  apply (Real.log_lt_iff_lt_exp (by norm_num)).mpr
  refine lt_of_lt_of_le ?_ (Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 4.72) 14)
  norm_num [Finset.sum_range_succ, Nat.factorial]

/-- Exact integral of the logarithmic kernel on every positive tail. -/
theorem integral_log_kernel {a : ℝ} (ha : 0 < a) :
    (∫ s in Ioi a, 1 / (s * (1 + 3 * s) ^ 2)) = logTail a := by
  have hd : ∀ s ∈ Ici a, HasDerivAt (fun t => -logTail t)
      (1 / (s * (1 + 3 * s) ^ 2)) s := by
    intro s hs
    simpa only [neg_neg, Pi.neg_def] using (hasDerivAt_logTail (ha.trans_le hs)).neg
  have ht : Tendsto (fun t => -logTail t) atTop (𝓝 0) := by
    simpa only [neg_zero] using tendsto_logTail.neg
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hd (fun s hs => by
    have : 0 < s := ha.trans hs
    positivity) ht]
  ring

/-- Integrate the sum of the logarithmic kernel and an inverse square.
The coefficients and the splitting time may be chosen independently. -/
theorem integral_lower_log_inv_sq {f : ℝ → ℝ} {a A B C : ℝ}
    (ha : 0 < a) (hB : 0 ≤ B) (hC : 0 ≤ C) (hf : IntegrableOn f (Ioi 0))
    (hhead : ∀ s ∈ Ioc 0 a, -A ≤ f s)
    (htail : ∀ s ∈ Ioi a, -(B / (s * (1 + 3 * s) ^ 2) + C / s ^ 2) ≤ f s) :
    -A * a - (B * logTail a + C / a) ≤ ∫ s in Ioi 0, f s := by
  refine integral_lower_of_tail (F := fun s => B * logTail s + C / s)
    (g := fun s => -(B / (s * (1 + 3 * s) ^ 2) + C / s ^ 2)) ha.le hf hhead htail ?_ ?_ ?_
  · intro s hs
    have hs' : 0 < s := ha.trans_le hs
    convert ((hasDerivAt_logTail hs').const_mul B).add (hasDerivAt_inv_tail hs' C) using 1
    ring
  · intro s hs
    have : 0 < s := ha.trans hs
    exact neg_nonpos.mpr (by positivity)
  · have ht : Tendsto (fun s : ℝ => C / s) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    simpa only [mul_zero, add_zero] using (tendsto_logTail.const_mul B).add ht

/-- The bound before rounding, valid with any positive upper bound `b` in the
pointwise estimate. The square denominator is dropped only on the second term. -/
theorem integral_lower_small_explicit {f : ℝ → ℝ} {k b : ℝ}
    (hk : 0 ≤ k) (hb : 0 < b) (hf : IntegrableOn f (Ioi 0))
    (hhead : ∀ s ∈ Ioc 0 (b / 2), -(3 * k) ≤ f s)
    (htail : ∀ s : ℝ, b / 2 < s →
      -(k / (1 + 3 * s) ^ 2 * (0.6 * b / s + 0.124 * b ^ 2 / s ^ 2)) ≤ f s) :
    -(k * b * (1.5 + 0.6 * (Real.log (1 + 2 / (3 * b)) - 1 / (1 + 3 * b / 2)) +
      0.248)) ≤ ∫ s in Ioi 0, f s := by
  have ha : 0 < b / 2 := by positivity
  have hp : ∀ s ∈ Ioi (b / 2),
      -(k * (0.6 * b) / (s * (1 + 3 * s) ^ 2) + k * (0.124 * b ^ 2) / s ^ 2) ≤ f s := by
    intro s hs
    have hs' : 0 < s := ha.trans hs
    refine le_trans (neg_le_neg ?_) (htail s hs)
    rw [mul_add]
    refine add_le_add (le_of_eq ?_) ?_
    · rw [div_mul_div_comm, mul_comm ((1 + 3 * s) ^ 2)]
    · have hden : 1 ≤ (1 + 3 * s) ^ 2 := one_le_pow₀ (by linarith)
      calc
        _ ≤ k * (0.124 * b ^ 2 / s ^ 2) :=
          mul_le_mul_of_nonneg_right (div_le_self hk hden) (by positivity)
        _ = _ := by ring
  refine le_trans (le_of_eq ?_) (integral_lower_log_inv_sq ha (by positivity)
    (by positivity) hf hhead hp)
  unfold logTail
  rw [show 1 / (3 * (b / 2)) = 2 / (3 * b) by ring,
      show 3 * (b / 2) = 3 * b / 2 by ring]
  field_simp
  ring

theorem small_loss_lt :
    (0.006 : ℝ) * (1.5 + 0.6 * (Real.log (1 + 2 / (3 * 0.006)) -
      1 / (1 + 3 * 0.006 / 2)) + 0.248) < 0.024 := by
  linarith only [log_bound]

/-- The strict small-parameter estimate for an abstract heat integrand. -/
theorem integral_lower_small {f : ℝ → ℝ} {k : ℝ}
    (hk : 0 < k) (hf : IntegrableOn f (Ioi 0))
    (hhead : ∀ s ∈ Ioc 0 (0.006 / 2), -(3 * k) ≤ f s)
    (htail : ∀ s : ℝ, 0.006 / 2 < s →
      -(k / (1 + 3 * s) ^ 2 * (0.6 * 0.006 / s + 0.124 * 0.006 ^ 2 / s ^ 2)) ≤ f s) :
    -0.024 * k < ∫ s in Ioi 0, f s := by
  refine lt_of_lt_of_le ?_ (integral_lower_small_explicit hk.le (by norm_num) hf hhead htail)
  linarith only [mul_lt_mul_of_pos_left small_loss_lt hk]

/-- The elementary head bound shared by the two applications. -/
theorem heat_floor {k s j : ℝ} (hk : 0 ≤ k) (hs : 0 < s) (hj : 0 ≤ j) :
    -(3 * k) ≤ j - k / (s + 1 / 3) := by
  have h : k / (s + 1 / 3) ≤ 3 * k := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_nonneg hs.le hk]
  linarith

/-- General volume estimate in §2, given the heat identity and the pointwise
minimum bound for the heat integrand. -/
theorem heat_lower_general {J : ℝ → ℝ} {V k δ : ℝ}
    (hk : 0 ≤ k) (hδ : 0 ≤ δ)
    (hheat : V = ∫ s in Ioi (0 : ℝ), J s - k / (s + 1 / 3))
    (hf : IntegrableOn (fun s => J s - k / (s + 1 / 3)) (Ioi 0))
    (hp : ∀ s : ℝ, 0 < s →
      -min (3 * k) (27 * δ / (64 * s ^ 2)) ≤ J s - k / (s + 1 / 3)) :
    -(9 / 4) * Real.sqrt (k * δ) ≤ V := by
  rw [hheat]
  exact integral_lower_general hk hδ hf hp

/-- Small volume estimate in §2. The pointwise hypothesis on the tail is
used with the fixed majorant 0.006 for m. -/
theorem heat_lower_small {J : ℝ → ℝ} {V k : ℝ}
    (hk : 0 < k)
    (hheat : V = ∫ s in Ioi (0 : ℝ), J s - k / (s + 1 / 3))
    (hf : IntegrableOn (fun s => J s - k / (s + 1 / 3)) (Ioi 0))
    (hJ : ∀ s ∈ Ioc 0 (0.006 / 2), 0 ≤ J s)
    (hp : ∀ s : ℝ, 0.006 / 2 < s →
      k / (s + 1 / 3) - k / (1 + 3 * s) ^ 2 *
        (0.6 * 0.006 / s + 0.124 * 0.006 ^ 2 / s ^ 2) ≤ J s) :
    -0.024 * k < V := by
  rw [hheat]
  apply integral_lower_small hk hf (fun s hs => heat_floor hk.le hs.1 (hJ s hs))
  intro s hs
  linarith only [hp s hs]

/-- If the available pointwise bound uses the actual parameter `m`, enlarge
its loss to the one at 0.006 on the shorter tail. -/
theorem heat_lower_small_of_le {J : ℝ → ℝ} {V k m : ℝ}
    (hk : 0 < k) (hm : 0 ≤ m) (hm' : m ≤ 0.006)
    (hheat : V = ∫ s in Ioi (0 : ℝ), J s - k / (s + 1 / 3))
    (hf : IntegrableOn (fun s => J s - k / (s + 1 / 3)) (Ioi 0))
    (hJ : ∀ s ∈ Ioc 0 (0.006 / 2), 0 ≤ J s)
    (hp : ∀ s : ℝ, m / 2 < s →
      k / (s + 1 / 3) - k / (1 + 3 * s) ^ 2 *
        (0.6 * m / s + 0.124 * m ^ 2 / s ^ 2) ≤ J s) :
    -0.024 * k < V := by
  apply heat_lower_small hk hheat hf hJ
  intro s hs
  have hs' : 0 < s := by linarith
  refine le_trans ?_ (hp s (by linarith))
  gcongr

/-! ### Recovering integrability from a primitive

With finite limiting values of a primitive at both ends, an inverse-square lower
bound at infinity and a constant lower bound near zero suffice for absolute
integrability. The derivative need not be assumed continuous or bounded above. -/

/-- Correct the primitive separately on the head and the tail to make its
derivative nonnegative. Both corrections have integrable derivatives. -/
theorem integrableOn_of_deriv_lower {f H : ℝ → ℝ} {L A B a : ℝ}
    (h₀ : ContinuousWithinAt H (Ici 0) 0)
    (hd : ∀ s : ℝ, 0 < s → HasDerivAt H (f s) s)
    (htop : Tendsto H atTop (𝓝 L))
    (ha : 0 < a) (hB : 0 ≤ B)
    (hhead : ∀ s ∈ Ioc 0 a, -A ≤ f s)
    (htail : ∀ s ∈ Ioi a, -(B / s ^ 2) ≤ f s) :
    IntegrableOn f (Ioi 0) := by
  have hc : ContinuousOn H (Icc 0 a) := by
    intro s hs
    rcases hs.1.eq_or_lt with rfl | hs'
    · exact h₀.mono Icc_subset_Ici_self
    · exact (hd s hs').continuousAt.continuousWithinAt
  have h₁ : IntegrableOn (fun s => f s + A) (Ioc 0 a) := by
    apply intervalIntegral.integrableOn_deriv_of_nonneg
      (g := fun s => H s + A * s) (hc.add (continuous_const.mul continuous_id).continuousOn)
    · intro s hs
      simpa only [mul_one, Pi.add_def] using
        (hd s hs.1).add ((hasDerivAt_id' s).const_mul A)
    · intro s hs
      linarith only [hhead s ⟨hs.1, hs.2.le⟩]
  have h₂ : ∀ s ∈ Ici a, HasDerivAt (fun t => B / t) (-(B / s ^ 2)) s :=
    fun _ hs => hasDerivAt_inv_tail (ha.trans_le hs) B
  have ht : Tendsto (fun s : ℝ => B / s) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have h₃ := integrableOn_Ioi_deriv_of_nonpos' h₂
    (fun s _ => neg_nonpos.mpr (by positivity)) ht
  have h₄ : IntegrableOn (fun s => f s - -(B / s ^ 2)) (Ioi a) := by
    refine integrableOn_Ioi_deriv_of_nonneg' (g := fun s => H s - B / s)
      ?_ (fun s hs => sub_nonneg.mpr (htail s hs)) (htop.sub ht)
    intro s hs
    exact (hd s (ha.trans_le hs)).sub (h₂ s hs)
  rw [← Ioc_union_Ioi_eq_Ioi ha.le]
  apply IntegrableOn.union
  · have hA : IntegrableOn (fun _ => A) (Ioc 0 a) := integrableOn_const measure_Ioc_lt_top.ne
    simpa only [Pi.sub_def, add_sub_cancel_right] using h₁.sub hA
  · simpa only [Pi.add_def, sub_add_cancel] using h₄.add h₃

/-- In this formulation `H` is twice the logarithm of the density ratio
in §2. Its derivative has the opposite sign to the heat integrand. -/
theorem heat_identity_of_deriv {J H : ℝ → ℝ} {k : ℝ}
    (h₀ : ContinuousWithinAt H (Ici 0) 0)
    (hd : ∀ s : ℝ, 0 < s → HasDerivAt H (k / (s + 1 / 3) - J s) s)
    (htop : Tendsto H atTop (𝓝 0))
    (hf : IntegrableOn (fun s => J s - k / (s + 1 / 3)) (Ioi 0)) :
    H 0 = ∫ s in Ioi (0 : ℝ), J s - k / (s + 1 / 3) := by
  have h : ∀ s ∈ Ioi (0 : ℝ), HasDerivAt (-H) (J s - k / (s + 1 / 3)) s := by
    intro s hs
    simpa only [neg_sub] using (hd s hs).neg
  rw [integral_Ioi_of_hasDerivAt_of_tendsto h₀.neg h hf htop.neg]
  simp

/-- General estimate directly from the differential heat identity and endpoint
limits. Integrability follows from the same pointwise estimate. -/
theorem heat_lower_general_of_deriv {J H : ℝ → ℝ} {k δ : ℝ}
    (hk : 0 ≤ k) (hδ : 0 ≤ δ)
    (h₀ : ContinuousWithinAt H (Ici 0) 0)
    (hd : ∀ s : ℝ, 0 < s → HasDerivAt H (k / (s + 1 / 3) - J s) s)
    (htop : Tendsto H atTop (𝓝 0))
    (hp : ∀ s : ℝ, 0 < s →
      -min (3 * k) (27 * δ / (64 * s ^ 2)) ≤ J s - k / (s + 1 / 3)) :
    -(9 / 4) * Real.sqrt (k * δ) ≤ H 0 := by
  have hi : IntegrableOn (fun s => J s - k / (s + 1 / 3)) (Ioi 0) := by
    refine integrableOn_of_deriv_lower (a := 1) (A := 3 * k) (B := 27 * δ / 64)
      h₀.neg ?_ htop.neg zero_lt_one (by positivity) ?_ ?_
    · intro s hs
      simpa only [neg_sub] using (hd s hs).neg
    · exact fun s hs => (neg_le_neg (min_le_left _ _)).trans (hp s hs.1)
    · intro s hs
      rw [div_div]
      exact (neg_le_neg (min_le_right _ _)).trans (hp s (zero_lt_one.trans hs))
  exact heat_lower_general hk hδ (heat_identity_of_deriv h₀ hd htop hi) hi hp

/-- Small-parameter estimate directly from the differential heat identity.
A coarse inverse-square tail suffices for integrability alone. The final bound
still uses the exact logarithmic integral. -/
theorem heat_lower_small_of_deriv {J H : ℝ → ℝ} {k : ℝ}
    (hk : 0 < k)
    (h₀ : ContinuousWithinAt H (Ici 0) 0)
    (hd : ∀ s : ℝ, 0 < s → HasDerivAt H (k / (s + 1 / 3) - J s) s)
    (htop : Tendsto H atTop (𝓝 0))
    (hJ : ∀ s ∈ Ioc 0 (0.006 / 2), 0 ≤ J s)
    (hp : ∀ s : ℝ, 0.006 / 2 < s →
      k / (s + 1 / 3) - k / (1 + 3 * s) ^ 2 *
        (0.6 * 0.006 / s + 0.124 * 0.006 ^ 2 / s ^ 2) ≤ J s) :
    -0.024 * k < H 0 := by
  have ha : (0 : ℝ) < 0.006 / 2 := by norm_num
  have hi : IntegrableOn (fun s => J s - k / (s + 1 / 3)) (Ioi 0) := by
    refine integrableOn_of_deriv_lower (A := 3 * k)
      (B := k * (0.6 * 0.006 + 0.124 * 0.006 ^ 2))
      h₀.neg ?_ htop.neg ha (by positivity)
      (fun s hs => heat_floor hk.le hs.1 (hJ s hs)) ?_
    · intro s hs
      simpa only [neg_sub] using (hd s hs).neg
    · intro s hs
      have hs' : 0 < s := ha.trans hs
      have h₁ : k / (1 + 3 * s) ^ 2 ≤ k / s :=
        div_le_div_of_nonneg_left hk.le hs' (by nlinarith [sq_nonneg s])
      have h₂ : k / (1 + 3 * s) ^ 2 ≤ k :=
        div_le_self hk.le (one_le_pow₀ (by linarith))
      have he : k / (1 + 3 * s) ^ 2 * (0.6 * 0.006 / s + 0.124 * 0.006 ^ 2 / s ^ 2) ≤
          k * (0.6 * 0.006 + 0.124 * 0.006 ^ 2) / s ^ 2 := by
        rw [mul_add]
        refine le_trans (add_le_add (mul_le_mul_of_nonneg_right h₁ (by positivity))
          (mul_le_mul_of_nonneg_right h₂ (by positivity))) (le_of_eq ?_)
        ring
      linarith only [he, hp s hs]
  exact heat_lower_small hk (heat_identity_of_deriv h₀ hd htop hi) hi hJ hp

end CubeSections.HeatIntegral
