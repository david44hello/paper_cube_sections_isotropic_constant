-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import CubeSections.Analysis

@[expose] public section

noncomputable section

namespace CubeSections.Primitives

open Set MeasureTheory
open scoped Interval Topology ContDiff

/-! The three products in §6 are left primitives. We use closed-interval derivatives,
so none of the integral identities depends on how the test is defined off the interval. -/

abbrev I : Set ℝ := Icc (-1 : ℝ) 1

def w (x : ℝ) : ℝ := 1 - x ^ 2

def avg (f : ℝ → ℝ) : ℝ := (∫ t in (-1 : ℝ)..1, f t) / 2

def prim (f : ℝ → ℝ) (x : ℝ) : ℝ := ∫ t in (-1 : ℝ)..x, f t

abbrev wu (p : ℝ → ℝ) := prim p
abbrev wh (p : ℝ → ℝ) := prim (fun t => w t * p t)
abbrev wv (p : ℝ → ℝ) := prim (wu p)

variable {p f g : ℝ → ℝ} {x : ℝ}

private theorem ends : (-1 : ℝ) ≤ 1 := by norm_num

theorem w_neg (x : ℝ) : w (-x) = w x := by simp [w]

theorem w_cont : Continuous w := by unfold w; fun_prop

theorem hasDerivAt_w (x : ℝ) : HasDerivAt w (-2 * x) x := by
  unfold w
  convert ((hasDerivAt_id' x).pow 2).const_sub 1 using 1
  ring

theorem prim_left (f : ℝ → ℝ) : prim f (-1) = 0 := by simp [prim]

theorem prim_right (hf : avg f = 0) : prim f 1 = 0 := by
  unfold avg at hf
  unfold prim
  linarith

theorem prim_hasDerivWithinAt (hf : ContinuousOn f I) (hx : x ∈ I) :
    HasDerivWithinAt (prim f) (f x) I x := by
  have : Fact (x ∈ Icc (-1 : ℝ) 1) := ⟨hx⟩
  have hi := (hf.mono (Icc_subset_Icc_right hx.2)).intervalIntegrable_of_Icc
    (μ := volume) hx.1
  exact intervalIntegral.integral_hasDerivWithinAt_right hi
    ⟨I, self_mem_nhdsWithin, hf.aestronglyMeasurable measurableSet_Icc⟩ (hf x hx)

theorem prim_cont (hf : ContinuousOn f I) : ContinuousOn (prim f) I :=
  fun _ hx => (prim_hasDerivWithinAt hf hx).continuousWithinAt

theorem prim_hasDerivAt (hf : ContinuousOn f I) (hx : x ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt (prim f) (f x) x :=
  (prim_hasDerivWithinAt hf (mem_Icc_of_Ioo hx)).hasDerivAt (Icc_mem_nhds hx.1 hx.2)

theorem wh_hasDerivWithinAt (hp : ContinuousOn p I) (hx : x ∈ I) :
    HasDerivWithinAt (wh p) (w x * p x) I x :=
  prim_hasDerivWithinAt (w_cont.continuousOn.mul hp) hx

theorem wv_hasDerivWithinAt (hp : ContinuousOn p I) (hx : x ∈ I) :
    HasDerivWithinAt (wv p) (wu p x) I x :=
  prim_hasDerivWithinAt (prim_cont hp) hx

theorem avg_wp (hp : ContinuousOn p I) :
    avg (fun t => w t * p t) = avg p - avg (fun t => t ^ 2 * p t) := by
  have h₂ : ContinuousOn (fun t => t ^ 2 * p t) I := (continuousOn_id.pow 2).mul hp
  unfold avg
  simp only [w, sub_mul, one_mul]
  rw [intervalIntegral.integral_sub (hp.intervalIntegrable_of_Icc ends)
    (h₂.intervalIntegrable_of_Icc ends)]
  ring

theorem avg_wp_zero (hp : ContinuousOn p I) (h₀ : avg p = 0)
    (h₂ : avg (fun t => t ^ 2 * p t) = 0) : avg (fun t => w t * p t) = 0 := by
  rw [avg_wp hp, h₀, h₂, sub_zero]

theorem wh_right (hp : ContinuousOn p I) (h₀ : avg p = 0)
    (h₂ : avg (fun t => t ^ 2 * p t) = 0) : wh p 1 = 0 :=
  prim_right (avg_wp_zero hp h₀ h₂)

private theorem split_at (hf : ContinuousOn f I) (hx : x ∈ I) :
    prim f x + (∫ t in x..1, f t) = prim f 1 :=
  intervalIntegral.integral_add_adjacent_intervals
    ((hf.mono (Icc_subset_Icc_right hx.2)).intervalIntegrable_of_Icc hx.1)
    ((hf.mono (Icc_subset_Icc_left hx.1)).intervalIntegrable_of_Icc hx.2)

private theorem reflect (f : ℝ → ℝ) (x : ℝ) :
    prim f (-x) = ∫ t in x..1, f (-t) := by
  rw [intervalIntegral.integral_comp_neg]
  rfl

theorem prim_odd (hf : ContinuousOn f I) (he : ∀ t ∈ I, f (-t) = f t)
    (h₀ : avg f = 0) (hx : x ∈ I) : prim f (-x) = -prim f x := by
  have hr : prim f (-x) = ∫ t in x..1, f t := by
    rw [reflect]
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hx.2]
    exact fun t ht => he t (Icc_subset_Icc_left hx.1 ht)
  have hs := split_at hf hx
  rw [prim_right h₀, ← hr] at hs
  linarith

theorem avg_odd (ho : ∀ t ∈ I, f (-t) = -f t) : avg f = 0 := by
  have hr : (∫ t in (-1 : ℝ)..1, f (-t)) = ∫ t in (-1 : ℝ)..1, -f t := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le ends]
    exact ho
  rw [intervalIntegral.integral_comp_neg, neg_neg, intervalIntegral.integral_neg] at hr
  unfold avg
  linarith

theorem prim_even (hf : ContinuousOn f I) (ho : ∀ t ∈ I, f (-t) = -f t)
    (hx : x ∈ I) : prim f (-x) = prim f x := by
  have hr : prim f (-x) = ∫ t in x..1, -f t := by
    rw [reflect]
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hx.2]
    exact fun t ht => ho t (Icc_subset_Icc_left hx.1 ht)
  rw [intervalIntegral.integral_neg] at hr
  have hs := split_at hf hx
  rw [prim_right (avg_odd ho)] at hs
  linarith

theorem wh_odd (hp : ContinuousOn p I) (he : ∀ t ∈ I, p (-t) = p t)
    (h₀ : avg p = 0) (h₂ : avg (fun t => t ^ 2 * p t) = 0)
    (hx : x ∈ I) : wh p (-x) = -wh p x :=
  prim_odd (w_cont.continuousOn.mul hp) (fun t ht => by rw [w_neg, he t ht])
    (avg_wp_zero hp h₀ h₂) hx

theorem avg_wu_zero (hp : ContinuousOn p I) (he : ∀ t ∈ I, p (-t) = p t)
    (h₀ : avg p = 0) : avg (wu p) = 0 :=
  avg_odd (fun _ ht => prim_odd hp he h₀ ht)

theorem wv_right (hp : ContinuousOn p I) (he : ∀ t ∈ I, p (-t) = p t)
    (h₀ : avg p = 0) : wv p 1 = 0 :=
  prim_right (avg_wu_zero hp he h₀)

theorem wv_even (hp : ContinuousOn p I) (he : ∀ t ∈ I, p (-t) = p t)
    (h₀ : avg p = 0) (hx : x ∈ I) : wv p (-x) = wv p x :=
  prim_even (prim_cont hp) (fun _ ht => prim_odd hp he h₀ ht) hx

/-! ### The two integrations by parts -/

theorem avg_parts {g' : ℝ → ℝ} (hf : ContinuousOn f I) (h₀ : avg f = 0)
    (hg : ∀ t ∈ I, HasDerivAt g (g' t) t) (hc : ContinuousOn g' I) :
    avg (fun t => g' t * prim f t) = -avg (fun t => g t * f t) := by
  have eq := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivWithinAt
    (u := g) (v := prim f) (u' := g') (v' := f)
    (a := -1) (b := 1)
    (by rw [uIcc_of_le ends]; exact fun t ht => (hg t ht).hasDerivWithinAt)
    (by rw [uIcc_of_le ends]; exact fun _ ht => prim_hasDerivWithinAt hf ht)
    (hc.intervalIntegrable_of_Icc ends) (hf.intervalIntegrable_of_Icc ends)
  rw [prim_right h₀, prim_left, mul_zero, mul_zero] at eq
  unfold avg
  rw [eq]
  ring

theorem avg_wv (hp : ContinuousOn p I) (he : ∀ t ∈ I, p (-t) = p t)
    (h₀ : avg p = 0) :
    avg (wv p) = -avg (fun t => t * wu p t) := by
  simpa only [one_mul] using avg_parts (g := fun t => t) (g' := fun _ => 1)
    (prim_cont hp) (avg_wu_zero hp he h₀) (fun t _ => hasDerivAt_id' t) continuousOn_const

theorem avg_const_mul (c : ℝ) (f : ℝ → ℝ) :
    avg (fun t => c * f t) = c * avg f := by
  unfold avg
  rw [intervalIntegral.integral_const_mul]
  ring

theorem avg_sub (hf : ContinuousOn f I) (hg : ContinuousOn g I) :
    avg (fun t => f t - g t) = avg f - avg g := by
  unfold avg
  rw [intervalIntegral.integral_sub (hf.intervalIntegrable_of_Icc ends)
    (hg.intervalIntegrable_of_Icc ends)]
  ring

theorem neg_avg_t_wu (hp : ContinuousOn p I) (h₀ : avg p = 0) :
    -avg (fun t => t * wu p t) = (1 / 2) * avg (fun t => t ^ 2 * p t) := by
  have eq := avg_parts (g := fun t => (1 / 2) * t ^ 2) (g' := fun t => t) hp h₀
    (fun t _ => by
      convert ((hasDerivAt_id' t).pow 2).const_mul (1 / 2 : ℝ) using 1
      ring) continuousOn_id
  simp only [mul_assoc, avg_const_mul] at eq
  rw [eq, neg_neg]

theorem avg_wv_zero (hp : ContinuousOn p I) (he : ∀ t ∈ I, p (-t) = p t)
    (h₀ : avg p = 0) (h₂ : avg (fun t => t ^ 2 * p t) = 0) : avg (wv p) = 0 := by
  rw [avg_wv hp he h₀, neg_avg_t_wu hp h₀, h₂, mul_zero]

theorem hasDerivAt_tw (x : ℝ) :
    HasDerivAt (fun t => t * w t) (3 * w x - 2) x := by
  convert (hasDerivAt_id' x).mul (hasDerivAt_w x) using 1
  unfold w
  ring

theorem avg_wv_factor (hp : ContinuousOn p I) (hz : avg (wu p) = 0) :
    avg (fun t => wv p t * (3 * w t - 2)) = -avg (fun t => t * w t * wu p t) := by
  have eq := avg_parts (g := fun t => t * w t) (g' := fun t => 3 * w t - 2)
    (prim_cont hp) hz (fun t _ => hasDerivAt_tw t)
    ((continuousOn_const.mul w_cont.continuousOn).sub continuousOn_const)
  simp_rw [mul_comm (wv p _) (3 * w _ - 2)]
  exact eq

theorem neg_avg_tw_wu (hp : ContinuousOn p I) (h₀ : avg p = 0) :
    -avg (fun t => t * w t * wu p t) =
      avg (fun t => (t ^ 2 / 2 - t ^ 4 / 4) * p t) := by
  have eq := avg_parts (g := fun t => t ^ 2 / 2 - t ^ 4 / 4) (g' := fun t => t * w t)
    hp h₀ (fun t _ => by
      convert (((hasDerivAt_id' t).pow 2).div_const 2).sub
        (((hasDerivAt_id' t).pow 4).div_const 4) using 1
      unfold w
      ring) (continuousOn_id.mul w_cont.continuousOn)
  rw [eq, neg_neg]

theorem avg_quartic_test (hp : ContinuousOn p I) :
    avg (fun t => (t ^ 2 / 2 - t ^ 4 / 4) * p t) =
      (1 / 2) * avg (fun t => t ^ 2 * p t) - (1 / 4) * avg (fun t => t ^ 4 * p t) := by
  have eq : (fun t => (t ^ 2 / 2 - t ^ 4 / 4) * p t) =
      fun t => (1 / 2) * (t ^ 2 * p t) - (1 / 4) * (t ^ 4 * p t) := by
    funext t
    ring
  rw [eq, avg_sub (f := fun t => (1 / 2) * (t ^ 2 * p t))
    (g := fun t => (1 / 4) * (t ^ 4 * p t))
    (continuousOn_const.mul ((continuousOn_id.pow 2).mul hp))
    (continuousOn_const.mul ((continuousOn_id.pow 4).mul hp)), avg_const_mul, avg_const_mul]

/-- The scalar identity giving the quartic term of Theorem 1.7 at zero tilt. -/
theorem avg_wv_quartic (hp : ContinuousOn p I) (he : ∀ t ∈ I, p (-t) = p t)
    (h₀ : avg p = 0) (h₂ : avg (fun t => t ^ 2 * p t) = 0) :
    avg (fun t => wv p t * (3 * w t - 2)) = -(1 / 4) * avg (fun t => t ^ 4 * p t) := by
  rw [avg_wv_factor hp (avg_wu_zero hp he h₀), neg_avg_tw_wu hp h₀, avg_quartic_test hp, h₂]
  ring

/-! ### Removing the endpoint singularities

For a centered integrand the left and right segment averages are respectively
the primitive divided by x+1 and x-1. Their half-difference is the desired
quotient, defined without dividing by zero. Higher segment moments will also
give the derivatives of this formula. -/

def seg (f : ℝ → ℝ) (n : ℕ) (a x : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..1, t ^ n * f (a + (x - a) * t)

def quotient (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  (seg f 0 (-1) x - seg f 0 1 x) / 2

def u (p : ℝ → ℝ) := quotient p
def h (p : ℝ → ℝ) := quotient (fun t => w t * p t)
def v (p : ℝ → ℝ) := quotient (wu p)

theorem seg_zero_mul (f : ℝ → ℝ) (a x : ℝ) :
    (x - a) * seg f 0 a x = ∫ t in a..x, f t := by
  simp [seg]

theorem seg_zero_self (f : ℝ → ℝ) (a : ℝ) : seg f 0 a a = f a := by
  simp [seg]

theorem quotient_left (hf : avg f = 0) : quotient f (-1) = f (-1) / 2 := by
  have eq := seg_zero_mul f 1 (-1)
  rw [intervalIntegral.integral_symm] at eq
  change _ = -prim f 1 at eq
  rw [prim_right hf] at eq
  unfold quotient
  rw [seg_zero_self]
  linarith

theorem quotient_right (hf : avg f = 0) : quotient f 1 = -f 1 / 2 := by
  have eq := seg_zero_mul f (-1) 1
  change _ = prim f 1 at eq
  rw [prim_right hf] at eq
  unfold quotient
  rw [seg_zero_self]
  linarith

theorem w_mul_quotient (hf : ContinuousOn f I) (h₀ : avg f = 0) (hx : x ∈ I) :
    w x * quotient f x = prim f x := by
  have hl : (x - -1) * seg f 0 (-1) x = prim f x := seg_zero_mul f (-1) x
  have hr : (x - 1) * seg f 0 1 x = prim f x := by
    rw [seg_zero_mul, intervalIntegral.integral_symm]
    have hs := split_at hf hx
    rw [prim_right h₀] at hs
    linarith
  unfold w quotient
  linear_combination (1 - x) / 2 * hl + (1 + x) / 2 * hr

theorem w_mul_u (hp : ContinuousOn p I) (h₀ : avg p = 0) (hx : x ∈ I) :
    w x * u p x = wu p x := w_mul_quotient hp h₀ hx

theorem w_mul_h (hp : ContinuousOn p I) (h₀ : avg p = 0)
    (h₂ : avg (fun t => t ^ 2 * p t) = 0) (hx : x ∈ I) :
    w x * h p x = wh p x :=
  w_mul_quotient (w_cont.continuousOn.mul hp) (avg_wp_zero hp h₀ h₂) hx

theorem w_mul_v (hp : ContinuousOn p I) (he : ∀ t ∈ I, p (-t) = p t)
    (h₀ : avg p = 0) (hx : x ∈ I) :
    w x * v p x = wv p x :=
  w_mul_quotient (prim_cont hp) (avg_wu_zero hp he h₀) hx

theorem w_mul_quotient_hasDerivWithinAt (hf : ContinuousOn f I) (h₀ : avg f = 0)
    (hx : x ∈ I) : HasDerivWithinAt (fun t => w t * quotient f t) (f x) I x :=
  (prim_hasDerivWithinAt hf hx).congr (fun _ ht => w_mul_quotient hf h₀ ht)
    (w_mul_quotient hf h₀ hx)

theorem w_mul_u_hasDerivWithinAt (hp : ContinuousOn p I) (h₀ : avg p = 0) (hx : x ∈ I) :
    HasDerivWithinAt (fun t => w t * u p t) (p x) I x :=
  w_mul_quotient_hasDerivWithinAt hp h₀ hx

theorem w_mul_h_hasDerivWithinAt (hp : ContinuousOn p I) (h₀ : avg p = 0)
    (h₂ : avg (fun t => t ^ 2 * p t) = 0) (hx : x ∈ I) :
    HasDerivWithinAt (fun t => w t * h p t) (w x * p x) I x :=
  w_mul_quotient_hasDerivWithinAt (w_cont.continuousOn.mul hp) (avg_wp_zero hp h₀ h₂) hx

theorem w_mul_v_hasDerivWithinAt (hp : ContinuousOn p I) (he : ∀ t ∈ I, p (-t) = p t)
    (h₀ : avg p = 0) (hx : x ∈ I) :
    HasDerivWithinAt (fun t => w t * v p t) (w x * u p x) I x := by
  rw [w_mul_u hp h₀ hx]
  exact w_mul_quotient_hasDerivWithinAt (prim_cont hp) (avg_wu_zero hp he h₀) hx

private theorem unique_I : UniqueDiffOn ℝ I := uniqueDiffOn_Icc (by norm_num)

theorem abs_w_mul_u_le (hp : ContinuousOn p I) (h₀ : avg p = 0) {B : ℝ}
    (hb : ∀ b ∈ I, |∫ t in (-1 : ℝ)..b, p t| ≤ B) (hx : x ∈ I) :
    |w x * u p x| ≤ B := by
  rw [w_mul_u hp h₀ hx]
  exact hb x hx

theorem abs_derivWithin_wh_le (hp : ContinuousOn p I) (h₀ : avg p = 0)
    (h₂ : avg (fun t => t ^ 2 * p t) = 0) {B : ℝ}
    (hb : ∀ t ∈ I, |w t * p t| ≤ B) (hx : x ∈ I) :
    |derivWithin (fun t => w t * h p t) I x| ≤ B := by
  rw [(w_mul_h_hasDerivWithinAt hp h₀ h₂ hx).derivWithin (unique_I x hx)]
  exact hb x hx

theorem abs_derivWithin_wv_le (hp : ContinuousOn p I) (he : ∀ t ∈ I, p (-t) = p t)
    (h₀ : avg p = 0) {B : ℝ} (hb : ∀ b ∈ I, |∫ t in (-1 : ℝ)..b, p t| ≤ B)
    (hx : x ∈ I) : |derivWithin (fun t => w t * v p t) I x| ≤ B := by
  rw [(w_mul_v_hasDerivWithinAt hp he h₀ hx).derivWithin (unique_I x hx)]
  exact abs_w_mul_u_le hp h₀ hb hx

/-! ### Reflection of the quotients -/

variable {a t : ℝ}

private theorem seg_mem (ha : a ∈ I) (hx : x ∈ I) (ht : t ∈ Icc (0 : ℝ) 1) :
    a + (x - a) * t ∈ I := by
  constructor
  · nlinarith [mul_nonneg (sub_nonneg.mpr ha.1) (sub_nonneg.mpr ht.2),
      mul_nonneg (sub_nonneg.mpr hx.1) ht.1]
  · nlinarith [mul_nonneg (sub_nonneg.mpr ha.2) (sub_nonneg.mpr ht.2),
      mul_nonneg (sub_nonneg.mpr hx.2) ht.1]

private theorem left_mem : (-1 : ℝ) ∈ I := ⟨le_rfl, ends⟩
private theorem right_mem : (1 : ℝ) ∈ I := ⟨ends, le_rfl⟩

theorem seg_reflect (hr : ∀ t ∈ I, f (-t) = g t) (ha : a ∈ I) (hx : x ∈ I) (n : ℕ) :
    seg f n (-a) (-x) = seg g n a x := by
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le zero_le_one]
  intro t ht
  dsimp
  rw [show -a + (-x - -a) * t = -(a + (x - a) * t) by ring, hr _ (seg_mem ha hx ht)]

theorem quotient_reflect (hr : ∀ t ∈ I, f (-t) = g t) (hx : x ∈ I) :
    quotient f (-x) = -quotient g x := by
  have hl := seg_reflect hr left_mem hx 0
  rw [neg_neg] at hl
  unfold quotient
  rw [hl, seg_reflect hr right_mem hx]
  ring

theorem u_odd (he : ∀ t ∈ I, p (-t) = p t) (hx : x ∈ I) : u p (-x) = -u p x :=
  quotient_reflect he hx

theorem h_odd (he : ∀ t ∈ I, p (-t) = p t) (hx : x ∈ I) : h p (-x) = -h p x :=
  quotient_reflect (fun t ht => by rw [w_neg, he t ht]) hx

theorem v_even (hp : ContinuousOn p I) (he : ∀ t ∈ I, p (-t) = p t)
    (h₀ : avg p = 0) (hx : x ∈ I) : v p (-x) = v p x := by
  have hr : ∀ t ∈ I, wu p (-t) = -wu p t := fun _ ht => prim_odd hp he h₀ ht
  unfold v
  rw [quotient_reflect (g := fun t => -wu p t) hr hx]
  simp only [quotient, seg, mul_neg, intervalIntegral.integral_neg]
  ring

theorem avg_congr (he : EqOn f g I) : avg f = avg g := by
  unfold avg
  rw [intervalIntegral.integral_congr (a := (-1 : ℝ)) (b := 1) (f := f) (g := g)
    (by rwa [uIcc_of_le ends])]

theorem avg_w_mul_v_zero (hp : ContinuousOn p I) (he : ∀ t ∈ I, p (-t) = p t)
    (h₀ : avg p = 0) (h₂ : avg (fun t => t ^ 2 * p t) = 0) :
    avg (fun t => w t * v p t) = 0 :=
  (avg_congr (g := wv p) fun _ ht => w_mul_v hp he h₀ ht).trans (avg_wv_zero hp he h₀ h₂)

theorem avg_w_mul_v_quartic (hp : ContinuousOn p I) (he : ∀ t ∈ I, p (-t) = p t)
    (h₀ : avg p = 0) (h₂ : avg (fun t => t ^ 2 * p t) = 0) :
    avg (fun t => w t * v p t * (3 * w t - 2)) = -(1 / 4) * avg (fun t => t ^ 4 * p t) := by
  refine Eq.trans ?_ (avg_wv_quartic hp he h₀ h₂)
  apply avg_congr
  intro t ht
  exact congrArg (· * (3 * w t - 2)) (w_mul_v hp he h₀ ht)

/-! ### Regularity on the closed interval -/

private theorem seg_integrand_cont (hf : ContinuousOn f I) (ha : a ∈ I) (n : ℕ) :
    ContinuousOn (fun z : ℝ × ℝ => z.2 ^ n * f (a + (z.1 - a) * z.2))
      (I ×ˢ Icc (0 : ℝ) 1) := by
  refine (continuous_snd.pow n).continuousOn.mul ?_
  exact hf.comp (f := fun z : ℝ × ℝ => a + (z.1 - a) * z.2) (by fun_prop)
    (fun _ hz => seg_mem ha hz.1 hz.2)

theorem seg_cont (hf : ContinuousOn f I) (ha : a ∈ I) (n : ℕ) :
    ContinuousOn (seg f n a) I := by
  let clamp (y : ℝ) := max (-1 : ℝ) (min 1 y)
  have hcl : Continuous (f ∘ clamp) := hf.comp_continuous (by unfold clamp; fun_prop)
    (fun y => ⟨le_max_left _ _, max_le ends (min_le_left _ _)⟩)
  have hc : Continuous (seg (f ∘ clamp) n a) := by
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun y t => t ^ n * (f ∘ clamp) (a + (y - a) * t))
    exact (continuous_snd.pow n).mul (hcl.comp (by fun_prop))
  apply hc.continuousOn.congr
  intro y hy
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le zero_le_one]
  intro t ht
  have hz := seg_mem ha hy ht
  simp only [Function.comp_apply, clamp, min_eq_right hz.2, max_eq_right hz.1]

private theorem seg_integrand_slice (hf : ContinuousOn f I) (ha : a ∈ I) (hx : x ∈ I)
    (n : ℕ) : IntervalIntegrable (fun t => t ^ n * f (a + (x - a) * t)) volume 0 1 := by
  apply ContinuousOn.intervalIntegrable_of_Icc zero_le_one
  exact (seg_integrand_cont hf ha n).comp (f := fun t => (x, t)) (by fun_prop)
    (fun _ ht => ⟨hx, ht⟩)

private theorem seg_integrand_deriv (hd : ∀ y ∈ I, HasDerivWithinAt f (g y) I y)
    (ha : a ∈ I) (ht : t ∈ Icc (0 : ℝ) 1) (n : ℕ) (hx : x ∈ I) :
    HasDerivWithinAt (fun y => t ^ n * f (a + (y - a) * t))
      (t ^ (n + 1) * g (a + (x - a) * t)) I x := by
  have hlin : HasDerivWithinAt (fun y => a + (y - a) * t) t I x := by
    simpa only [one_mul] using
      ((((hasDerivAt_id' x).sub_const a).mul_const t).const_add a).hasDerivWithinAt (s := I)
  have hh := (hd _ (seg_mem ha hx ht)).comp x hlin (fun _ hy => seg_mem ha hy ht)
  exact (hh.const_mul (t ^ n)).congr_deriv (by rw [pow_succ]; ring)

/-- Differentiate a segment average without extending the test beyond its domain.
Fubini first exchanges the parameter integral and the integral of the derivative. -/
theorem prim_seg_succ (hd : ∀ y ∈ I, HasDerivWithinAt f (g y) I y)
    (hg : ContinuousOn g I) (ha : a ∈ I) (n : ℕ) (hx : x ∈ I) :
    prim (seg g (n + 1) a) x = seg f n a x - seg f n a (-1) := by
  have hf : ContinuousOn f I := fun y hy => (hd y hy).continuousWithinAt
  have hi : IntegrableOn (fun z : ℝ × ℝ => z.2 ^ (n + 1) * g (a + (z.1 - a) * z.2))
      (uIoc (-1) x ×ˢ uIoc (0 : ℝ) 1) := by
    apply ((seg_integrand_cont hg ha (n + 1)).integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)).mono_set
    rw [uIoc_of_le hx.1, uIoc_of_le zero_le_one]
    exact prod_mono (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right hx.2)) Ioc_subset_Icc_self
  unfold prim seg
  rw [intervalIntegral_intervalIntegral_swap
      (F := fun y t => t ^ (n + 1) * g (a + (y - a) * t)) hi,
    ← intervalIntegral.integral_sub (seg_integrand_slice hf ha hx n)
      (seg_integrand_slice hf ha left_mem n)]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le zero_le_one]
  intro t ht
  have hsub : Icc (-1 : ℝ) x ⊆ I := Icc_subset_Icc_right hx.2
  have hD := fun y (hy : y ∈ I) => seg_integrand_deriv hd ha ht n hy
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx.1
    (f := fun y => t ^ n * f (a + (y - a) * t))
  · exact fun y hy => (hD y (hsub hy)).continuousWithinAt.mono hsub
  · intro y hy
    exact ((hD y (hsub (mem_Icc_of_Ioo hy))).mono hsub).hasDerivAt (Icc_mem_nhds hy.1 hy.2)
  · apply ContinuousOn.intervalIntegrable_of_Icc hx.1
    exact (seg_integrand_cont hg ha (n + 1)).comp (f := fun y => (y, t)) (by fun_prop)
      (fun _ hy => ⟨hsub hy, ht⟩)

theorem seg_hasDerivWithinAt (hd : ∀ y ∈ I, HasDerivWithinAt f (g y) I y)
    (hg : ContinuousOn g I) (ha : a ∈ I) (n : ℕ) (hx : x ∈ I) :
    HasDerivWithinAt (seg f n a) (seg g (n + 1) a x) I x := by
  have hh := prim_hasDerivWithinAt (seg_cont hg ha (n + 1)) hx
  apply (hh.add_const (seg f n a (-1))).congr_of_mem _ hx
  intro y hy
  rw [prim_seg_succ hd hg ha n hy, sub_add_cancel]

theorem seg_contDiffOn_nat (m : ℕ) (hf : ContDiffOn ℝ m f I) (ha : a ∈ I) (n : ℕ) :
    ContDiffOn ℝ m (seg f n a) I := by
  induction m generalizing f n with
  | zero =>
    rw [Nat.cast_zero, contDiffOn_zero]
    exact seg_cont hf.continuousOn ha n
  | succ m ih =>
    rw [Nat.cast_succ, contDiffOn_succ_iff_derivWithin unique_I] at hf ⊢
    have hd := fun y (hy : y ∈ I) => (hf.1 y hy).hasDerivWithinAt
    have hD := fun y (hy : y ∈ I) => seg_hasDerivWithinAt hd hf.2.2.continuousOn ha n hy
    refine ⟨fun y hy => (hD y hy).differentiableWithinAt, ?_, ?_⟩
    · simp
    · exact (ih hf.2.2 (n + 1)).congr fun y hy => (hD y hy).derivWithin (unique_I y hy)

theorem seg_smooth (hf : ContDiffOn ℝ ∞ f I) (ha : a ∈ I) (n : ℕ) :
    ContDiffOn ℝ ∞ (seg f n a) I :=
  contDiffOn_infty.mpr fun m => seg_contDiffOn_nat m (contDiffOn_infty.mp hf m) ha n

theorem quotient_smooth (hf : ContDiffOn ℝ ∞ f I) : ContDiffOn ℝ ∞ (quotient f) I :=
  ((seg_smooth hf left_mem 0).sub (seg_smooth hf right_mem 0)).div_const 2

theorem prim_smooth (hf : ContDiffOn ℝ ∞ f I) : ContDiffOn ℝ ∞ (prim f) I := by
  rw [contDiffOn_infty_iff_derivWithin unique_I]
  have hd := fun y (hy : y ∈ I) => prim_hasDerivWithinAt hf.continuousOn hy
  exact ⟨fun y hy => (hd y hy).differentiableWithinAt,
    hf.congr fun y hy => (hd y hy).derivWithin (unique_I y hy)⟩

/-- For tests given on an open interval, the same formula is smooth through
both endpoints on that interval. -/
theorem seg_smooth_on_open {J : Set ℝ} (hj : IsOpen J) (hc : Convex ℝ J)
    (hf : ContDiffOn ℝ ∞ f J) (ha : a ∈ J) :
    ContDiffOn ℝ ∞ (seg f 0 a) J := by
  unfold seg
  simp only [pow_zero, one_mul]
  apply ContDiffOn.parametric_intervalIntegral (n := ⊤) (f := fun x t => f (a + (x - a) * t)) hj
  rw [uIcc_of_le zero_le_one]
  apply hf.comp (f := fun z : ℝ × ℝ => a + (z.1 - a) * z.2) (by fun_prop)
  intro z hz
  simpa only [smul_eq_mul, mul_comm z.2] using hc.add_smul_sub_mem ha hz.1 hz.2

theorem quotient_smooth_on_open {J : Set ℝ} (hj : IsOpen J) (hc : Convex ℝ J)
    (hi : I ⊆ J) (hf : ContDiffOn ℝ ∞ f J) : ContDiffOn ℝ ∞ (quotient f) J :=
  ((seg_smooth_on_open hj hc hf (hi left_mem)).sub
    (seg_smooth_on_open hj hc hf (hi right_mem))).div_const 2

theorem prim_smooth_on_open {J : Set ℝ} (hj : IsOpen J) (hc : Convex ℝ J)
    (hi : I ⊆ J) (hf : ContDiffOn ℝ ∞ f J) : ContDiffOn ℝ ∞ (prim f) J := by
  have hg := seg_smooth_on_open hj hc hf (hi left_mem)
  exact ((contDiffOn_id.sub contDiffOn_const).mul hg).congr fun y _ =>
    (seg_zero_mul f (-1) y).symm

/-- If f has mean zero on the interval and is smooth on an open convex
neighborhood, the derivative equals f throughout the interval, including its endpoints. -/
theorem w_mul_quotient_hasDerivAt {J : Set ℝ} (hj : IsOpen J) (hc : Convex ℝ J)
    (hi : I ⊆ J) (hf : ContDiffOn ℝ ∞ f J) (h₀ : avg f = 0) (hx : x ∈ I) :
    HasDerivAt (fun t => w t * quotient f t) (f x) x := by
  have hq := ((quotient_smooth_on_open hj hc hi hf).differentiableOn (by simp) x (hi hx))
    |>.differentiableAt (hj.mem_nhds (hi hx))
  have hd : DifferentiableAt ℝ (fun t => w t * quotient f t) x :=
    (hasDerivAt_w x).differentiableAt.mul hq
  have he := (w_mul_quotient_hasDerivWithinAt (hf.continuousOn.mono hi) h₀ hx).derivWithin
    (unique_I x hx)
  exact hd.hasDerivAt.congr_deriv
    ((hd.hasDerivAt.hasDerivWithinAt.derivWithin (unique_I x hx)).symm.trans he)

theorem w_smooth : ContDiff ℝ ∞ w := by unfold w; fun_prop

theorem u_smooth (hp : ContDiffOn ℝ ∞ p I) : ContDiffOn ℝ ∞ (u p) I :=
  quotient_smooth hp

theorem h_smooth (hp : ContDiffOn ℝ ∞ p I) : ContDiffOn ℝ ∞ (h p) I :=
  quotient_smooth (w_smooth.contDiffOn.mul hp)

theorem v_smooth (hp : ContDiffOn ℝ ∞ p I) : ContDiffOn ℝ ∞ (v p) I :=
  quotient_smooth (prim_smooth hp)

/-! ### Diagonal term and bounds for a single coordinate -/

theorem quotient_c1 (hf : ContDiffOn ℝ 1 f I) : ContDiffOn ℝ 1 (quotient f) I := by
  have hs : ∀ b ∈ I, ContDiffOn ℝ 1 (seg f 0 b) I := by
    intro b hb
    simpa using seg_contDiffOn_nat 1 (by simpa using hf : ContDiffOn ℝ (↑(1 : ℕ)) f I) hb 0
  exact ((hs _ left_mem).sub (hs _ right_mem)).div_const 2

theorem quotient_diagonal (hf : ContDiffOn ℝ 1 f I) (h₀ : avg f = 0) (hx : x ∈ I) :
    w x * derivWithin (quotient f) I x - 2 * x * quotient f x = f x := by
  have hq := ((quotient_c1 hf).differentiableOn one_ne_zero x hx).hasDerivWithinAt
  have hmul := (hasDerivAt_w x).hasDerivWithinAt.mul hq
  have heq := hmul.derivWithin (unique_I x hx)
  have hd := (w_mul_quotient_hasDerivWithinAt hf.continuousOn h₀ hx).derivWithin (unique_I x hx)
  change derivWithin (w * quotient f) I x = f x at hd
  rw [← hd, heq]
  ring

theorem u_diagonal (hp : ContDiffOn ℝ 1 p I) (h₀ : avg p = 0) (hx : x ∈ I) :
    w x * derivWithin (u p) I x - 2 * x * u p x = p x :=
  quotient_diagonal hp h₀ hx

theorem u_diagonal_interior (hp : ContDiffOn ℝ 1 p I) (h₀ : avg p = 0)
    (hx : x ∈ Ioo (-1 : ℝ) 1) : w x * deriv (u p) x - 2 * x * u p x = p x := by
  rw [← derivWithin_of_mem_nhds (f := u p) (Icc_mem_nhds hx.1 hx.2)]
  exact u_diagonal hp h₀ (mem_Icc_of_Ioo hx)

/-- The half-difference formula bounds the quotient even at the endpoints. -/
theorem abs_quotient_le {B : ℝ} (hb : ∀ y ∈ I, |f y| ≤ B) (hx : x ∈ I) :
    |quotient f x| ≤ B := by
  have hs : ∀ a ∈ I, |seg f 0 a x| ≤ B := by
    intro b hmem
    have he := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := 0) (b := 1) (C := B) (f := fun t => f (b + (x - b) * t))
      (by
        rw [uIoc_of_le zero_le_one]
        intro t ht
        rw [Real.norm_eq_abs]
        exact hb _ (seg_mem hmem hx (Ioc_subset_Icc_self ht)))
    simpa [seg, Real.norm_eq_abs] using he
  have hl := abs_le.mp (hs _ left_mem)
  have hr := abs_le.mp (hs _ right_mem)
  unfold quotient
  rw [abs_le]
  constructor <;> linarith

theorem abs_h_le {B : ℝ} (hb : ∀ y ∈ I, |w y * p y| ≤ B) (hx : x ∈ I) :
    |h p x| ≤ B := abs_quotient_le (f := fun t => w t * p t) hb hx

theorem abs_v_le {B : ℝ} (hb : ∀ b ∈ I, |∫ t in (-1 : ℝ)..b, p t| ≤ B)
    (hx : x ∈ I) : |v p x| ≤ B :=
  abs_quotient_le (f := wu p) hb hx

/-- Supremum over the closed interval, in the subtype form used in the statement. -/
def supAbs (f : ℝ → ℝ) : ℝ := ⨆ y : I, |f y|

/-- The quantity inside the maximum defining the normalization in Theorem 1.7. -/
def testSize (p : ℝ → ℝ) : ℝ := supAbs (fun y => w y * p y) + supAbs (wu p)

theorem abs_le_supAbs (hf : ContinuousOn f I) (hx : x ∈ I) : |f x| ≤ supAbs f := by
  have hb : BddAbove (range fun y : I => |f y|) := by
    refine (isCompact_Icc.bddAbove_image hf.abs).mono ?_
    rintro _ ⟨y, rfl⟩
    exact ⟨y, y.property, rfl⟩
  exact le_ciSup hb (⟨x, hx⟩ : I)

theorem supAbs_nonneg (hf : ContinuousOn f I) : 0 ≤ supAbs f :=
  (abs_nonneg _).trans (abs_le_supAbs hf left_mem)

theorem supAbs_le {B : ℝ} (hb : ∀ x ∈ I, |f x| ≤ B) : supAbs f ≤ B := by
  have : Nonempty I := ⟨⟨-1, left_mem⟩⟩
  exact ciSup_le fun y => hb y y.property

theorem abs_wp_le_testSize (hp : ContinuousOn p I) (hx : x ∈ I) :
    |w x * p x| ≤ testSize p :=
  (abs_le_supAbs (f := fun y => w y * p y) (w_cont.continuousOn.mul hp) hx).trans
    (le_add_of_nonneg_right (supAbs_nonneg (prim_cont hp)))

theorem abs_wu_le_testSize (hp : ContinuousOn p I) (hx : x ∈ I) :
    |wu p x| ≤ testSize p :=
  (abs_le_supAbs (prim_cont hp) hx).trans
    (le_add_of_nonneg_left (supAbs_nonneg (w_cont.continuousOn.mul hp)))

theorem testSize_nonneg (hp : ContinuousOn p I) : 0 ≤ testSize p :=
  (abs_nonneg _).trans (abs_wu_le_testSize hp left_mem)

theorem supAbs_w_mul_u_le (hp : ContinuousOn p I) (h₀ : avg p = 0) :
    supAbs (fun t => w t * u p t) ≤ testSize p :=
  supAbs_le fun _ hx => abs_w_mul_u_le hp h₀ (fun _ hy => abs_wu_le_testSize hp hy) hx

theorem supAbs_derivWithin_wh_le (hp : ContinuousOn p I) (h₀ : avg p = 0)
    (h₂ : avg (fun t => t ^ 2 * p t) = 0) :
    supAbs (derivWithin (fun t => w t * h p t) I) ≤ testSize p :=
  supAbs_le fun _ hx => abs_derivWithin_wh_le hp h₀ h₂ (fun _ hy => abs_wp_le_testSize hp hy) hx

theorem supAbs_derivWithin_wv_le (hp : ContinuousOn p I) (he : ∀ t ∈ I, p (-t) = p t)
    (h₀ : avg p = 0) : supAbs (derivWithin (fun t => w t * v p t) I) ≤ testSize p :=
  supAbs_le fun _ hx => abs_derivWithin_wv_le hp he h₀ (fun _ hy => abs_wu_le_testSize hp hy) hx

theorem supAbs_h_le (hp : ContinuousOn p I) : supAbs (h p) ≤ testSize p :=
  supAbs_le fun _ hx => abs_h_le (fun _ hy => abs_wp_le_testSize hp hy) hx

theorem supAbs_v_le (hp : ContinuousOn p I) : supAbs (v p) ≤ testSize p :=
  supAbs_le fun _ hx => abs_v_le (fun _ hy => abs_wu_le_testSize hp hy) hx

/-- No division by the normalization is needed in the degenerate case. -/
theorem eq_zero_of_testSize_zero (hp : ContinuousOn p I) (hz : testSize p = 0) (hx : x ∈ I) :
    p x = 0 := by
  have hprim : ∀ y ∈ I, prim p y = 0 := fun _ hy =>
    abs_nonpos_iff.mp ((abs_wu_le_testSize hp hy).trans_eq hz)
  have hd : HasDerivWithinAt (fun _ => (0 : ℝ)) (p x) I x :=
    (prim_hasDerivWithinAt hp hx).congr_of_mem (fun y hy => (hprim y hy).symm) hx
  rw [← hd.derivWithin (unique_I x hx)]
  simp

/-! ## The zero-tilt estimate for a finite family

The section is parametrized by a linear isometry X. Its expectation is the ordinary
set integral divided by section volume. We never replace the sum by a coordinatewise
error bound. The two field errors apply to whole sums. -/

open Matrix
open scoped Matrix

variable {N k d : ℕ}

abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev Tests (N : ℕ) := Fin N → ℝ → ℝ
abbrev Frame (d N : ℕ) := Space d →ₗᵢ[ℝ] Space N

def domain (X : Frame d N) := {z | ∀ i, |X z i| ≤ 1}

def expect (X : Frame d N) (F : Space N → ℝ) : ℝ :=
  (∫ z in domain X, F (X z)) / volume.real (domain X)

def familySize (p : Tests N) : ℝ := ⨆ i, testSize (p i)

def fourth (p : ℝ → ℝ) := avg (fun t => t ^ 4 * p t)

def rho (A : Matrix (Fin k) (Fin N) ℝ) (i : Fin N) := (Aᵀ * A) i i

def scale (A : Matrix (Fin k) (Fin N) ℝ) (hN : 0 < N) :=
  Real.sqrt (Finset.univ.sup' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hN))
    (rho A)) * ∑ i, rho A i ^ 2

def fieldDeriv (q : ℝ → ℝ) := derivWithin (fun t => w t * q t) I

def weights (x : Space N) := diagonal (fun i => w (x i))
def gram (A : Matrix (Fin k) (Fin N) ℝ) (x : Space N) := A * weights x * Aᵀ
def proj (A : Matrix (Fin k) (Fin N) ℝ) (x : Space N) := Aᵀ * (gram A x)⁻¹ * A
def ell (A : Matrix (Fin k) (Fin N) ℝ) (x : Space N) := (proj A x).diag
def yField (A : Matrix (Fin k) (Fin N) ℝ) (x : Space N) :=
  proj A x *ᵥ (fun i => w (x i) * (ell A x i * x i))
def tangent (A : Matrix (Fin k) (Fin N) ℝ) (x : Space N) :=
  weights x - weights x * proj A x * weights x

/-- Equation (div) in the form with the second term 2 ⟨Lx, Bq⟩.
For coordinatewise tests the Jacobian of q is diagonal. -/
def divField (A : Matrix (Fin k) (Fin N) ℝ) (q : Tests N) (x : Space N) : ℝ :=
  -2 * (∑ i, x i * q i (x i)) +
    2 * ((fun i => ell A x i * x i) ⬝ᵥ (tangent A x *ᵥ fun i => q i (x i))) +
    ∑ i, tangent A x i i * derivWithin (q i) I (x i)

def oddField (A : Matrix (Fin k) (Fin N) ℝ) (q : Tests N) (x : Space N) :=
  ∑ i, ell A x i * fieldDeriv (q i) (x i)

def evenField (A : Matrix (Fin k) (Fin N) ℝ) (q : Tests N) (x : Space N) :=
  ∑ i, yField A x i * fieldDeriv (q i) (x i)

def evenMain (A : Matrix (Fin k) (Fin N) ℝ) (q : Tests N) :=
  ∑ i, rho A i ^ 2 * avg (fun t => w t * q i t * (3 * w t - 2))

def quarticSum (A : Matrix (Fin k) (Fin N) ℝ) (p : Tests N) :=
  ∑ i, rho A i ^ 2 * fourth (p i)

def testSum (p : Tests N) (x : Space N) := ∑ i, p i (x i)

variable {A : Matrix (Fin k) (Fin N) ℝ} {X : Frame d N} {q : Tests N}

theorem domain_compact (X : Frame d N) : IsCompact (domain X) := by
  apply Metric.isCompact_iff_isClosed_bounded.mpr
  constructor
  · simp only [domain, Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_le (by fun_prop) continuous_const
  · apply (Metric.isBounded_iff_subset_closedBall 0).mpr
    refine ⟨Real.sqrt (N : ℝ), ?_⟩
    intro z hz
    rw [Metric.mem_closedBall, dist_zero_right, ← X.norm_map z]
    apply Real.le_sqrt_of_sq_le
    rw [EuclideanSpace.real_norm_sq_eq]
    calc
      _ ≤ ∑ _ : Fin N, (1 : ℝ) := Finset.sum_le_sum fun i _ =>
        by nlinarith [abs_le.mp (hz i)]
      _ = _ := by simp

theorem mem_coord {z : Space d} (hz : z ∈ domain X) (i : Fin N) : X z i ∈ I :=
  abs_le.mp (hz i)

theorem proj_symm (A : Matrix (Fin k) (Fin N) ℝ) (x : Space N) :
    (proj A x)ᵀ = proj A x := by
  have hgram : (gram A x)ᵀ = gram A x := by simp [gram, weights, Matrix.mul_assoc]
  simp [proj, transpose_nonsing_inv, hgram, Matrix.mul_assoc]

theorem tangent_diag (A : Matrix (Fin k) (Fin N) ℝ) (x : Space N) (i : Fin N) :
    tangent A x i i = w (x i) * (1 - w (x i) * ell A x i) := by
  simp [tangent, weights, ell, mul_diagonal, diagonal_mul]
  ring

theorem tangent_contract (A : Matrix (Fin k) (Fin N) ℝ) (x : Space N) (b : Fin N → ℝ) :
    ((fun i => ell A x i * x i) ⬝ᵥ (tangent A x *ᵥ b)) =
      ∑ i, w (x i) * (ell A x i * x i - yField A x i) * b i := by
  have hs : (tangent A x)ᵀ = tangent A x := by
    simp [tangent, weights, proj_symm, Matrix.mul_assoc]
  rw [dotProduct_mulVec, ← mulVec_transpose, hs, tangent, sub_mulVec,
    ← mulVec_mulVec, ← mulVec_mulVec]
  have hw : weights x *ᵥ (fun i => ell A x i * x i) =
      fun i => w (x i) * (ell A x i * x i) := by
    ext i
    simp [weights, mulVec_diagonal]
  rw [hw]
  simp only [weights, dotProduct, Pi.sub_apply, mulVec_diagonal, yField, mul_sub]

theorem fieldDeriv_h (hp : ContinuousOn p I) (h₀ : avg p = 0)
    (h₂ : avg (fun t => t ^ 2 * p t) = 0) (hx : x ∈ I) :
    fieldDeriv (h p) x = w x * p x :=
  (w_mul_h_hasDerivWithinAt hp h₀ h₂ hx).derivWithin (unique_I x hx)

theorem fieldDeriv_v (hp : ContinuousOn p I) (he : ∀ t ∈ I, p (-t) = p t)
    (h₀ : avg p = 0) (hx : x ∈ I) :
    fieldDeriv (v p) x = w x * u p x :=
  (w_mul_v_hasDerivWithinAt hp he h₀ hx).derivWithin (unique_I x hx)

theorem divField_primitives (A : Matrix (Fin k) (Fin N) ℝ)
    (hp : ∀ i, ContDiffOn ℝ 1 (q i) I) (he : ∀ i t, t ∈ I → q i (-t) = q i t)
    (h₀ : ∀ i, avg (q i) = 0) (h₂ : ∀ i, avg (fun t => t ^ 2 * q i t) = 0)
    {z : Space N} (hz : ∀ i, z i ∈ I) :
    divField A (u ∘ q) z =
      testSum q z - oddField A (h ∘ q) z - 2 * evenField A (v ∘ q) z := by
  unfold divField testSum oddField evenField
  rw [tangent_contract]
  simp only [Function.comp_apply, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [tangent_diag, fieldDeriv_h (hp i).continuousOn (h₀ i) (h₂ i) (hz i),
    fieldDeriv_v (hp i).continuousOn (he i) (h₀ i) (hz i)]
  linear_combination (1 - w (z i) * ell A z i) * u_diagonal (hp i) (h₀ i) (hz i)

theorem evenMain_v (A : Matrix (Fin k) (Fin N) ℝ)
    (hp : ∀ i, ContinuousOn (q i) I) (he : ∀ i t, t ∈ I → q i (-t) = q i t)
    (h₀ : ∀ i, avg (q i) = 0) (h₂ : ∀ i, avg (fun t => t ^ 2 * q i t) = 0) :
    evenMain A (v ∘ q) = -(1 / 4) * quarticSum A q := by
  rw [evenMain, quarticSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Function.comp_apply, fourth, avg_w_mul_v_quartic (hp i) (he i) (h₀ i) (h₂ i)]
  ring

/-! ### Integrability of the fields used here

Although the inverse Gram matrix need not be bounded, the products wᵢ lᵢ and
wᵢ yᵢ suffice for these particular tests. The bound on the latter may depend
on the fixed matrix A, and is used solely to justify splitting the integral. -/

private theorem weight_nonneg (hx : x ∈ I) : 0 ≤ w x := by
  unfold w
  nlinarith [hx.1, hx.2]

private theorem gram_cancel {z : Space N} (ha : IsUnit (gram A z).det) :
    A * weights z * proj A z = A := by
  unfold proj
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← gram, mul_nonsing_inv _ ha,
    Matrix.one_mul]

private theorem proj_singular {z : Space N} (ha : ¬IsUnit (gram A z).det) :
    proj A z = 0 := by simp [proj, nonsing_inv_apply_not_isUnit _ ha]

private theorem proj_absorb (A : Matrix (Fin k) (Fin N) ℝ) (z : Space N) :
    proj A z * weights z * proj A z = proj A z := by
  by_cases ha : IsUnit (gram A z).det
  · nth_rw 1 [proj]
    rw [Matrix.mul_assoc (Aᵀ * _) A, Matrix.mul_assoc (Aᵀ * _), gram_cancel ha]
    rfl
  · simp [proj_singular ha]

theorem weighted_ell_bound (A : Matrix (Fin k) (Fin N) ℝ) {z : Space N}
    (hz : ∀ j, z j ∈ I) (i : Fin N) : |w (z i) * ell A z i| ≤ 1 := by
  have heq : ∑ j, w (z j) * proj A z i j ^ 2 = ell A z i := by
    change _ = proj A z i i
    conv_rhs => rw [← proj_absorb A z, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hs : proj A z j i = proj A z i j := congrArg (fun M => M i j) (proj_symm A z)
    rw [weights, mul_diagonal, hs]
    ring
  have hle : w (z i) * ell A z i ^ 2 ≤ ell A z i := by
    conv_rhs => rw [← heq]
    exact Finset.single_le_sum (f := fun j => w (z j) * proj A z i j ^ 2)
      (fun j _ => mul_nonneg (weight_nonneg (hz j)) (sq_nonneg _)) (Finset.mem_univ i)
  have hsq := mul_le_mul_of_nonneg_left hle (weight_nonneg (hz i))
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg (w (z i) * ell A z i),
    sq_nonneg (w (z i) * ell A z i - 1)]

private theorem y_test (A : Matrix (Fin k) (Fin N) ℝ) (b z : Space N) :
    (yField A b ⬝ᵥ (weights z *ᵥ yField A z)) =
      yField A b ⬝ᵥ (fun j => w (z j) * (ell A z j * z j)) := by
  by_cases ha : IsUnit (gram A z).det
  · have hc : proj A b * weights z * proj A z = proj A b := by
      unfold proj at *
      rw [Matrix.mul_assoc (Aᵀ * _) A, Matrix.mul_assoc (Aᵀ * _)]
      rw [show A * weights z * (Aᵀ * (gram A z)⁻¹ * A) = A from gram_cancel ha]
    unfold yField
    rw [← vecMul_transpose, proj_symm, ← dotProduct_mulVec, ← dotProduct_mulVec,
      mulVec_mulVec, mulVec_mulVec, hc]
  · simp [yField, ell, proj_singular ha]

private def signs (b : Fin N → ℝ) := fun j => decide (0 < b j)

private theorem same_sign_mul {b c : Fin N → ℝ} (hs : signs b = signs c) (i : Fin N) :
    |b i| * |c i| = b i * c i := by
  have hp : 0 < b i ↔ 0 < c i := by
    simpa [signs] using congrFun hs i
  by_cases hb : 0 < b i
  · rw [abs_of_pos hb, abs_of_pos (hp.mp hb)]
  · rw [abs_of_nonpos (le_of_not_gt hb), abs_of_nonpos (le_of_not_gt (mt hp.mpr hb)),
      neg_mul_neg]

private theorem y_sign_bound (A : Matrix (Fin k) (Fin N) ℝ) (b z : Space N)
    (hz : ∀ j, z j ∈ I) (hs : signs (yField A b) = signs (yField A z)) (i : Fin N) :
    |yField A b i| * |w (z i) * yField A z i| ≤ ∑ j, |yField A b j| := by
  have hid (j : Fin N) : |yField A b j| * |w (z j) * yField A z j| =
      yField A b j * (weights z *ᵥ yField A z) j := by
    rw [weights, mulVec_diagonal, abs_mul, abs_of_nonneg (weight_nonneg (hz j)),
      mul_left_comm, same_sign_mul hs j, mul_left_comm]
  calc
    _ ≤ ∑ j, |yField A b j| * |w (z j) * yField A z j| :=
      Finset.single_le_sum (f := fun j => |yField A b j| * |w (z j) * yField A z j|)
        (fun _ _ => mul_nonneg (abs_nonneg _) (abs_nonneg _)) (Finset.mem_univ i)
    _ = yField A b ⬝ᵥ (weights z *ᵥ yField A z) := Finset.sum_congr rfl fun j _ => hid j
    _ ≤ _ := by
      rw [y_test]
      refine Finset.sum_le_sum fun j _ => ?_
      have hw := weighted_ell_bound A hz j
      have hx : |z j| ≤ 1 := abs_le.mpr (hz j)
      refine (le_abs_self _).trans ?_
      dsimp only
      rw [abs_mul, ← mul_assoc (w (z j)), abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) ((mul_le_of_le_one_right (abs_nonneg _) hx).trans hw)

/-- On each of finitely many sign patterns use one fixed row-space vector as a test.
This avoids assuming integrability of the unweighted inverse in the reduction. -/
theorem weighted_y_bound (A : Matrix (Fin k) (Fin N) ℝ) (i : Fin N) :
    ∃ C : ℝ, ∀ z : Space N, (∀ j, z j ∈ I) → |w (z i) * yField A z i| ≤ C := by
  classical
  have per (s : Fin N → Bool) :
      ∃ C : ℝ, ∀ z : Space N, (∀ j, z j ∈ I) → signs (yField A z) = s →
        |w (z i) * yField A z i| ≤ C := by
    by_cases hs : ∃ b : Space N, signs (yField A b) = s ∧ yField A b i ≠ 0
    · obtain ⟨b, hb, hbi⟩ := hs
      refine ⟨(∑ j, |yField A b j|) / |yField A b i|, fun z hz hsz => ?_⟩
      apply (le_div_iff₀ (abs_pos.mpr hbi)).mpr
      rw [mul_comm]
      exact y_sign_bound A b z hz (hb.trans hsz.symm) i
    · refine ⟨0, fun z _ hsz => ?_⟩
      have hz : yField A z i = 0 := by_contra fun hne => hs ⟨z, hsz, hne⟩
      simp [hz]
  choose B hB using per
  obtain ⟨C, hC⟩ := (Set.finite_range B).bddAbove
  exact ⟨C, fun z hz => (hB _ z hz rfl).trans (hC (mem_range_self _))⟩

theorem measurable_proj_entry (A : Matrix (Fin k) (Fin N) ℝ) (i j : Fin N) :
    Measurable (fun z => proj A z i j) := by
  have hc : Continuous (gram A) := by
    unfold gram weights w
    fun_prop
  have ha : Continuous fun z => Aᵀ * (gram A z).adjugate * A :=
    (continuous_const.matrix_mul hc.matrix_adjugate).matrix_mul continuous_const
  have heq : (fun z => proj A z i j) =
      fun z => (gram A z).det⁻¹ * (Aᵀ * (gram A z).adjugate * A) i j := by
    funext z
    rw [proj, Matrix.inv_def, Ring.inverse_eq_inv, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.smul_apply, smul_eq_mul]
  rw [heq]
  exact hc.matrix_det.measurable.inv.mul (ha.matrix_elem i j).measurable

theorem measurable_ell_entry (A : Matrix (Fin k) (Fin N) ℝ) (i : Fin N) :
    Measurable (fun z => ell A z i) := measurable_proj_entry A i i

theorem measurable_y_entry (A : Matrix (Fin k) (Fin N) ℝ) (i : Fin N) :
    Measurable (fun z => yField A z i) := by
  have hp := measurable_proj_entry A i
  have hl := measurable_ell_entry A
  simp only [yField, mulVec, dotProduct]
  have hw (j : Fin N) : Measurable fun z : Space N => w (z j) :=
    w_cont.measurable.comp (by fun_prop)
  fun_prop

theorem coord_integrable (X : Frame d N) (i : Fin N) (hf : ContinuousOn f I) :
    IntegrableOn (fun z => f (X z i)) (domain X) :=
  (hf.comp (f := fun z => X z i) (by fun_prop) (fun _ hz => mem_coord hz i)).integrableOn_compact
    (domain_compact X)

private theorem weighted_coord_integrable (X : Frame d N) (i : Fin N)
    {F : Space N → ℝ} (hm : Measurable F) {C : ℝ}
    (hb : ∀ z : Space N, (∀ j, z j ∈ I) → |w (z i) * F z| ≤ C) (hf : ContinuousOn f I) :
    IntegrableOn (fun z => (w (X z i) * F (X z)) * f (X z i)) (domain X) := by
  have hg : Measurable (fun z => w (X z i) * F (X z)) :=
    (w_cont.measurable.comp (by fun_prop)).mul (hm.comp X.continuous.measurable)
  apply Integrable.bdd_mul (c := C) (coord_integrable X i hf) hg.aestronglyMeasurable
  filter_upwards [ae_restrict_mem (domain_compact X).measurableSet] with z hz
  rw [Real.norm_eq_abs]
  exact hb _ (mem_coord hz)

theorem oddField_integrable (A : Matrix (Fin k) (Fin N) ℝ) (X : Frame d N)
    (hp : ∀ i, ContinuousOn (q i) I) (h₀ : ∀ i, avg (q i) = 0)
    (h₂ : ∀ i, avg (fun t => t ^ 2 * q i t) = 0) :
    IntegrableOn (fun z => oddField A (h ∘ q) (X z)) (domain X) := by
  apply integrable_finsetSum
  intro i _
  have hi := weighted_coord_integrable X i (measurable_ell_entry A i)
    (fun _ hz => weighted_ell_bound A hz i) (hp i)
  refine hi.congr_fun ?_ (domain_compact X).measurableSet
  intro z hz
  dsimp only [Function.comp_apply]
  rw [fieldDeriv_h (hp i) (h₀ i) (h₂ i) (mem_coord hz i)]
  ring

theorem evenField_integrable (A : Matrix (Fin k) (Fin N) ℝ) (X : Frame d N)
    (hp : ∀ i, ContinuousOn (q i) I) (he : ∀ i t, t ∈ I → q i (-t) = q i t)
    (h₀ : ∀ i, avg (q i) = 0) :
    IntegrableOn (fun z => evenField A (v ∘ q) (X z)) (domain X) := by
  apply integrable_finsetSum
  intro i _
  obtain ⟨C, hb⟩ := weighted_y_bound A i
  have hu : ContinuousOn (u (q i)) I :=
    ((seg_cont (hp i) left_mem 0).sub (seg_cont (hp i) right_mem 0)).div_const 2
  have hi := weighted_coord_integrable X i (measurable_y_entry A i) hb hu
  refine hi.congr_fun ?_ (domain_compact X).measurableSet
  intro z hz
  dsimp only [Function.comp_apply]
  rw [fieldDeriv_v (hp i) (he i) (h₀ i) (mem_coord hz i)]
  ring

theorem expect_testSum (X : Frame d N) (hp : ∀ i, ContinuousOn (q i) I) :
    expect X (testSum q) = ∑ i, expect X (fun z => q i (z i)) := by
  unfold expect testSum
  rw [integral_finsetSum _ (fun i _ => coord_integrable X i (hp i)), Finset.sum_div]

theorem expect_const_mul (X : Frame d N) (c : ℝ) (F : Space N → ℝ) :
    expect X (fun z => c * F z) = c * expect X F := by
  unfold expect
  rw [integral_const_mul]
  ring

/-- Integrated divergence leaves exactly the odd field plus twice the even field. -/
theorem split_fields (hp : ∀ i, ContDiffOn ℝ 1 (q i) I)
    (he : ∀ i t, t ∈ I → q i (-t) = q i t)
    (h₀ : ∀ i, avg (q i) = 0) (h₂ : ∀ i, avg (fun t => t ^ 2 * q i t) = 0)
    (hdiv : expect X (divField A (u ∘ q)) = 0) :
    (∑ i, expect X (fun z => q i (z i))) =
      expect X (oddField A (h ∘ q)) + 2 * expect X (evenField A (v ∘ q)) := by
  have hc := fun i => (hp i).continuousOn
  have hi : IntegrableOn (fun z => testSum q (X z)) (domain X) :=
    integrable_finsetSum _ fun i _ => coord_integrable X i (hc i)
  have ho := oddField_integrable A X hc h₀ h₂
  have hv := evenField_integrable A X hc he h₀
  have eq : expect X (divField A (u ∘ q)) =
      expect X (testSum q) - expect X (oddField A (h ∘ q)) -
        2 * expect X (evenField A (v ∘ q)) := by
    unfold expect
    rw [setIntegral_congr_fun (domain_compact X).measurableSet
      (show EqOn (fun z => divField A (u ∘ q) (X z))
        (fun z => testSum q (X z) - oddField A (h ∘ q) (X z) -
          2 * evenField A (v ∘ q) (X z)) (domain X) from
          fun _ hz => divField_primitives A hp he h₀ h₂ (mem_coord hz))]
    rw [integral_sub (f := fun z => testSum q (X z) - oddField A (h ∘ q) (X z))
      (Integrable.sub hi ho) (Integrable.const_mul hv 2),
      integral_sub hi ho, integral_const_mul]
    ring
  rw [hdiv, expect_testSum X hc] at eq
  linarith

/-! ### Normalization and the coefficient of the fourth moment -/

def rescale (c : ℝ) (q : Tests N) : Tests N := fun i t => c * q i t

theorem testSize_le_familySize (q : Tests N) (i : Fin N) : testSize (q i) ≤ familySize q :=
  le_ciSup (Set.finite_range (fun j => testSize (q j))).bddAbove i

theorem familySize_nonneg (hN : 0 < N) (hp : ∀ i, ContinuousOn (q i) I) :
    0 ≤ familySize q :=
  (testSize_nonneg (hp ⟨0, hN⟩)).trans (testSize_le_familySize q ⟨0, hN⟩)

theorem fieldDeriv_const_mul (c : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    fieldDeriv (fun y => c * f y) t = c * fieldDeriv f t := by
  unfold fieldDeriv
  simp_rw [mul_left_comm (w _) c]
  exact derivWithin_const_mul_field c

theorem fieldDeriv_rescale (c : ℝ) (q : Tests N) (i : Fin N) (t : ℝ) :
    fieldDeriv (rescale c q i) t = c * fieldDeriv (q i) t :=
  fieldDeriv_const_mul c (q i) t

theorem fieldDeriv_unit {D : ℝ} (hd : 0 < D) (hf : |fieldDeriv f x| ≤ D) :
    |fieldDeriv (fun t => D⁻¹ * f t) x| ≤ 1 := by
  rw [fieldDeriv_const_mul, abs_mul, abs_inv, abs_of_pos hd, inv_mul_le_iff₀ hd, mul_one]
  exact hf

theorem oddField_rescale (A : Matrix (Fin k) (Fin N) ℝ) (c : ℝ) (q : Tests N) :
    oddField A (rescale c q) = fun z => c * oddField A q z := by
  funext z
  simp only [oddField, fieldDeriv_rescale, Finset.mul_sum, mul_left_comm c]

theorem evenField_rescale (A : Matrix (Fin k) (Fin N) ℝ) (c : ℝ) (q : Tests N) :
    evenField A (rescale c q) = fun z => c * evenField A q z := by
  funext z
  simp only [evenField, fieldDeriv_rescale, Finset.mul_sum, mul_left_comm c]

theorem evenMain_rescale (A : Matrix (Fin k) (Fin N) ℝ) (c : ℝ) (q : Tests N) :
    evenMain A (rescale c q) = c * evenMain A q := by
  rw [evenMain, evenMain, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have heq : (fun t => w t * rescale c q i t * (3 * w t - 2)) =
      fun t => c * (w t * q i t * (3 * w t - 2)) := by
    funext t
    unfold rescale
    ring
  rw [heq, avg_const_mul]
  ring

theorem zero_size_sum (X : Frame d N) (hp : ∀ i, ContinuousOn (q i) I)
    (hz : familySize q = 0) : (∑ i, expect X (fun z => q i (z i))) = 0 := by
  refine Finset.sum_eq_zero fun i _ => ?_
  have hi : testSize (q i) = 0 :=
    le_antisymm ((testSize_le_familySize q i).trans_eq hz) (testSize_nonneg (hp i))
  have he : EqOn (fun z => q i (X z i)) (fun _ => 0) (domain X) :=
    fun _ hx => eq_zero_of_testSize_zero (hp i) hi (mem_coord hx i)
  unfold expect
  rw [setIntegral_congr_fun (domain_compact X).measurableSet he]
  simp

theorem zero_size_quartic (A : Matrix (Fin k) (Fin N) ℝ) (hp : ∀ i, ContinuousOn (q i) I)
    (hz : familySize q = 0) : quarticSum A q = 0 := by
  refine Finset.sum_eq_zero fun i _ => ?_
  have hi : testSize (q i) = 0 :=
    le_antisymm ((testSize_le_familySize q i).trans_eq hz) (testSize_nonneg (hp i))
  have he : EqOn (fun t => t ^ 4 * q i t) (fun _ => 0) I := by
    intro t ht
    simp only [eq_zero_of_testSize_zero (hp i) hi ht, mul_zero]
  rw [fourth, avg_congr he]
  simp [avg]

/-- The field estimates may have distinct constants. The factor 2 from the
divergence multiplies the even field error, and 2 (-9/4) (-1/4) = 9/8. -/
theorem marginal_zero_of_field_errors (hN : 0 < N) {Co Ce : ℝ}
    (hp : ∀ i, ContDiffOn ℝ 1 (q i) I) (he : ∀ i t, t ∈ I → q i (-t) = q i t)
    (h₀ : ∀ i, avg (q i) = 0) (h₂ : ∀ i, avg (fun t => t ^ 2 * q i t) = 0)
    (hdiv : expect X (divField A (u ∘ q)) = 0)
    (ho : |expect X (oddField A (h ∘ q))| ≤ Co * familySize q * scale A hN)
    (hv : |expect X (evenField A (v ∘ q)) - (-9 / 4) * evenMain A (v ∘ q)| ≤
      Ce * familySize q * scale A hN) :
    |(∑ i, expect X (fun z => q i (z i))) - 9 / 8 * quarticSum A q| ≤
      (Co + 2 * Ce) * familySize q * scale A hN := by
  rw [split_fields hp he h₀ h₂ hdiv]
  rw [evenMain_v A (fun i => (hp i).continuousOn) he h₀ h₂] at hv
  have eq : expect X (oddField A (h ∘ q)) + 2 * expect X (evenField A (v ∘ q)) -
      9 / 8 * quarticSum A q =
      expect X (oddField A (h ∘ q)) + 2 * (expect X (evenField A (v ∘ q)) -
        (-9 / 4) * (-(1 / 4) * quarticSum A q)) := by ring
  rw [eq]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  linarith

private theorem remove_normalization {D R C S : ℝ} (hd : 0 < D)
    (h : |D⁻¹ * R| ≤ C * S) : |R| ≤ C * D * S := by
  rw [abs_mul, abs_inv, abs_of_pos hd, inv_mul_le_iff₀ hd] at h
  exact h.trans_eq (by ring)

/-- The odd-field bound is needed only for h divided by the size of this family. -/
theorem odd_error_of_unit_bound (hN : 0 < N) {Co : ℝ}
    (hp : ∀ i, ContDiffOn ℝ ∞ (q i) I) (he : ∀ i t, t ∈ I → q i (-t) = q i t)
    (h₀ : ∀ i, avg (q i) = 0) (h₂ : ∀ i, avg (fun t => t ^ 2 * q i t) = 0)
    (hd : 0 < familySize q)
    (ho :
      let r := rescale (familySize q)⁻¹ (h ∘ q)
      (∀ i, ContDiffOn ℝ ∞ (r i) I) →
      (∀ i t, t ∈ I → r i (-t) = -r i t) → (∀ i t, t ∈ I → |fieldDeriv (r i) t| ≤ 1) →
      |expect X (oddField A r)| ≤ Co * scale A hN) :
    |expect X (oddField A (h ∘ q))| ≤ Co * familySize q * scale A hN := by
  let c := (familySize q)⁻¹
  have hc (i : Fin N) : ContDiffOn ℝ ∞ (rescale c (h ∘ q) i) I :=
    contDiffOn_const.mul (h_smooth (hp i))
  have hr (i : Fin N) (t : ℝ) (ht : t ∈ I) :
      rescale c (h ∘ q) i (-t) = -rescale c (h ∘ q) i t := by
    simp only [rescale, Function.comp_apply, h_odd (he i) ht, mul_neg]
  have hb (i : Fin N) (t : ℝ) (ht : t ∈ I) :
      |fieldDeriv (rescale c (h ∘ q) i) t| ≤ 1 := by
    apply fieldDeriv_unit (f := h (q i)) hd
    rw [fieldDeriv_h (hp i).continuousOn (h₀ i) (h₂ i) ht]
    exact (abs_wp_le_testSize (hp i).continuousOn ht).trans (testSize_le_familySize q i)
  have heq := ho hc hr hb
  rw [oddField_rescale, expect_const_mul] at heq
  exact remove_normalization hd heq

/-- The even field has common mean parameter zero for this family. -/
theorem even_error_of_unit_bound (hN : 0 < N) {Ce : ℝ}
    (hp : ∀ i, ContDiffOn ℝ ∞ (q i) I) (he : ∀ i t, t ∈ I → q i (-t) = q i t)
    (h₀ : ∀ i, avg (q i) = 0) (h₂ : ∀ i, avg (fun t => t ^ 2 * q i t) = 0)
    (hd : 0 < familySize q)
    (hv :
      let r := rescale (familySize q)⁻¹ (v ∘ q)
      (∀ i, ContDiffOn ℝ ∞ (r i) I) →
      (∀ i t, t ∈ I → r i (-t) = r i t) → (∀ i t, t ∈ I → |fieldDeriv (r i) t| ≤ 1) →
      (∀ i, avg (fun t => w t * r i t) = 0) →
      |expect X (evenField A r) - (-9 / 4) * evenMain A r| ≤ Ce * scale A hN) :
    |expect X (evenField A (v ∘ q)) - (-9 / 4) * evenMain A (v ∘ q)| ≤
      Ce * familySize q * scale A hN := by
  let c := (familySize q)⁻¹
  have hc (i : Fin N) : ContDiffOn ℝ ∞ (rescale c (v ∘ q) i) I :=
    contDiffOn_const.mul (v_smooth (hp i))
  have hr (i : Fin N) (t : ℝ) (ht : t ∈ I) :
      rescale c (v ∘ q) i (-t) = rescale c (v ∘ q) i t := by
    simp only [rescale, Function.comp_apply, v_even (hp i).continuousOn (he i) (h₀ i) ht]
  have hb (i : Fin N) (t : ℝ) (ht : t ∈ I) :
      |fieldDeriv (rescale c (v ∘ q) i) t| ≤ 1 := by
    apply fieldDeriv_unit (f := v (q i)) hd
    rw [fieldDeriv_v (hp i).continuousOn (he i) (h₀ i) ht,
      w_mul_u (hp i).continuousOn (h₀ i) ht]
    exact (abs_wu_le_testSize (hp i).continuousOn ht).trans (testSize_le_familySize q i)
  have hm (i : Fin N) : avg (fun t => w t * rescale c (v ∘ q) i t) = 0 := by
    simp only [rescale, Function.comp_apply, mul_left_comm (w _) c, avg_const_mul,
      avg_w_mul_v_zero (hp i).continuousOn (he i) (h₀ i) (h₂ i), mul_zero]
  have heq := hv hc hr hb hm
  rw [evenField_rescale, expect_const_mul, evenMain_rescale, mul_left_comm (-9 / 4 : ℝ) c,
    ← mul_sub] at heq
  exact remove_normalization hd heq

/-- Theorem 1.7 at s = 0. For fixed A and X only the integrated divergence
for Bu and the two unit-derivative field estimates remain as geometric inputs.
All means, the section law, the normalization and the scale are explicit. -/
theorem marginal_zero (hN : 0 < N) {Co Ce : ℝ}
    (hp : ∀ i, ContDiffOn ℝ ∞ (q i) I) (he : ∀ i t, t ∈ I → q i (-t) = q i t)
    (h₀ : ∀ i, avg (q i) = 0) (h₂ : ∀ i, avg (fun t => t ^ 2 * q i t) = 0)
    (hdiv : expect X (divField A (u ∘ q)) = 0)
    (ho :
      let r := rescale (familySize q)⁻¹ (h ∘ q)
      (∀ i, ContDiffOn ℝ ∞ (r i) I) →
      (∀ i t, t ∈ I → r i (-t) = -r i t) → (∀ i t, t ∈ I → |fieldDeriv (r i) t| ≤ 1) →
      |expect X (oddField A r)| ≤ Co * scale A hN)
    (hv :
      let r := rescale (familySize q)⁻¹ (v ∘ q)
      (∀ i, ContDiffOn ℝ ∞ (r i) I) →
      (∀ i t, t ∈ I → r i (-t) = r i t) → (∀ i t, t ∈ I → |fieldDeriv (r i) t| ≤ 1) →
      (∀ i, avg (fun t => w t * r i t) = 0) →
      |expect X (evenField A r) - (-9 / 4) * evenMain A r| ≤ Ce * scale A hN) :
    |(∑ i, expect X (fun z => q i (z i))) -
      9 / 8 * ∑ i, rho A i ^ 2 * avg (fun t => t ^ 4 * q i t)| ≤
      (Co + 2 * Ce) * (⨆ i, testSize (q i)) * scale A hN := by
  change |(∑ i, expect X (fun z => q i (z i))) - 9 / 8 * quarticSum A q| ≤
    (Co + 2 * Ce) * familySize q * scale A hN
  have hc := fun i => (hp i).continuousOn
  rcases (familySize_nonneg hN hc).eq_or_lt with hz | hd
  · rw [zero_size_sum X hc hz.symm, zero_size_quartic A hc hz.symm, ← hz]
    simp
  · exact marginal_zero_of_field_errors hN (fun i => (hp i).of_le (by simp)) he h₀ h₂ hdiv
      (odd_error_of_unit_bound hN hp he h₀ h₂ hd ho)
      (even_error_of_unit_bound hN hp he h₀ h₂ hd hv)

/-! ### Removing the log-determinant cutoff in the divergence of Bu

We can alternatively use the earlier cutoff identity of §3 as input. The
exceptional faces are null and both integrands before cutoff are integrable.
No inverse moment estimate is needed in this step. -/

open Filter

private theorem ae_coord_ne (X : Frame d N) (i : Fin N) {c : ℝ} (hc : c ≠ 0) :
    ∀ᵐ z ∂(volume : Measure (Space d)), X z i ≠ c := by
  let s : AffineSubspace ℝ (Space d) :=
    { carrier := {z | X z i = c}
      smul_vsub_vadd_mem' := by
        intro r a b z ha hb hz
        change X a i = c at ha
        change X b i = c at hb
        change X z i = c at hz
        change X (r • (a - b) + z) i = c
        simp [ha, hb, hz] }
  have hs : s ≠ ⊤ := by
    intro htop
    have hzero : (0 : Space d) ∈ s := by rw [htop]; exact AffineSubspace.mem_top _ _ _
    change X 0 i = c at hzero
    exact hc (by simpa using hzero.symm)
  rw [ae_iff]
  simp only [not_not]
  exact Measure.addHaar_affineSubspace volume s hs

theorem ae_open_cube (X : Frame d N) :
    ∀ᵐ z ∂volume.restrict (domain X), ∀ i, X z i ∈ Ioo (-1 : ℝ) 1 := by
  refine ae_all_iff.mpr fun i => ?_
  filter_upwards [ae_restrict_mem (domain_compact X).measurableSet,
    ae_restrict_of_ae (ae_coord_ne X i (c := -1) (by norm_num)),
    ae_restrict_of_ae (ae_coord_ne X i (c := 1) one_ne_zero)] with z hz hl hr
  exact ⟨lt_of_le_of_ne (mem_coord hz i).1 (Ne.symm hl), lt_of_le_of_ne (mem_coord hz i).2 hr⟩

theorem ae_det_pos (X : Frame d N) (hA : A * Aᵀ = 1) :
    ∀ᵐ z ∂volume.restrict (domain X), 0 < (gram A (X z)).det := by
  filter_upwards [ae_open_cube X] with z hz
  have hw (i : Fin N) : 0 < w (X z i) := by
    unfold w
    nlinarith [(hz i).1, (hz i).2]
  have hinj : Function.Injective A.vecMul := by
    intro b c hbc
    simpa only [vecMul_vecMul, hA, vecMul_one] using congrArg (fun y => y ᵥ* Aᵀ) hbc
  have hpd : (gram A (X z)).PosDef := by
    simpa only [gram, weights, conjTranspose_eq_transpose_of_trivial] using
      (PosDef.diagonal hw).mul_mul_conjTranspose_same (B := A) hinj
  exact hpd.det_pos

def mixedField (A : Matrix (Fin k) (Fin N) ℝ) (q : Tests N) (x : Space N) : ℝ :=
  (fun i => ell A x i * x i) ⬝ᵥ (tangent A x *ᵥ fun i => q i (x i))

theorem mixedField_integrable (A : Matrix (Fin k) (Fin N) ℝ) (X : Frame d N)
    (hc : ∀ i, ContinuousOn (q i) I) :
    IntegrableOn (fun z => mixedField A q (X z)) (domain X) := by
  simp_rw [mixedField, tangent_contract]
  apply integrable_finsetSum
  intro i _
  have hl := weighted_coord_integrable X i (measurable_ell_entry A i)
    (fun _ hz => weighted_ell_bound A hz i) (f := fun t => t * q i t)
    (continuousOn_id.mul (hc i))
  obtain ⟨C, hb⟩ := weighted_y_bound A i
  have hy := weighted_coord_integrable X i (measurable_y_entry A i) hb (hc i)
  refine (Integrable.sub hl hy).congr ?_
  exact Eventually.of_forall fun z => by simp only [Pi.sub_apply]; ring

theorem divField_integrable (A : Matrix (Fin k) (Fin N) ℝ) (X : Frame d N)
    (hp : ∀ i, ContDiffOn ℝ 1 (q i) I) (he : ∀ i t, t ∈ I → q i (-t) = q i t)
    (h₀ : ∀ i, avg (q i) = 0) (h₂ : ∀ i, avg (fun t => t ^ 2 * q i t) = 0) :
    IntegrableOn (fun z => divField A (u ∘ q) (X z)) (domain X) := by
  have hc := fun i => (hp i).continuousOn
  have hi : IntegrableOn (fun z => testSum q (X z)) (domain X) :=
    integrable_finsetSum _ fun i _ => coord_integrable X i (hc i)
  have ho := oddField_integrable A X hc h₀ h₂
  have hv := evenField_integrable A X hc he h₀
  refine ((Integrable.sub hi ho).sub (Integrable.const_mul hv 2)).congr ?_
  filter_upwards [ae_restrict_mem (domain_compact X).measurableSet] with z hz
  exact (divField_primitives A hp he h₀ h₂ (mem_coord hz)).symm

/-- Evaluate a transition profile at log det U + n + 1. At singular points set
both the cutoff and the cutoff derivative to zero. -/
def cut (A : Matrix (Fin k) (Fin N) ℝ) (ψ : ℝ → ℝ) (n : ℕ) (z : Space N) :=
  if (gram A z).det = 0 then 0 else ψ (Real.log (gram A z).det + n + 1)

theorem cut_measurable (A : Matrix (Fin k) (Fin N) ℝ) (n : ℕ) (hψ : Continuous f) :
    Measurable (cut A f n) := by
  have hc : Continuous (gram A) := by unfold gram weights w; fun_prop
  have hm := hc.matrix_det.measurable
  exact Measurable.ite (measurableSet_eq_fun hm measurable_const) measurable_const
    (hψ.measurable.comp ((hm.log.add measurable_const).add measurable_const))

theorem expect_cut_limit (hA : A * Aᵀ = 1) {F : Space N → ℝ}
    (hF : IntegrableOn (fun z => F (X z)) (domain X)) (hc : Continuous f)
    {C : ℝ} (hb : ∀ t, |f t| ≤ C) {c : ℝ} (hl : ∀ t, 1 < t → f t = c) :
    Tendsto (fun n => expect X (fun z => cut A f n z * F z)) atTop (𝓝 (c * expect X F)) := by
  rw [← expect_const_mul]
  unfold expect
  apply Tendsto.div_const
  apply tendsto_integral_of_dominated_convergence (fun z => C * ‖F (X z)‖)
  · intro n
    exact ((cut_measurable A n hc).comp X.continuous.measurable).aestronglyMeasurable.mul
      hF.aestronglyMeasurable
  · exact (Integrable.norm hF).const_mul C
  · intro n
    filter_upwards [ae_det_pos X hA] with z hz
    rw [norm_mul, Real.norm_eq_abs, cut, ite_eq_right hz.ne']
    exact mul_le_mul_of_nonneg_right (hb _) (norm_nonneg _)
  · filter_upwards [ae_det_pos X hA] with z hz
    apply tendsto_const_nhds.congr'
    obtain ⟨m, hm⟩ := exists_nat_gt (-Real.log (gram A (X z)).det)
    filter_upwards [eventually_ge_atTop m] with n hn
    have hmn : (m : ℝ) ≤ n := by exact_mod_cast hn
    simp only [cut, ite_eq_right hz.ne', hl _ (show 1 < Real.log (gram A (X z)).det + n + 1 by linarith)]

private theorem transition_deriv_cont : Continuous (deriv Real.smoothTransition) :=
  (show ContDiff ℝ 1 Real.smoothTransition by fun_prop).continuous_deriv_one

private theorem transition_deriv_right (t : ℝ) (ht : 1 < t) :
    deriv Real.smoothTransition t = 0 := by
  have he : Real.smoothTransition =ᶠ[𝓝 t] fun _ => 1 := by
    filter_upwards [lt_mem_nhds ht] with s hs
    exact Real.smoothTransition.one_of_one_le (le_of_lt hs)
  rw [he.deriv_eq]
  simp

private theorem transition_deriv_bound :
    ∃ C : ℝ, ∀ t, |deriv Real.smoothTransition t| ≤ C := by
  obtain ⟨C, hb⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    transition_deriv_cont.continuousOn
  refine ⟨max 0 C, fun t => ?_⟩
  rcases lt_or_ge t 0 with ht | ht
  · have he : Real.smoothTransition =ᶠ[𝓝 t] fun _ => 0 := by
      filter_upwards [gt_mem_nhds ht] with s hs
      exact Real.smoothTransition.zero_of_nonpos (le_of_lt hs)
    simp [he.deriv_eq]
  rcases lt_or_ge 1 t with h | h
  · simp [transition_deriv_right t h]
  · rw [← Real.norm_eq_abs]
    exact (hb t ⟨ht, h⟩).trans (le_max_right _ _)

/-- Passage from equation (cut) for the single field Bu to the integrated
divergence input of `marginal_zero`. The transition is fixed and smooth. -/
theorem divergence_of_cut (hA : A * Aᵀ = 1)
    (hp : ∀ i, ContDiffOn ℝ 1 (q i) I) (he : ∀ i t, t ∈ I → q i (-t) = q i t)
    (h₀ : ∀ i, avg (q i) = 0) (h₂ : ∀ i, avg (fun t => t ^ 2 * q i t) = 0)
    (hcut : ∀ n : ℕ,
      expect X (fun z => cut A Real.smoothTransition n z * divField A (u ∘ q) z) =
      2 * expect X (fun z => cut A (deriv Real.smoothTransition) n z * mixedField A (u ∘ q) z)) :
    expect X (divField A (u ∘ q)) = 0 := by
  have hleft := expect_cut_limit hA (F := divField A (u ∘ q))
    (divField_integrable A X hp he h₀ h₂) Real.smoothTransition.continuous
    (C := 1) (fun t => by
      rw [abs_of_nonneg (Real.smoothTransition.nonneg t)]
      exact Real.smoothTransition.le_one t)
    (c := 1) (fun _ ht => Real.smoothTransition.one_of_one_le ht.le)
  have hu (i : Fin N) : ContinuousOn ((u ∘ q) i) I := (quotient_c1 (hp i)).continuousOn
  obtain ⟨C, hb⟩ := transition_deriv_bound
  have hright := (expect_cut_limit hA (F := mixedField A (u ∘ q))
    (mixedField_integrable A X hu) transition_deriv_cont hb transition_deriv_right).const_mul 2
  have eq := tendsto_nhds_unique (hleft.congr' (Eventually.of_forall hcut)) hright
  simpa using eq


/-- Forget the subtype in the coordinates of the actual section. -/
def sectionFrame (A : Matrix (Fin k) (Fin N) ℝ)
    (coord : Space (N - k) ≃ₗᵢ[ℝ] LinearMap.ker A.toEuclideanLin) : Frame (N - k) N :=
  (LinearMap.ker A.toEuclideanLin).subtypeₗᵢ.comp coord.toLinearIsometry

/-- Section version of Theorem 1.7 at zero tilt. The three inputs from the
field analysis are (cut) for Bu, (oddfield) for normalized h and (evenfield)
for normalized v at common mean parameter zero. The constants are allowed to
depend on the upper bound for m in those estimates. -/
theorem marginal_zero_section (hN : 0 < N) (hA : A * Aᵀ = 1)
    (coord : Space (N - k) ≃ₗᵢ[ℝ] LinearMap.ker A.toEuclideanLin) {Co Ce : ℝ}
    (hp : ∀ i, ContDiffOn ℝ ∞ (q i) I) (he : ∀ i t, t ∈ I → q i (-t) = q i t)
    (h₀ : ∀ i, avg (q i) = 0) (h₂ : ∀ i, avg (fun t => t ^ 2 * q i t) = 0)
    (hcut : ∀ n : ℕ,
      expect (sectionFrame A coord)
        (fun z => cut A Real.smoothTransition n z * divField A (u ∘ q) z) =
      2 * expect (sectionFrame A coord)
        (fun z => cut A (deriv Real.smoothTransition) n z * mixedField A (u ∘ q) z))
    (ho :
      let r := rescale (familySize q)⁻¹ (h ∘ q)
      (∀ i, ContDiffOn ℝ ∞ (r i) I) →
      (∀ i t, t ∈ I → r i (-t) = -r i t) → (∀ i t, t ∈ I → |fieldDeriv (r i) t| ≤ 1) →
      |expect (sectionFrame A coord) (oddField A r)| ≤ Co * scale A hN)
    (hv :
      let r := rescale (familySize q)⁻¹ (v ∘ q)
      (∀ i, ContDiffOn ℝ ∞ (r i) I) →
      (∀ i t, t ∈ I → r i (-t) = r i t) → (∀ i t, t ∈ I → |fieldDeriv (r i) t| ≤ 1) →
      (∀ i, avg (fun t => w t * r i t) = 0) →
      |expect (sectionFrame A coord) (evenField A r) - (-9 / 4) * evenMain A r| ≤
        Ce * scale A hN) :
    |(∑ i, expect (sectionFrame A coord) (fun z => q i (z i))) -
      9 / 8 * ∑ i, rho A i ^ 2 * avg (fun t => t ^ 4 * q i t)| ≤
      (Co + 2 * Ce) * (⨆ i, testSize (q i)) * scale A hN := by
  have hdiv := divergence_of_cut hA (fun i => (hp i).of_le (by simp)) he h₀ h₂ hcut
  exact marginal_zero hN hp he h₀ h₂ hdiv ho hv

end CubeSections.Primitives

