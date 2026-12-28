-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeSections.ProfileVariation
public import CubeSections.Exceptional
public import CubeSections.Weighted
@[expose] public section
noncomputable section
namespace CubeSections
open MeasureTheory Set Real Matrix Tangent
open scoped Matrix.Norms.Frobenius

def replacementConstant (m₀ : ℝ) :=
  let a := 2 / (1 - √(2*m₀))
  √(2*(a+1/2)^2*(2*a^2+9/2)) + 9/2 * ((1+2/√3)*a)

namespace Section
variable {N k : ℕ} (S : Section N k)

lemma neg_integral (g : E (N-k) → ℝ) :
    (∫ z, g (-z) ∂S.law) = ∫ z, g z ∂S.law := by
  have h := (Measure.measurePreserving_neg (volume : Measure (E (N-k)))).setIntegral_preimage_emb
    (MeasurableEquiv.neg _).measurableEmbedding g S.K
  have he : Neg.neg ⁻¹' S.K = S.K := Set.ext fun x => S.mem_neg x
  rw [he] at h
  rw [law_integral, law_integral, h]

theorem marginal_error {f : ℝ → ℝ} {K : ℝ} (hf : Continuous f)
    (hb : ∀ t ∈ Icc (-1:ℝ) 1, |f t| ≤ K) (i : Fin N) :
    |(∫ z, f (S.X z i) ∂S.law) - mean f| ≤ 2*K*S.Dcoord i := by
  let g (t : ℝ) := (f t + f (-t))/2
  have hg : Continuous g := by unfold g; fun_prop
  have he (t : ℝ) (_ : t ∈ Icc (-1:ℝ) 1) : g (-t) = g t := by
    simp [g, add_comm]
  have hbg (t : ℝ) (ht : t ∈ Icc (-1:ℝ) 1) : |g t| ≤ K := by
    have hn : -t ∈ Icc (-1:ℝ) 1 := by constructor <;> linarith [ht.1, ht.2]
    unfold g
    rw [abs_div]
    norm_num
    linarith [abs_add_le (f t) (f (-t)), hb t ht, hb (-t) hn]
  have hmean : mean g = mean f := by
    unfold mean g
    have hn : Continuous (fun t => f (-t)) := hf.comp continuous_neg
    rw [intervalIntegral.integral_div, intervalIntegral.integral_add (hf.intervalIntegrable _ _)
      (hn.intervalIntegrable _ _), intervalIntegral.integral_comp_neg, neg_neg]
    ring
  have hav : S.avg (fun x => g (x i)) = (∫ z, f (S.X z i) ∂S.law) := by
    let u := fun z => f (S.X z i)
    have hx := S.X_cont
    have hu : Continuous u := by unfold u; fun_prop
    have h₀ (z) : g (S.X z i) = (u z + u (-z))/2 := by
      simp [u, g, X, embed]
    change ((∫ z in S.K, g (S.X z i)) / S.vol) = _
    rw [← law_integral]
    simp_rw [h₀]
    rw [integral_div, integral_add (S.integral_continuous hu)
      (S.integral_continuous (show Continuous (fun z => u (-z)) from hu.comp continuous_neg)),
      S.neg_integral u]
    change ((∫ z, u z ∂S.law) + (∫ z, u z ∂S.law))/2 = ∫ z, u z ∂S.law
    ring
  simpa only [hmean, hav] using S.even_marginal_error hg he hbg i

lemma discrepancy_uniform {m₀ : ℝ} (hm : S.m ≤ m₀) (h₀ : m₀ < 1/2) :
    (∫ z, InverseWeight.discrepancy S.A (Tangent.weight (S.X z)) ∂S.law) ≤
    2 * (2/(1-√(2*m₀)) + 1/2)^2 * S.m * S.δ := by
  have h := hm.trans_lt h₀
  refine (S.discrepancy_le_mJ h).trans ?_
  have hJ := S.J_le_uniform hm h₀ (LinearIdentity.sum_Dcoord_sq_le S h)
  exact (mul_le_mul_of_nonneg_left hJ S.m_pos.le).trans_eq (by ring)

theorem uniform_replacement {m₀ K : ℝ} (hm : S.m ≤ m₀) (h₀ : m₀ < 1/2)
    (hK : 0 ≤ K) {b : Fin N → ℝ → ℝ} (hc : ∀ i, Continuous (b i))
    (hb : ∀ i t, |t| ≤ 1 → |b i t| ≤ K) :
    |(∫ z, Weighted.tested (Tangent.weight (S.X z)) (l S.A (Tangent.weight (S.X z)))
      (fun i => b i (S.X z i)) ∂S.law) -
      9/4 * ∑ i, S.ρ i^2 * mean (fun t => (1-t^2)*b i t)| ≤ K * replacementConstant m₀ * S.scale := by
  have hp := hm.trans_lt h₀
  have hq := LinearIdentity.sum_Dcoord_sq_le S hp
  let w := fun z => Tangent.weight (S.X z)
  have hx := S.X_cont
  have mw : Measurable w := by unfold w Tangent.weight; fun_prop
  have hl := Weighted.normal_diag_measurable S.A mw
  have mb : Measurable (fun z i => b i (S.X z i)) :=
    Measurable.of_eval fun i => ((hc i).comp ((continuous_apply _).comp hx)).measurable
  have hw : ∀ᵐ z ∂S.law, ∀ i, 0 ≤ w z i :=
    S.ae_open.mono fun _ hx => weight_nonneg (Cutoff.cube_sq hx)
  have hw₁ : ∀ᵐ z ∂S.law, ∀ i, w z i ≤ 1 :=
    Filter.Eventually.of_forall fun _ _ => sub_le_self _ (sq_nonneg _)
  have hbound : ∀ᵐ z ∂S.law, ∀ i, |b i (S.X z i)| ≤ K :=
    S.ae_open.mono fun z hz i => hb i _ (hz i).le
  have ht (i : Fin N) : |(∫ z, w z i * b i (S.X z i) ∂S.law) -
      mean (fun t => (1-t^2)*b i t)| ≤ 2*K*S.Dcoord i := by
    apply S.marginal_error (f := fun t => (1-t^2)*b i t) (by fun_prop)
    intro t ht
    have hw' : 0 ≤ 1-t^2 := by nlinarith [ht.1, ht.2]
    rw [abs_mul, abs_of_nonneg hw']
    exact (mul_le_of_le_one_left (abs_nonneg _) (sub_le_self _ (sq_nonneg _))).trans
      (hb i t (abs_le.mpr ht))
  have ha : 0 < 1 - √(2*m₀) := sub_pos.mpr ((Real.sqrt_lt' zero_lt_one).mpr (by linarith))
  exact Weighted.uniform_replacement hK S.m_pos.le (by linarith) S.ρ_nonneg S.ρ_le_m
    mw hl mb hw hw₁ hbound (S.M_integrable hp) (S.M_le_uniform hm h₀ hq)
    (S.discrepancy_integrable hp) (S.discrepancy_uniform hm h₀) (by positivity)
    (S.Dcoord_frobenius_le_uniform hm h₀ hq) ht

end Section
end CubeSections
