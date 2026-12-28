-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeSections.Inputs.Published
@[expose] public section
noncomputable section
open Real MeasureTheory
open scoped InnerProductSpace
namespace CubeSections.BL

open Filter

/-- A unit vector defines a surjective functional, so its preimages of
Lebesgue null sets are null even when the fibers have infinite volume. -/
private theorem ae_inner {d : ℕ} (v : E d) (hv : ‖v‖ = 1)
    {p : ℝ → Prop} (hp : ∀ᵐ t : ℝ, p t) : ∀ᵐ y : E d, p ⟪v, y⟫_ℝ := by
  let L := innerₗ (E d) v
  have hs : Function.Surjective L := by
    intro t
    exact ⟨t • v, by simp [L, hv]⟩
  obtain ⟨a, _, ha⟩ := L.exists_map_addHaar_eq_smul_addHaar volume volume hs
  have hac : volume.map L ≪ (volume : Measure ℝ) := by
    rw [ha]
    exact Measure.smul_absolutelyContinuous
  exact ae_of_ae_map L.continuous_of_finiteDimensional.aemeasurable (hac.ae_le hp)

/-- Fatou's lemma gives both integrability and the limiting upper bound. -/
private theorem fatou_bound {α : Type*} [MeasureSpace α]
    {F : α → ℝ} {G : ℕ → α → ℝ} {B : ℝ} {b : ℕ → ℝ}
    (hF : 0 ≤ᵐ[volume] F) (hm : Measurable F) (hG : ∀ n, 0 ≤ᵐ[volume] G n)
    (hlim : ∀ᵐ x, Tendsto (fun n => G n x) atTop (nhds (F x)))
    (hB : 0 ≤ B) (hb : Tendsto b atTop (nhds B))
    (h : ∀ n, Integrable (G n) ∧ (∫ x, G n x) ≤ b n) :
    Integrable F ∧ (∫ x, F x) ≤ B := by
  have hle : (∫⁻ x, ENNReal.ofReal (F x)) ≤ ENNReal.ofReal B := by
    calc
      _ = ∫⁻ x, liminf (fun n => ENNReal.ofReal (G n x)) atTop := by
        apply lintegral_congr_ae
        filter_upwards [hlim] with x hx using (ENNReal.tendsto_ofReal hx).liminf_eq.symm
      _ ≤ liminf (fun n => ∫⁻ x, ENNReal.ofReal (G n x)) atTop :=
        lintegral_liminf_le' fun n => (h n).1.aemeasurable.ennreal_ofReal
      _ ≤ liminf (fun n => ENNReal.ofReal (b n)) atTop := by
        refine liminf_le_liminf (Eventually.of_forall fun n => ?_)
        rw [← ofReal_integral_eq_lintegral_ofReal (h n).1 (hG n)]
        exact ENNReal.ofReal_le_ofReal (h n).2
      _ = _ := (ENNReal.tendsto_ofReal hb).liminf_eq
  have hi : Integrable F :=
    ⟨hm.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal hF).2
      (hle.trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨hi, (ENNReal.ofReal_le_ofReal_iff hB).mp ?_⟩
  rwa [ofReal_integral_eq_lintegral_ofReal hi hF]

/-- Transfer a geometric Brascamp–Lieb bound along almost everywhere
approximations whose one-dimensional integrals converge. -/
theorem transfer {d r : ℕ} (v : Fin r → E d) (c : Fin r → ℝ)
    (hv : ∀ i, ‖v i‖ = 1) (hc : ∀ i, 0 < c i)
    (f : Fin r → ℝ → ℝ) (hf : ∀ i t, 0 ≤ f i t) (hm : ∀ i, Measurable (f i))
    (g : Fin r → ℕ → ℝ → ℝ) (hg : ∀ i n t, 0 < g i n t)
    (hlim : ∀ i, ∀ᵐ t : ℝ, Tendsto (fun n => g i n t) atTop (nhds (f i t)))
    (hint : ∀ i, Tendsto (fun n => ∫ t, g i n t) atTop (nhds (∫ t, f i t)))
    (hBL : ∀ n, Integrable (fun y : E d => ∏ i, (g i n ⟪v i,y⟫_ℝ) ^ c i) ∧
      (∫ y : E d, ∏ i, (g i n ⟪v i,y⟫_ℝ) ^ c i) ≤ ∏ i, (∫ t, g i n t) ^ c i) :
    Integrable (fun y : E d => ∏ i, (f i ⟪v i,y⟫_ℝ) ^ c i) ∧
    (∫ y : E d, ∏ i, (f i ⟪v i,y⟫_ℝ) ^ c i) ≤ ∏ i, (∫ t, f i t) ^ c i := by
  refine fatou_bound (G := fun n y => ∏ i, (g i n ⟪v i,y⟫_ℝ) ^ c i)
    (b := fun n => ∏ i, (∫ t, g i n t) ^ c i) ?_ ?_ ?_ ?_ ?_ ?_ hBL
  · exact Eventually.of_forall fun y =>
      Finset.prod_nonneg fun i _ => Real.rpow_nonneg (hf i _) _
  · refine Finset.measurable_prod _ fun i _ => ?_
    exact ((hm i).comp (continuous_const.inner continuous_id).measurable).pow_const _
  · exact fun n => Eventually.of_forall fun y =>
      Finset.prod_nonneg fun i _ => Real.rpow_nonneg (hg i n _).le _
  · filter_upwards [ae_all_iff.mpr fun i => ae_inner (v i) (hv i) (hlim i)] with y hy
    exact tendsto_finsetProd _ fun i _ => (hy i).rpow_const (.inr (hc i).le)
  · exact Finset.prod_nonneg fun i _ => Real.rpow_nonneg (integral_nonneg (hf i)) _
  · exact tendsto_finsetProd _ fun i _ => (hint i).rpow_const (.inr (hc i).le)

end CubeSections.BL
