-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeSections.HeatTest
@[expose] public section
noncomputable section
namespace CubeSections
open MeasureTheory Real Matrix Set Filter
open scoped Topology

lemma profile_moment_le {g : ℝ → ℝ} (hc : Continuous g)
    (hm : AntitoneOn g (Ici 0)) (hn : (∫ u in (0:ℝ)..1, g u) = 1) :
    (∫ u in (0:ℝ)..1, u^2 * g u) ≤ 1/3 := by
  let a := √(1/3:ℝ)
  have ha : 0 ≤ a := sqrt_nonneg _
  have ha2 : a^2 = 1/3 := Real.sq_sqrt (by norm_num)
  have hi : IntervalIntegrable g volume 0 1 := hc.intervalIntegrable _ _
  have hj : IntervalIntegrable (fun x : ℝ => x^2) volume (0:ℝ) 1 :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have hm' : (∫ u in (0:ℝ)..1, u^2*g u) ≤
      ∫ u in (0:ℝ)..1, (1/3*g u + (u^2-1/3)*g a) := by
    refine intervalIntegral.integral_mono_on zero_le_one
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _) ?_
    intro u hu
    rcases le_total u a with h|h
    · have hu2 : u^2 ≤ 1/3 := (pow_le_pow_left₀ hu.1 h 2).trans_eq ha2
      nlinarith [mul_nonneg (sub_nonneg.mpr hu2) (sub_nonneg.mpr (hm hu.1 ha h))]
    · have hu2 : 1/3 ≤ u^2 := ha2 ▸ pow_le_pow_left₀ ha h 2
      nlinarith [mul_nonneg (sub_nonneg.mpr hu2) (sub_nonneg.mpr (hm ha hu.1 h))]
  refine hm'.trans_eq ?_
  rw [intervalIntegral.integral_add (hi.const_mul _) ((hj.sub intervalIntegrable_const).mul_const _),
    intervalIntegral.integral_const_mul, hn, intervalIntegral.integral_mul_const,
    intervalIntegral.integral_sub hj intervalIntegrable_const]
  norm_num [integral_pow]

namespace Section
variable {N k : ℕ} (S : Section N k)

def Dcoord (i : Fin N) := 1 - 3 * (∫ z, S.X z i ^ 2 ∂S.law)

theorem tilted_second {s : ℝ} (hs : 0 < s) (i : Fin N) :
    S.tilted s (fun x => x i^2) ≤ 1/3 := by
  let A := S.A.toEuclideanLin
  have he : S.tilted s (fun x => x i^2) = Endpoint.tilted A s i (fun t => t^2) := by
    rw [tilted, ite_eq_right hs.ne']
    rfl
  have hc := (Endpoint.profile_smooth A s i hs).continuous
  rw [he, Endpoint.tilted_mean A s i (by fun_prop)]
  refine le_trans (le_of_eq (Endpoint.mean_even_on (by fun_prop :
    ContinuousOn (fun t => t^2 * Endpoint.profile A s i t) (Icc (-1:ℝ) 1)) ?_))
    (profile_moment_le hc (profile_antitone A hs i) (Endpoint.profile_norm A s i hs))
  intro t _
  rw [Endpoint.profile_even A s i, neg_sq]

theorem Dcoord_nonneg (i : Fin N) : 0 ≤ S.Dcoord i := by
  have hm : S.avg (fun x => x i^2) ≤ 1/3 := by
    apply le_of_tendsto (S.tilted_limit (F := fun x => x i^2) (by fun_prop))
    filter_upwards [self_mem_nhdsWithin] with s hs using S.tilted_second hs i
  unfold Dcoord
  rw [law_integral]
  change 0 ≤ 1 - 3 * S.avg (fun x => x i^2)
  linarith

theorem integral_continuous {f : E (N-k) → ℝ} (hf : Continuous f) : Integrable f S.law :=
  (hf.continuousOn.integrableOn_compact S.compact (μ := volume)).smul_measure
    (ENNReal.inv_ne_top.mpr ((measureReal_ne_zero_iff S.compact.measure_lt_top.ne).mp S.vol_pos.ne'))

theorem X_cont : Continuous S.X := (PiLp.continuous_ofLp 2 _).comp S.continuous_embed

theorem sum_Dcoord : ∑ i, S.Dcoord i = S.D := by
  have hx := S.X_cont
  have hi (i : Fin N) : Integrable (fun z => S.X z i ^ 2) S.law :=
    S.integral_continuous (by fun_prop)
  rw [S.D_identity]
  simp only [Dcoord, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one, ← Finset.mul_sum]
  rw [← integral_finsetSum _ (fun i _ => hi i)]
  simp [dotProduct, sq]

theorem trace_U :
    (∫ z, (Tangent.U S.A (Tangent.weight (S.X z))).trace ∂S.law) =
      2/3*k + 1/3*∑ i, S.ρ i * S.Dcoord i := by
  let f (i : Fin N) (z : E (N-k)) := S.ρ i * (1 - 3 * S.X z i ^ 2)
  have hx := S.X_cont
  have hi (i : Fin N) : Integrable (f i) S.law :=
    S.integral_continuous (by unfold f; fun_prop)
  have hr (i : Fin N) : (∫ z, f i z ∂S.law) = S.ρ i * S.Dcoord i := by
    have ht : Integrable (fun z => 3 * S.X z i ^ 2) S.law := S.integral_continuous (by fun_prop)
    unfold f Dcoord
    rw [integral_const_mul, integral_sub (integrable_const _) ht, integral_const_mul]
    simp
  simp_rw [Tangent.U_trace_cube S.rows]
  change (∫ z, 2/3*(k:ℝ) + 1/3 * ∑ i, f i z ∂S.law) = _
  rw [integral_add (integrable_const _) ((integrable_finsetSum _ (fun i _ => hi i)).const_mul _),
    integral_const, integral_const_mul, integral_finsetSum _ (fun i _ => hi i)]
  simp [hr]

theorem trace_U_upper (hd : S.D < 0.4 * k) :
    (∫ z, (Tangent.U S.A (Tangent.weight (S.X z))).trace ∂S.law) ≤
      2/3*k + 0.4/3 * S.m * k := by
  have hs : ∑ i, S.ρ i * S.Dcoord i ≤ ∑ i, S.m * S.Dcoord i :=
    Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (S.ρ_le_m i) (S.Dcoord_nonneg i)
  rw [← Finset.mul_sum, S.sum_Dcoord] at hs
  rw [S.trace_U]
  linarith only [hs, mul_lt_mul_of_pos_left hd S.m_pos]

end Section
end CubeSections
