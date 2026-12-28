-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeSections.Geometry
public import CubeSections.HeatIntegral
public import CubeSections.HeatSlope
@[expose] public section
noncomputable section
namespace CubeSections
open Filter Set MeasureTheory Real
open scoped Topology

def slopeWeight (g : ℝ → ℝ) (u : ℝ) := -(u * deriv g u)
def edge (g : ℝ → ℝ) := -deriv g 1

lemma slope_integral {g : ℝ → ℝ} (hc : ContDiff ℝ 1 g)
    (hn : (∫ u in (0:ℝ)..1, g u) = 1) :
    (∫ u in (0:ℝ)..1, slopeWeight g u) = 1 - g 1 := by
  have hp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (a := (0:ℝ)) (b := 1)
    continuous_id.continuousOn hc.continuous.continuousOn
    (fun x _ => hasDerivAt_id x) (fun x _ => (hc.differentiable one_ne_zero x).hasDerivAt)
    (continuous_const.intervalIntegrable _ _) ((hc.continuous_deriv le_rfl).intervalIntegrable _ _)
  simp only [id_eq, one_mul, zero_mul, sub_zero, hn] at hp
  unfold slopeWeight
  rw [intervalIntegral.integral_neg, hp]
  ring

lemma slope_weight_cont {g : ℝ → ℝ} (hc : ContDiff ℝ 1 g) : Continuous (slopeWeight g) :=
  (continuous_id.mul (hc.continuous_deriv le_rfl)).neg

lemma slope_weight_le {g : ℝ → ℝ} {q : ℝ}
    (hs : ∀ u ∈ Ioc (0:ℝ) 1, -deriv g u / u ≤ edge g * exp ((1-u^2)*q/2))
    (u : ℝ) (hu : u ∈ Icc (0:ℝ) 1) :
    slopeWeight g u ≤ edge g * u^2 * exp ((1-u^2)*q/2) := by
  rcases hu.1.eq_or_lt with h|h
  · simp [← h, slopeWeight]
  have h₁ := (div_le_iff₀ h).mp (hs u ⟨h, hu.2⟩)
  unfold slopeWeight
  linarith only [mul_le_mul_of_nonneg_left h₁ h.le]

/-- These are the differential and endpoint conditions on the actual coordinate profiles
still needed to apply the one-dimensional slope estimates at positive time. -/
structure Profiles {N k : ℕ} (S : Section N k) (s J : ℝ) (g : Fin N → ℝ → ℝ) : Prop where
  smooth : ∀ i, ContDiff ℝ 1 (g i)
  norm : ∀ i, (∫ u in (0:ℝ)..1, g i u) = 1
  pos : ∀ i, 0 ≤ g i 1
  bounds : ∀ i, 0 ≤ edge (g i) ∧ edge (g i) ≤ S.ρ i / s
  sum_edge : ∑ i, edge (g i) = J
  sum_deficit : ∑ i, (1 - g i 1) = k - s * J
  slope : ∀ i, ∀ u ∈ Ioc (0:ℝ) 1, -deriv (g i) u / u ≤
    edge (g i) * exp ((1-u^2)*(S.ρ i / s)/2)

namespace Profiles
variable {N k : ℕ} {S : Section N k} {s J : ℝ} {g : Fin N → ℝ → ℝ}
variable (h : Profiles S s J g)
include h

lemma nonneg : 0 ≤ J := h.sum_edge ▸ Finset.sum_nonneg (s := Finset.univ)
  (fun i _ => (h.bounds i).1)

lemma deficit (i : Fin N) :
    (1 - g i 1) - edge (g i)/3 ≤ (9/64)*(S.ρ i/s)^2 := by
  have hi := slope_integral (h.smooth i) (h.norm i)
  rw [← hi]
  exact HeatSlope.general_bound _ _ _ (h.bounds i).1 (h.bounds i).2
    (slope_weight_cont (h.smooth i)).continuousOn (slope_weight_le (h.slope i))
    (by rw [hi]; exact sub_le_self _ (h.pos i))

lemma heat_min (hs : 0 < s) :
    -min (3 * (k:ℝ)) (27 * S.δ / (64 * s ^ 2)) ≤ J - k / (s + 1 / 3) := by
  apply neg_le.mpr
  refine le_min (neg_le.mp (HeatIntegral.heat_floor S.k_pos.le hs h.nonneg)) (neg_le.mp ?_)
  have hz := Finset.sum_le_sum (s := Finset.univ) (fun i _ => h.deficit i)
  simp only [Finset.sum_sub_distrib, ← Finset.sum_div, h.sum_deficit, h.sum_edge,
    div_pow, ← Finset.mul_sum] at hz
  change (k:ℝ) - s * J - J / 3 ≤ 9 / 64 * (S.δ / s^2) at hz
  have he : (9 / 64) * (S.δ / s^2) ≤ (27 * S.δ / (64 * s^2)) * (s + 1 / 3) := by
    have hp := S.δ_pos
    field_simp
    nlinarith
  rw [le_sub_comm, sub_neg_eq_add, div_le_iff₀ (by positivity)]
  linarith only [he, hz]

end Profiles

theorem lower_volume_of_profiles {N k : ℕ} (S : Section N k) (H J : ℝ → ℝ)
    (g : ℝ → Fin N → ℝ → ℝ) (h₀ : ContinuousWithinAt H (Ici 0) 0)
    (he : H 0 = S.logVol - k * log (6/π))
    (hd : ∀ s : ℝ, 0 < s → HasDerivAt H (k / (s + 1 / 3) - J s) s)
    (htop : Tendsto H atTop (𝓝 0))
    (hp : ∀ s : ℝ, 0 < s → Profiles S s (J s) (g s)) :
    -(9/4) * √((k:ℝ)*S.δ) ≤ S.logVol - k*log (6/π) := by
  rw [← he]
  exact HeatIntegral.heat_lower_general_of_deriv S.k_pos.le S.δ_pos.le h₀ hd htop
    (fun s hs => (hp s hs).heat_min hs)

end CubeSections
