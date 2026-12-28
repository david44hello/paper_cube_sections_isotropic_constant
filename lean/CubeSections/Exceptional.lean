-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeSections.Sign
public import CubeSections.LinearIdentity
public import CubeSections.InverseWeight
@[expose] public section
noncomputable section
namespace CubeSections
open Real

namespace Section
variable {N k : ℕ} (S : Section N k)

/-- The three estimates in Lemma 5.1. The third uses the Euclidean norm
of the diagonal, equal to the Frobenius norm of its diagonal matrix. -/
theorem inverse_weight (hm : S.m < 1/2) :
    √S.M ≤ S.a * √S.δ ∧
    S.J ≤ 2 * (S.a + 1/2)^2 * S.δ ∧
    √(∑ i, S.Dcoord i^2) ≤ (1 + 2/√3) * √S.M := by
  have hh := LinearIdentity.sum_Dcoord_sq_le S hm
  exact ⟨S.sqrt_M_le hm hh, S.J_le hm hh, LinearIdentity.sqrt_sum_Dcoord_sq_le S hm⟩

/-- Lemma 5.1, explicit deviation of the inertia from the leading term. -/
theorem inertia_deviation (hBL : Published.GeometricBL) (hV : Published.Vaaler)
    (hm : S.m < 1/2) :
    |S.D - 0.4*k| ≤ 0.9*S.a^2*S.δ + 3.8*S.a*√((k:ℝ)*S.δ) :=
  S.exceptional_inertia hm (LinearIdentity.sum_Dcoord_sq_le S hm)
    (MixBounds.coarse_mixed S hm (Energy.coarse_identity S hBL hV hm.le))

/-- The explicit lower bound of Theorem 1.6 when the largest squared
normal projection m is below one half. -/
theorem exceptional_explicit (hBL : Published.GeometricBL) (hV : Published.Vaaler)
    (hm : S.m < 1/2) :
    mainConstant - (2.25 + 3.8*S.a)*S.t - 0.9*S.a^2*S.t^2 ≤ S.G / k :=
  S.exceptional_lower S.trace_bound S.volume_general (S.inertia_deviation hBL hV hm)

/-- The exceptional-weight numerical consequence of Theorem 1.6. -/
theorem exceptional_strict (hBL : Published.GeometricBL) (hV : Published.Vaaler)
    (hm : S.m ≤ 1/4) (hd : S.δ / k ≤ 2/1000000) : (k:ℝ)/500 < S.G :=
  S.sign_exceptional hm hd (S.exceptional_explicit hBL hV (by linarith))

end Section

/-- Theorem 1.6 from Corollary 1.5. Only the two-sided estimate uses that corollary. -/
theorem exceptional_of_gap (hBL : Published.GeometricBL) (hV : Published.Vaaler)
    {m₀ : ℝ} (hm₀ : m₀ < 1/2) (hg : Gap m₀) : Exceptional m₀ :=
  ⟨per_constraint_of_gap hm₀ hg, fun S hm => S.exceptional_explicit hBL hV (hm.trans_lt hm₀),
    fun S => S.exceptional_strict hBL hV⟩

end CubeSections
