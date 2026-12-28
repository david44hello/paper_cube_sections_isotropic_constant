-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeSections.BLApprox
public import CubeSections.BLTransport
public import CubeSections.BLFatou
public import CubeSections.BLMap
public import CubeSections.BLJacobian
public import CubeSections.BLIntegral
@[expose] public section
noncomputable section
open Real MeasureTheory Set Filter
open scoped InnerProductSpace Topology
namespace CubeSections.BL

/-- The rank-one geometric Brascamp–Lieb inequality with constant one.
Transport normalized positive continuous integrable factors to Gaussians. Then
approximate each factor in L¹ and almost everywhere and apply Fatou. -/
theorem geometric : Published.GeometricBL := by
  intro d r v c hv hc hres f hf hm hi
  choose g hg hcont hint hlim hmass using fun i => approx (f i) (hf i) (hm i) (hi i)
  refine transfer v c hv hc f hf hm g hg hlim hmass ?_
  intro n
  choose T a hmono ha hder he using fun i =>
    transport (g i n) (hg i n) (hcont i n) (hint i n)
  obtain ⟨F,L,hF,hL,hjac,hn⟩ := transportMap v c hv hc hres T a hmono hder
  refine transport_bound v c (fun i => g i n) (fun i => hg i n) (fun i => hcont i n)
    T a ha he F L hF hL ?_ hn
  exact fun x => jacobian v c hv hc hres (fun i => a i ⟪v i,x⟫_ℝ)
    (fun i => ha i _) (L x) (hjac x)

end CubeSections.BL
