-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeSections.Exceptional
public import CubeSections.InertiaExpansion
public import CubeSections.Determinant
public import CubeSections.LocalCLT
public import CubeSections.LocalDensity
public import CubeSections.TiltSlice

@[expose] public section
noncomputable section
namespace CubeSections

/-- Theorem 1.7 reduced to the two uniform field estimates. The repeated
coordinate blocks, slicing and density convergence apply at every positive time. -/
theorem marginal_of_tests {m₀ Co Ce : ℝ}
    (hCo : 0 ≤ Co) (hCe : 0 ≤ Ce)
    (ho : Primitives.OddEstimate m₀ Co) (he : Primitives.EvenEstimate m₀ Ce) : Marginal m₀ :=
  Tilt.marginal_of_slicing ⟨Co+2*Ce, by positivity, Primitives.zero_estimate ho he⟩
    LocalCLT.ha LocalCLT.hd LocalCLT.hclt (TiltSlice.hslice
      (fun _ hs _ hq => LocalDensity.continuous_d hs hq)
      (fun _ hs _ hq => LocalDensity.scalarDensity hs hq))

end CubeSections
