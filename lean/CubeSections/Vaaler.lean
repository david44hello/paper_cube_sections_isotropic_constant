-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeSections.VaalerCompare
public import CubeSections.VaalerLimit
@[expose] public section
namespace CubeSections.Vaaler

/-- Vaaler's volume lower bound for all central cube sections of
positive dimension and codimension. -/
theorem lower : Published.Vaaler := by
  intro N k S
  exact volume_of_mass S (fun hs => mass_compare S hs)

end CubeSections.Vaaler
