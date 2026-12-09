module

public import Draft.Core.TwoSiteCubeData

@[expose] public section

/-! A third of the reversed cube's four-mark rows. -/

namespace Seven.TwoSites

set_option maxRecDepth 15000 in
theorem cubePart0 : (cubeRows.take 165).all cubeTest = true := by decide +kernel

end Seven.TwoSites
