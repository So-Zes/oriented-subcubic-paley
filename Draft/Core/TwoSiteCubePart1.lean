module

public import Draft.Core.TwoSiteCubeData

@[expose] public section

/-! A third of the reversed cube's four-mark rows. -/

namespace Seven.TwoSites

set_option maxRecDepth 15000 in
theorem cubePart1 : ((cubeRows.drop 165).take 165).all cubeTest = true := by decide +kernel

end Seven.TwoSites
