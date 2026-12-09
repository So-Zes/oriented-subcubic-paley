module

public import Draft.Core.PentLimbKernel
public import Draft.Core.PentLimbDense1
public import Draft.Core.PentLimbWide5

@[expose] public section

/-! The three-site label relation for the four literal limb rows. -/

namespace Seven.ThreeLimb

theorem row20 : Words.check 20 dense20 wide20 = true := by decide +kernel

theorem row21 : Words.check 21 dense21 wide21 = true := by decide +kernel

theorem row22 : Words.check 22 dense22 wide22 = true := by decide +kernel

theorem row23 : Words.check 23 dense23 wide23 = true := by decide +kernel

end Seven.ThreeLimb
