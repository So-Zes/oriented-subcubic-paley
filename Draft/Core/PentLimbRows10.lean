module

public import Draft.Core.PentLimbKernel
public import Draft.Core.PentLimbDense2
public import Draft.Core.PentLimbWide10

@[expose] public section

/-! The three-site label relation for the four literal limb rows. -/

namespace Seven.ThreeLimb

theorem row40 : Words.check 40 dense40 wide40 = true := by decide +kernel

theorem row41 : Words.check 41 dense41 wide41 = true := by decide +kernel

theorem row42 : Words.check 42 dense42 wide42 = true := by decide +kernel

theorem row43 : Words.check 43 dense43 wide43 = true := by decide +kernel

end Seven.ThreeLimb
