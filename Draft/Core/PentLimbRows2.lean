module

public import Draft.Core.PentLimbKernel
public import Draft.Core.PentLimbDense0
public import Draft.Core.PentLimbWide2

@[expose] public section

/-! The three-site label relation for the four literal limb rows. -/

namespace Seven.ThreeLimb

theorem row8 : Words.check 8 dense8 wide8 = true := by decide +kernel

theorem row9 : Words.check 9 dense9 wide9 = true := by decide +kernel

theorem row10 : Words.check 10 dense10 wide10 = true := by decide +kernel

theorem row11 : Words.check 11 dense11 wide11 = true := by decide +kernel

end Seven.ThreeLimb
