module

public import Draft.Core.PentLimbKernel
public import Draft.Core.PentLimbDense0
public import Draft.Core.PentLimbWide3

@[expose] public section

/-! The three-site label relation for the four literal limb rows. -/

namespace Seven.ThreeLimb

theorem row12 : Words.check 12 dense12 wide12 = true := by decide +kernel

theorem row13 : Words.check 13 dense13 wide13 = true := by decide +kernel

theorem row14 : Words.check 14 dense14 wide14 = true := by decide +kernel

theorem row15 : Words.check 15 dense15 wide15 = true := by decide +kernel

end Seven.ThreeLimb
