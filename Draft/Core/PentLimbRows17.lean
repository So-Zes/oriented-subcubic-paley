module

public import Draft.Core.PentLimbKernel
public import Draft.Core.PentLimbDense4
public import Draft.Core.PentLimbWide17

@[expose] public section

/-! The three-site label relation for the four literal limb rows. -/

namespace Seven.ThreeLimb

theorem row68 : Words.check 68 dense68 wide68 = true := by decide +kernel

theorem row69 : Words.check 69 dense69 wide69 = true := by decide +kernel

theorem row70 : Words.check 70 dense70 wide70 = true := by decide +kernel

theorem row71 : Words.check 71 dense71 wide71 = true := by decide +kernel

end Seven.ThreeLimb
