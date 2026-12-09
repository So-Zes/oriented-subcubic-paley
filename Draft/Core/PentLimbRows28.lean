module

public import Draft.Core.PentLimbKernel
public import Draft.Core.PentLimbDense7
public import Draft.Core.PentLimbWide28

@[expose] public section

/-! The three-site label relation for the four literal limb rows. -/

namespace Seven.ThreeLimb

theorem row112 : Words.check 112 dense112 wide112 = true := by decide +kernel

theorem row113 : Words.check 113 dense113 wide113 = true := by decide +kernel

theorem row114 : Words.check 114 dense114 wide114 = true := by decide +kernel

theorem row115 : Words.check 115 dense115 wide115 = true := by decide +kernel

end Seven.ThreeLimb
