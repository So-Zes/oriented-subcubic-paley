module

public import Draft.Core.PentLimbKernel
public import Draft.Core.PentLimbDense2
public import Draft.Core.PentLimbWide11

@[expose] public section

/-! The three-site label relation for the four literal limb rows. -/

namespace Seven.ThreeLimb

theorem row44 : Words.check 44 dense44 wide44 = true := by decide +kernel

theorem row45 : Words.check 45 dense45 wide45 = true := by decide +kernel

theorem row46 : Words.check 46 dense46 wide46 = true := by decide +kernel

theorem row47 : Words.check 47 dense47 wide47 = true := by decide +kernel

end Seven.ThreeLimb
