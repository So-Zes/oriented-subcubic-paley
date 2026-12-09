module

public import Draft.Core.PentLimbKernel
public import Draft.Core.PentLimbDense4
public import Draft.Core.PentLimbWide18

@[expose] public section

/-! The three-site label relation for the four literal limb rows. -/

namespace Seven.ThreeLimb

theorem row72 : Words.check 72 dense72 wide72 = true := by decide +kernel

theorem row73 : Words.check 73 dense73 wide73 = true := by decide +kernel

theorem row74 : Words.check 74 dense74 wide74 = true := by decide +kernel

theorem row75 : Words.check 75 dense75 wide75 = true := by decide +kernel

end Seven.ThreeLimb
