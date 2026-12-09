module

public import Draft.Core.PentLimbKernel
public import Draft.Core.PentLimbDense6
public import Draft.Core.PentLimbWide27

@[expose] public section

/-! The three-site label relation for the four literal limb rows. -/

namespace Seven.ThreeLimb

theorem row108 : Words.check 108 dense108 wide108 = true := by decide +kernel

theorem row109 : Words.check 109 dense109 wide109 = true := by decide +kernel

theorem row110 : Words.check 110 dense110 wide110 = true := by decide +kernel

theorem row111 : Words.check 111 dense111 wide111 = true := by decide +kernel

end Seven.ThreeLimb
