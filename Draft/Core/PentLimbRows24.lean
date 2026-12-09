module

public import Draft.Core.PentLimbKernel
public import Draft.Core.PentLimbDense6
public import Draft.Core.PentLimbWide24

@[expose] public section

/-! The three-site label relation for the four literal limb rows. -/

namespace Seven.ThreeLimb

theorem row96 : Words.check 96 dense96 wide96 = true := by decide +kernel

theorem row97 : Words.check 97 dense97 wide97 = true := by decide +kernel

theorem row98 : Words.check 98 dense98 wide98 = true := by decide +kernel

theorem row99 : Words.check 99 dense99 wide99 = true := by decide +kernel

end Seven.ThreeLimb
