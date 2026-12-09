module

public import Draft.Core.PentLimbKernel
public import Draft.Core.PentLimbDense3
public import Draft.Core.PentLimbWide15

@[expose] public section

/-! The three-site label relation for the four literal limb rows. -/

namespace Seven.ThreeLimb

theorem row60 : Words.check 60 dense60 wide60 = true := by decide +kernel

theorem row61 : Words.check 61 dense61 wide61 = true := by decide +kernel

theorem row62 : Words.check 62 dense62 wide62 = true := by decide +kernel

theorem row63 : Words.check 63 dense63 wide63 = true := by decide +kernel

end Seven.ThreeLimb
