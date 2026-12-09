module

public import Draft.Core.PentLimbKernel
public import Draft.Core.PentLimbDense5
public import Draft.Core.PentLimbWide23

@[expose] public section

/-! The three-site label relation for the four literal limb rows. -/

namespace Seven.ThreeLimb

theorem row92 : Words.check 92 dense92 wide92 = true := by decide +kernel

theorem row93 : Words.check 93 dense93 wide93 = true := by decide +kernel

theorem row94 : Words.check 94 dense94 wide94 = true := by decide +kernel

theorem row95 : Words.check 95 dense95 wide95 = true := by decide +kernel

end Seven.ThreeLimb
