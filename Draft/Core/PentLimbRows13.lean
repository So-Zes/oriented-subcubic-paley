module

public import Draft.Core.PentLimbKernel
public import Draft.Core.PentLimbDense3
public import Draft.Core.PentLimbWide13

@[expose] public section

/-! The three-site label relation for the four literal limb rows. -/

namespace Seven.ThreeLimb

theorem row52 : Words.check 52 dense52 wide52 = true := by decide +kernel

theorem row53 : Words.check 53 dense53 wide53 = true := by decide +kernel

theorem row54 : Words.check 54 dense54 wide54 = true := by decide +kernel

theorem row55 : Words.check 55 dense55 wide55 = true := by decide +kernel

end Seven.ThreeLimb
