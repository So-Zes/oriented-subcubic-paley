module

public import Draft.Core.PentLimbKernel
public import Draft.Core.PentLimbDense2
public import Draft.Core.PentLimbWide9

@[expose] public section

/-! The three-site label relation for the four literal limb rows. -/

namespace Seven.ThreeLimb

theorem row36 : Words.check 36 dense36 wide36 = true := by decide +kernel

theorem row37 : Words.check 37 dense37 wide37 = true := by decide +kernel

theorem row38 : Words.check 38 dense38 wide38 = true := by decide +kernel

theorem row39 : Words.check 39 dense39 wide39 = true := by decide +kernel

end Seven.ThreeLimb
