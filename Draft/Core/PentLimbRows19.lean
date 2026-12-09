module

public import Draft.Core.PentLimbKernel
public import Draft.Core.PentLimbDense4
public import Draft.Core.PentLimbWide19

@[expose] public section

/-! The three-site label relation for the four literal limb rows. -/

namespace Seven.ThreeLimb

theorem row76 : Words.check 76 dense76 wide76 = true := by decide +kernel

theorem row77 : Words.check 77 dense77 wide77 = true := by decide +kernel

theorem row78 : Words.check 78 dense78 wide78 = true := by decide +kernel

theorem row79 : Words.check 79 dense79 wide79 = true := by decide +kernel

end Seven.ThreeLimb
