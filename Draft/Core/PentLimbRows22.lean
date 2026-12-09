module

public import Draft.Core.PentLimbKernel
public import Draft.Core.PentLimbDense5
public import Draft.Core.PentLimbWide22

@[expose] public section

/-! The three-site label relation for the four literal limb rows. -/

namespace Seven.ThreeLimb

theorem row88 : Words.check 88 dense88 wide88 = true := by decide +kernel

theorem row89 : Words.check 89 dense89 wide89 = true := by decide +kernel

theorem row90 : Words.check 90 dense90 wide90 = true := by decide +kernel

theorem row91 : Words.check 91 dense91 wide91 = true := by decide +kernel

end Seven.ThreeLimb
