module

public import Draft.Core.PentLimbKernel
public import Draft.Core.PentLimbDense5
public import Draft.Core.PentLimbWide21

@[expose] public section

/-! The three-site label relation for the four literal limb rows. -/

namespace Seven.ThreeLimb

theorem row84 : Words.check 84 dense84 wide84 = true := by decide +kernel

theorem row85 : Words.check 85 dense85 wide85 = true := by decide +kernel

theorem row86 : Words.check 86 dense86 wide86 = true := by decide +kernel

theorem row87 : Words.check 87 dense87 wide87 = true := by decide +kernel

end Seven.ThreeLimb
