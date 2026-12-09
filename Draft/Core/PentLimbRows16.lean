module

public import Draft.Core.PentLimbKernel
public import Draft.Core.PentLimbDense4
public import Draft.Core.PentLimbWide16

@[expose] public section

/-! The three-site label relation for the four literal limb rows. -/

namespace Seven.ThreeLimb

theorem row64 : Words.check 64 dense64 wide64 = true := by decide +kernel

theorem row65 : Words.check 65 dense65 wide65 = true := by decide +kernel

theorem row66 : Words.check 66 dense66 wide66 = true := by decide +kernel

theorem row67 : Words.check 67 dense67 wide67 = true := by decide +kernel

end Seven.ThreeLimb
