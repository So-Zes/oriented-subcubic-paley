module

public import Draft.Core.PentLimbKernel
public import Draft.Core.PentLimbDense1
public import Draft.Core.PentLimbWide7

@[expose] public section

/-! The three-site label relation for the four literal limb rows. -/

namespace Seven.ThreeLimb

theorem row28 : Words.check 28 dense28 wide28 = true := by decide +kernel

theorem row29 : Words.check 29 dense29 wide29 = true := by decide +kernel

theorem row30 : Words.check 30 dense30 wide30 = true := by decide +kernel

theorem row31 : Words.check 31 dense31 wide31 = true := by decide +kernel

end Seven.ThreeLimb
