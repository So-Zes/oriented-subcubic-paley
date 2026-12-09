module

public import Draft.Core.PentLimbKernel
public import Draft.Core.PentLimbDense7
public import Draft.Core.PentLimbWide30

@[expose] public section

/-! The three-site label relation for the four literal limb rows. -/

namespace Seven.ThreeLimb

theorem row120 : Words.check 120 dense120 wide120 = true := by decide +kernel

theorem row121 : Words.check 121 dense121 wide121 = true := by decide +kernel

theorem row122 : Words.check 122 dense122 wide122 = true := by decide +kernel

theorem row123 : Words.check 123 dense123 wide123 = true := by decide +kernel

end Seven.ThreeLimb
