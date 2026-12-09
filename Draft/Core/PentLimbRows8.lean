module

public import Draft.Core.PentLimbKernel
public import Draft.Core.PentLimbDense2
public import Draft.Core.PentLimbWide8

@[expose] public section

/-! The three-site label relation for the four literal limb rows. -/

namespace Seven.ThreeLimb

theorem row32 : Words.check 32 dense32 wide32 = true := by decide +kernel

theorem row33 : Words.check 33 dense33 wide33 = true := by decide +kernel

theorem row34 : Words.check 34 dense34 wide34 = true := by decide +kernel

theorem row35 : Words.check 35 dense35 wide35 = true := by decide +kernel

end Seven.ThreeLimb
