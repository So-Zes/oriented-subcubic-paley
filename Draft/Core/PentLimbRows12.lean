module

public import Draft.Core.PentLimbKernel
public import Draft.Core.PentLimbDense3
public import Draft.Core.PentLimbWide12

@[expose] public section

/-! The three-site label relation for the four literal limb rows. -/

namespace Seven.ThreeLimb

theorem row48 : Words.check 48 dense48 wide48 = true := by decide +kernel

theorem row49 : Words.check 49 dense49 wide49 = true := by decide +kernel

theorem row50 : Words.check 50 dense50 wide50 = true := by decide +kernel

theorem row51 : Words.check 51 dense51 wide51 = true := by decide +kernel

end Seven.ThreeLimb
