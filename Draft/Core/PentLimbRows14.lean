module

public import Draft.Core.PentLimbKernel
public import Draft.Core.PentLimbDense3
public import Draft.Core.PentLimbWide14

@[expose] public section

/-! The three-site label relation for the four literal limb rows. -/

namespace Seven.ThreeLimb

theorem row56 : Words.check 56 dense56 wide56 = true := by decide +kernel

theorem row57 : Words.check 57 dense57 wide57 = true := by decide +kernel

theorem row58 : Words.check 58 dense58 wide58 = true := by decide +kernel

theorem row59 : Words.check 59 dense59 wide59 = true := by decide +kernel

end Seven.ThreeLimb
