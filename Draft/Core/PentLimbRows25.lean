module

public import Draft.Core.PentLimbKernel
public import Draft.Core.PentLimbDense6
public import Draft.Core.PentLimbWide25

@[expose] public section

/-! The three-site label relation for the four literal limb rows. -/

namespace Seven.ThreeLimb

theorem row100 : Words.check 100 dense100 wide100 = true := by decide +kernel

theorem row101 : Words.check 101 dense101 wide101 = true := by decide +kernel

theorem row102 : Words.check 102 dense102 wide102 = true := by decide +kernel

theorem row103 : Words.check 103 dense103 wide103 = true := by decide +kernel

end Seven.ThreeLimb
