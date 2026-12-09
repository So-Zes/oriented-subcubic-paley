module

public import Draft.Core.PentLimbKernel
public import Draft.Core.PentLimbDense7
public import Draft.Core.PentLimbWide31

@[expose] public section

/-! The three-site label relation for the four literal limb rows. -/

namespace Seven.ThreeLimb

theorem row124 : Words.check 124 dense124 wide124 = true := by decide +kernel

theorem row125 : Words.check 125 dense125 wide125 = true := by decide +kernel

theorem row126 : Words.check 126 dense126 wide126 = true := by decide +kernel

theorem row127 : Words.check 127 dense127 wide127 = true := by decide +kernel

end Seven.ThreeLimb
