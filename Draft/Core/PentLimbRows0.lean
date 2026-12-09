module

public import Draft.Core.PentLimbKernel
public import Draft.Core.PentLimbDense0
public import Draft.Core.PentLimbWide0

@[expose] public section

/-! The three-site label relation for the four literal limb rows. -/

namespace Seven.ThreeLimb

theorem row0 : Words.check 0 dense0 wide0 = true := by decide +kernel

theorem row1 : Words.check 1 dense1 wide1 = true := by decide +kernel

theorem row2 : Words.check 2 dense2 wide2 = true := by decide +kernel

theorem row3 : Words.check 3 dense3 wide3 = true := by decide +kernel

end Seven.ThreeLimb
