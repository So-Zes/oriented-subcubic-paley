module

public import Draft.Core.PentLimbKernel
public import Draft.Core.PentLimbDense7
public import Draft.Core.PentLimbWide29

@[expose] public section

/-! The three-site label relation for the four literal limb rows. -/

namespace Seven.ThreeLimb

theorem row116 : Words.check 116 dense116 wide116 = true := by decide +kernel

theorem row117 : Words.check 117 dense117 wide117 = true := by decide +kernel

theorem row118 : Words.check 118 dense118 wide118 = true := by decide +kernel

theorem row119 : Words.check 119 dense119 wide119 = true := by decide +kernel

end Seven.ThreeLimb
