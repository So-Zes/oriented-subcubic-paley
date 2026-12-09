module

public import Draft.Core.PentLimbKernel
public import Draft.Core.PentLimbDense6
public import Draft.Core.PentLimbWide26

@[expose] public section

/-! The three-site label relation for the four literal limb rows. -/

namespace Seven.ThreeLimb

theorem row104 : Words.check 104 dense104 wide104 = true := by decide +kernel

theorem row105 : Words.check 105 dense105 wide105 = true := by decide +kernel

theorem row106 : Words.check 106 dense106 wide106 = true := by decide +kernel

theorem row107 : Words.check 107 dense107 wide107 = true := by decide +kernel

end Seven.ThreeLimb
