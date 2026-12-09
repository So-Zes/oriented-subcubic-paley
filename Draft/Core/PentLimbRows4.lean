module

public import Draft.Core.PentLimbKernel
public import Draft.Core.PentLimbDense1
public import Draft.Core.PentLimbWide4

@[expose] public section

/-! The three-site label relation for the four literal limb rows. -/

namespace Seven.ThreeLimb

theorem row16 : Words.check 16 dense16 wide16 = true := by decide +kernel

theorem row17 : Words.check 17 dense17 wide17 = true := by decide +kernel

theorem row18 : Words.check 18 dense18 wide18 = true := by decide +kernel

theorem row19 : Words.check 19 dense19 wide19 = true := by decide +kernel

end Seven.ThreeLimb
