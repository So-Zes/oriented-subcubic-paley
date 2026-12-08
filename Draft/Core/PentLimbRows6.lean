import Draft.Core.PentLimbKernel
import Draft.Core.PentLimbDense1
import Draft.Core.PentLimbWide6

/-! The three-site label relation for the four literal limb rows. -/

namespace Seven.ThreeLimb

theorem row24 : Words.check 24 dense24 wide24 = true := by decide +kernel

theorem row25 : Words.check 25 dense25 wide25 = true := by decide +kernel

theorem row26 : Words.check 26 dense26 wide26 = true := by decide +kernel

theorem row27 : Words.check 27 dense27 wide27 = true := by decide +kernel

end Seven.ThreeLimb
