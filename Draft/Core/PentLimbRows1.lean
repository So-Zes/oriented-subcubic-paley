import Draft.Core.PentLimbKernel
import Draft.Core.PentLimbDense0
import Draft.Core.PentLimbWide1

/-! The three-site label relation for the four literal limb rows. -/

namespace Seven.ThreeLimb

theorem row4 : Words.check 4 dense4 wide4 = true := by decide +kernel

theorem row5 : Words.check 5 dense5 wide5 = true := by decide +kernel

theorem row6 : Words.check 6 dense6 wide6 = true := by decide +kernel

theorem row7 : Words.check 7 dense7 wide7 = true := by decide +kernel

end Seven.ThreeLimb
