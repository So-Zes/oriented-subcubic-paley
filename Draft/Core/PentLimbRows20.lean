import Draft.Core.PentLimbKernel
import Draft.Core.PentLimbDense5
import Draft.Core.PentLimbWide20

/-! The three-site label relation for the four literal limb rows. -/

namespace Seven.ThreeLimb

theorem row80 : Words.check 80 dense80 wide80 = true := by decide +kernel

theorem row81 : Words.check 81 dense81 wide81 = true := by decide +kernel

theorem row82 : Words.check 82 dense82 wide82 = true := by decide +kernel

theorem row83 : Words.check 83 dense83 wide83 = true := by decide +kernel

end Seven.ThreeLimb
