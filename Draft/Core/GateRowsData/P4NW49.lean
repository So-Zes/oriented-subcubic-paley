module

public import Draft.Core.GateStarPlanes

@[expose] public section

/-! # Mixed-radix weights for one oriented gate slot -/

namespace Seven.GateStar.P4NW49

def weights : Array Nat := #[
  0x0,
  0x2000000000000,
  0x2000000000000,
  0x2000000000000,
  0x2000000000000,
  0x2000000000000,
  0x2000000000000,
  0x1,
  0x0,
  0x2000000000001,
  0x1,
  0x2000000000000,
  0x2000000000000,
  0x0,
  0x1,
  0x2000000000000,
  0x0,
  0x2000000000000,
  0x2000000000001,
  0x0,
  0x1,
  0x1,
  0x1,
  0x2000000000000,
  0x0,
  0x2000000000001,
  0x2000000000001,
  0x1,
  0x1,
  0x2000000000001,
  0x2000000000000,
  0x0,
  0x0,
  0x1,
  0x2000000000000,
  0x1,
  0x2000000000000,
  0x2000000000001,
  0x1,
  0x1,
  0x0,
  0x2000000000001,
  0x1,
  0x2000000000001,
  0x1,
  0x2000000000001,
  0x2000000000000,
  0x1,
  0x0]

set_option maxHeartbeats 0
set_option maxRecDepth 300000

theorem correct : CorrectPlane weights 4 true 49 := by decide +kernel

end Seven.GateStar.P4NW49
