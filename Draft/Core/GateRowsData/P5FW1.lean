module

public import Draft.Core.GateStarPlanes

@[expose] public section

/-! # Mixed-radix weights for one oriented gate slot -/

namespace Seven.GateStar.P5FW1

def weights : Array Nat := #[
  0x1fbf76fd79f00,
  0x1d8d7eecd003e,
  0xf9f1a8c03f5e,
  0xf9f0000d1f34,
  0xd2f00bdfa376,
  0x1d8076ec02346,
  0x2f1abd7801a,
  0xf5a3d7a01a00,
  0x1f76fd7bf007d,
  0xd3eedd003e6d,
  0x1f1a0d01f5efc,
  0x1f0000d1f347c,
  0xf403dfa376e8,
  0x36ed00346ed,
  0x16ed80346ad80,
  0x1a3d7a01a007a,
  0x16fdfaf203dfb,
  0x1eedd101e6de8,
  0x1a0d00f7ebcf9,
  0x51f347cf9,
  0x3d7b356e8fa,
  0x1d7bb46e8fa80,
  0xdc03468dc037,
  0x1d7a80a203ad1,
  0x1dfaf301dfbb7,
  0xdd180e6de8f7,
  0xd0077ebcf9d1,
  0x11f347cf980,
  0x11b3c6cf9c000,
  0x1bf46e8dac06b,
  0x3468dc0376e,
  0x1ac02301ad1eb,
  0x1af380dfbf76f,
  0x118067dc8f7ee,
  0x37ebcf9d1e8,
  0x17ebcf9f1a880,
  0x13c6cf9e0000d,
  0x146e8dae02bdf,
  0x1468dd0176e80,
  0x2300af1abd7,
  0x13c05fbf76fd7,
  0x27dd8d7ee8d,
  0x7dd8d7eecd00,
  0xbcf9f1a8c03f,
  0x68f9f0000d1f,
  0xecd2f00bdfa3,
  0x8dd8076ec023,
  0x3402f1abd780,
  0x1fbf76fd79f]

set_option maxHeartbeats 0
set_option maxRecDepth 300000

theorem correct : CorrectPlane weights 5 false 1 := by decide +kernel

end Seven.GateStar.P5FW1
