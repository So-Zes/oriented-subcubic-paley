module

public import Draft.Core.GateRowsData.beta1betaModesPart2
public import Draft.Core.GateTransferReceipt

@[expose] public section

/-! # Rule maps and permuted exception indices on the printed elementary gate -/

namespace Seven.GateSheet.beta1betaTransfers103

open GateBits

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def row3187_addresses : Array Nat := (wordBlock 8 60 0xe5e3e4e6e7ece9eaebf0edeeefdfdee1e0e2dddcd3cecfd0d5d6d7d4dadbd8d9d1d2c5c2c0c1c3c4c6c7c8c9cccdcacbbabbbdb4b5bfbcb7b8beb9b6 ++
      wordBlock 8 60 0x60615c55595b5657585d5a525351544e4b4c4d4a48494f504243454640413f4744363739383d3b3334353e3c3afafbfcfdfef9f8f4f3f7f5f6f1f2e8 ++
      wordBlock 8 60 0x9a9b9ca19e9fa09895968a8b8c918d898f908e7a7b7c807983848182878885867f7d7e6b6a6c706f6e6972737471767778756d676668626364655e5f ++
      wordBlock 8 60 0x1f232122241d18191a1b1e1c161213141517100f0e0c0d1101030004050207080a090b06b2abacb3adb1aeafb0a2a3a4aaa5a9a8a6a792949993979d ++
      wordBlock 8 15 0x2d2c2e2f31303226252927282a2b20).toArray

theorem row3187_length : List.length beta1betaModes.m1081.bad = 255 := by decide +kernel

theorem row3187_window0 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 1081).kinds (stencil GateBits.models[3]! 3187).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1081.bad beta1betaModes.m3187.bad row3187_addresses 0 100 = true := by decide +kernel

theorem row3187_window1 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 1081).kinds (stencil GateBits.models[3]! 3187).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1081.bad beta1betaModes.m3187.bad row3187_addresses 100 100 = true := by decide +kernel

theorem row3187_window2 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 1081).kinds (stencil GateBits.models[3]! 3187).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1081.bad beta1betaModes.m3187.bad row3187_addresses 200 55 = true := by decide +kernel

theorem row3187 : Transfer.Receipt (stencil GateBits.models[3]! 1081) (stencil GateBits.models[3]! 3187)
    beta1betaModes.m1081.bad beta1betaModes.m3187.bad := by
  refine ⟨.reverse,⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩,row3187_addresses,by decide +kernel,by decide +kernel,Transfer.checked_windows ?_⟩
  have h := (Transfer.window_join (Transfer.window_join row3187_window0 row3187_window1) row3187_window2)
  rw [row3187_length]
  exact h

end Seven.GateSheet.beta1betaTransfers103
