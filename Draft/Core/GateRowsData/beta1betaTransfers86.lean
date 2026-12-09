module

public import Draft.Core.GateRowsData.beta1betaModesPart1
public import Draft.Core.GateTransferReceipt

@[expose] public section

/-! # Rule maps and permuted exception indices on the printed elementary gate -/

namespace Seven.GateSheet.beta1betaTransfers86

open GateBits

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def row3009_addresses : Array Nat := (wordBlock 9 60 0x3a9ecf87d3f9f8f0793d1b0da6e379c0e272399d249259349e5129954ae592d97476331a8dc723d1f9048645238bc621b0e87c4219158b44625138a42a170884c160d07 ++
      wordBlock 9 60 0x59ad16ac15bae172ba5daf17abe5fb0144a350a914aa653aa152aa55a4d289545a311a8e47a4122924f27d40964ba61329a4da713a81412010e8845225068442a18ec77 ++
      wordBlock 9 60 0x773bde0ec7a3d5ecf1793cdc2e271b91cae9753adcce774361b2da6f37dc0db6e37584c3623158cc76432594cb663359ccf68345a4d36a355acd75b2b15aae57ac162b2 ++
      wordBlock 9 60 0x17864341b0e07420110904c2a140b05c30251309c5029150ac3c1f10084442312020120a058301a0e078000202018100a0603c1206fb7e3e1f2fa80c09fafe7fc01eeed ++
      wordBlock 9 60 0x29950aa562b960b25a2d970ba5e2f980c26231990ca66339a0d26a3590468351b0dc70391d0ec783d1f0fc804d2713c8443221148c4724124944b260b45c2c188c06632 ++
      wordBlock 9 3 0x140a252).toArray

theorem row3009_length : List.length beta1betaModes.m2523.bad = 303 := by decide +kernel

theorem row3009_window0 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,3,6,5,4],[1,0,2,3,6,5,4]⟩ (stencil GateBits.models[3]! 2523).kinds (stencil GateBits.models[3]! 3009).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m2523.bad beta1betaModes.m3009.bad row3009_addresses 0 100 = true := by decide +kernel

theorem row3009_window1 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,3,6,5,4],[1,0,2,3,6,5,4]⟩ (stencil GateBits.models[3]! 2523).kinds (stencil GateBits.models[3]! 3009).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m2523.bad beta1betaModes.m3009.bad row3009_addresses 100 100 = true := by decide +kernel

theorem row3009_window2 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,3,6,5,4],[1,0,2,3,6,5,4]⟩ (stencil GateBits.models[3]! 2523).kinds (stencil GateBits.models[3]! 3009).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m2523.bad beta1betaModes.m3009.bad row3009_addresses 200 87 = true := by decide +kernel

theorem row3009_window3 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,3,6,5,4],[1,0,2,3,6,5,4]⟩ (stencil GateBits.models[3]! 2523).kinds (stencil GateBits.models[3]! 3009).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m2523.bad beta1betaModes.m3009.bad row3009_addresses 287 16 = true := by decide +kernel

theorem row3009 : Transfer.Receipt (stencil GateBits.models[3]! 2523) (stencil GateBits.models[3]! 3009)
    beta1betaModes.m2523.bad beta1betaModes.m3009.bad := by
  refine ⟨.reverse,⟨[3,2,1,0,5,4],[1,0,2,3,6,5,4],[1,0,2,3,6,5,4]⟩,row3009_addresses,by decide +kernel,by decide +kernel,Transfer.checked_windows ?_⟩
  have h := (Transfer.window_join (Transfer.window_join (Transfer.window_join row3009_window0 row3009_window1) row3009_window2) row3009_window3)
  rw [row3009_length]
  exact h

end Seven.GateSheet.beta1betaTransfers86
