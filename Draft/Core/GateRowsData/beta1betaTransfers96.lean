module

public import Draft.Core.GateRowsData.beta1betaModesPart0
public import Draft.Core.GateRowsData.beta1betaModesPart2
public import Draft.Core.GateRowsData.beta1betaModesPart3
public import Draft.Core.GateTransferReceipt

@[expose] public section

/-! # Rule maps and permuted exception indices on the printed elementary gate -/

namespace Seven.GateSheet.beta1betaTransfers96

open GateBits

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def row3042_addresses : Array Nat := (wordBlock 10 60 0xc6b0ec6f1cc8719c6316c5f20c7b1fc3713c3f0cc5315c2f0ac0af7bf2fdbfafbc2307c26f9beaf8c1706c12f5bff00c06f6bd303b96e6ba2e2b8eeebaeecbc6e9bbeeabcaf0bcee4b9eed ++
      wordBlock 10 60 0xd4b5cd775ed675ad4351d6356d5f4ed334fce339cf33dd2f43d1341d1746d1f48d274ad0b3bcdb3fd0337cfb35ceb28c9b2dccb31ccf34c8b30cbb2fc9f2bcb329cab24c9723c4311c7712 ++
      wordBlock 10 60 0x60157561686054f5b5835994451d404ed374f945521324d14a4cd354f13f4f5414d9385194b5254c4e53a50943daf70d7f71db36ddbb6ad9365da369d8f6fd9b67d8362d8754d574dd4f5b ++
      wordBlock 10 60 0x6b9af63db16158d6498a6c1996c990651715c9515497453582585675a55c5755b58953569635916b5a96c57d60579655d5765e177565735516f5c16e5e57a5f17b53950611555597e5f57f ++
      wordBlock 10 60 0x745d5751d675dda709c170dbd74ddb775c6771be6fd866e9a06edbc6599865db86d9b764d876219d6798968da4695a667da16719a66da269d8e6e595645b46d5b362d8c6a5a86adaa6b1ad ++
      wordBlock 10 60 0x83a0f7ce13851e278e067b1ee82a0b832157ade47d9f57ddf884211849e77a1e97f9ff806007b5df7edfa7f1fd78202799e1811f280df4715ca721c9749cb731cf735ce71dc0761d9711d0 ++
      wordBlock 10 60 0x93e509463d9524c8ee3c8fa3f95a419165595e1986a1b8ba2f85a308ca338d2358da1888a2389e298922c8721d87e1e8c6178b6288aa25882268862b815de7e5e581e08825ea7bdf17c20d ++
      wordBlock 10 60 0x9ee81a0284a0e7d9fa779da789e67c96e5d9925e97e5c9b26d9826e996669ce729d2759aa6b99e589be599c2719865a9a26998a6392e3a94a53902378e23990a439124691e489264a9364e ++
      wordBlock 10 60 0xafac3ae2bbaf2b9ac2b5adaaeabeb3ad2a9adeadac6acaaaabacaa1a56a4a7a9da72a5a9a98a66a7aa29aa6ea2a8e97a5296a7ea0a2a89a2e93a4a85a368ea4291a3e86a3287a22829ea7f ++
      wordBlock 10 60 0x581906821080230441209c260500307002088090340504c150100703c1eb5ed6b76dcb66dab7adfb82e1b3ad2b4ed5b52cfb6ecdb62d0b46cab0ac1b02c5b12c6b1ecbb32c8b26bfaeabd ++
      wordBlock 10 60 0x148530bc51140310c8330e43a0f83f104400ec3c0d8350dc3010c4213c4c138381144411c460f4481244b1282e1342d0d006028290a80e04024094080042802c0c0ac2c074170601f06c00 ++
      wordBlock 10 60 0x28ca426c8b2a08120079294a6264942308e1f08d1f47e29ca2284982687b258741cc5a1645c16c541b06b1b4581745e15c551586f1c0711c86e1a0691d47619063198651a8671805f18861 ++
      wordBlock 10 60 0x2d8b02c4c02fcc1308b92e8b22dcb82b0ae2b4b32f4be2bcbc320c7328c92ecab330cb334c430cc5318a92a8832549724c9023c91248842148821887228891e89c2749e2809f1fc821dc78 ++
      wordBlock 10 60 0x4c50843105435204190739ce83a8eb3a4ec3c0ed3bcee3c8f33e0f435cf1370ce3e4fa3ecfc3f4d6390de37ccf340e5398e1380e3344f7354f6360d9348da374db3d4e234cd43fcfe2d0b5 ++
      wordBlock 10 42 0x4850b4391c475004052348927495264a1294a92e4ad2c4b5124bd1444d1545917409114691b43d104791f40d09429304611949104).toArray

theorem row3042_length : List.length beta1betaModes.m2530.bad = 882 := by decide +kernel

theorem row3042_window0 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 2530).kinds (stencil GateBits.models[3]! 3042).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m2530.bad beta1betaModes.m3042.bad row3042_addresses 0 100 = true := by decide +kernel

theorem row3042_window1 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 2530).kinds (stencil GateBits.models[3]! 3042).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m2530.bad beta1betaModes.m3042.bad row3042_addresses 100 100 = true := by decide +kernel

theorem row3042_window2 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 2530).kinds (stencil GateBits.models[3]! 3042).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m2530.bad beta1betaModes.m3042.bad row3042_addresses 200 87 = true := by decide +kernel

theorem row3042_window3 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 2530).kinds (stencil GateBits.models[3]! 3042).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m2530.bad beta1betaModes.m3042.bad row3042_addresses 287 70 = true := by decide +kernel

theorem row3042_window4 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 2530).kinds (stencil GateBits.models[3]! 3042).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m2530.bad beta1betaModes.m3042.bad row3042_addresses 357 59 = true := by decide +kernel

theorem row3042_window5 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 2530).kinds (stencil GateBits.models[3]! 3042).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m2530.bad beta1betaModes.m3042.bad row3042_addresses 416 53 = true := by decide +kernel

theorem row3042_window6 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 2530).kinds (stencil GateBits.models[3]! 3042).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m2530.bad beta1betaModes.m3042.bad row3042_addresses 469 48 = true := by decide +kernel

theorem row3042_window7 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 2530).kinds (stencil GateBits.models[3]! 3042).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m2530.bad beta1betaModes.m3042.bad row3042_addresses 517 44 = true := by decide +kernel

theorem row3042_window8 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 2530).kinds (stencil GateBits.models[3]! 3042).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m2530.bad beta1betaModes.m3042.bad row3042_addresses 561 41 = true := by decide +kernel

theorem row3042_window9 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 2530).kinds (stencil GateBits.models[3]! 3042).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m2530.bad beta1betaModes.m3042.bad row3042_addresses 602 39 = true := by decide +kernel

theorem row3042_window10 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 2530).kinds (stencil GateBits.models[3]! 3042).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m2530.bad beta1betaModes.m3042.bad row3042_addresses 641 36 = true := by decide +kernel

theorem row3042_window11 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 2530).kinds (stencil GateBits.models[3]! 3042).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m2530.bad beta1betaModes.m3042.bad row3042_addresses 677 35 = true := by decide +kernel

theorem row3042_window12 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 2530).kinds (stencil GateBits.models[3]! 3042).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m2530.bad beta1betaModes.m3042.bad row3042_addresses 712 33 = true := by decide +kernel

theorem row3042_window13 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 2530).kinds (stencil GateBits.models[3]! 3042).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m2530.bad beta1betaModes.m3042.bad row3042_addresses 745 32 = true := by decide +kernel

theorem row3042_window14 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 2530).kinds (stencil GateBits.models[3]! 3042).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m2530.bad beta1betaModes.m3042.bad row3042_addresses 777 30 = true := by decide +kernel

theorem row3042_window15 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 2530).kinds (stencil GateBits.models[3]! 3042).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m2530.bad beta1betaModes.m3042.bad row3042_addresses 807 29 = true := by decide +kernel

theorem row3042_window16 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 2530).kinds (stencil GateBits.models[3]! 3042).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m2530.bad beta1betaModes.m3042.bad row3042_addresses 836 28 = true := by decide +kernel

theorem row3042_window17 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 2530).kinds (stencil GateBits.models[3]! 3042).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m2530.bad beta1betaModes.m3042.bad row3042_addresses 864 18 = true := by decide +kernel

theorem row3042 : Transfer.Receipt (stencil GateBits.models[3]! 2530) (stencil GateBits.models[3]! 3042)
    beta1betaModes.m2530.bad beta1betaModes.m3042.bad := by
  refine ⟨.reverse,⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩,row3042_addresses,by decide +kernel,by decide +kernel,Transfer.checked_windows ?_⟩
  have h := (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join row3042_window0 row3042_window1) row3042_window2) row3042_window3) row3042_window4) row3042_window5) row3042_window6) row3042_window7) row3042_window8) row3042_window9) row3042_window10) row3042_window11) row3042_window12) row3042_window13) row3042_window14) row3042_window15) row3042_window16) row3042_window17)
  rw [row3042_length]
  exact h

def row3163_addresses : Array Nat := (wordBlock 9 60 0x964be552b8ec723d1f8cc62351b90c82150b8643621118943a2f1687c4e291582c120f0680c02050384425f4fb7ebf1eef67cbe1fcff763b5e6f4783c5eaf277bb9d6ea ++
      wordBlock 9 60 0x3a1acd86d2f990ca6931988bc6633984d46830148b0592b974aa512d16cb8542b14c9c4f2812c984d984c665339bcd671399ecd26d3a9dcf24f289148e4925934ba5b29 ++
      wordBlock 9 60 0x52a9944a755a8d50a955269369d4e2793ea1502592e994c23d229249a512a8c46a39208b4321d1089452090685421e900753d9f0f2763e9f8fe773c204e272371c0de73 ++
      wordBlock 9 60 0x6eb79bee070b89c6e5723a5d0ce67b41a2d369351aad96d35db0db6b3158cc465b2192c7653319ac1612d96eb85caed74bd5e3017ebe61ac162af56ac958ae5aacd68a4 ++
      wordBlock 9 60 0x1c8d47c3f1b0dc6031190b85e21150ac4e201488c502412898442c16848321a0986c3c150b0602e1f0a0703a07040341c01010000c0c018101e09080440a0a05b99cedc ++
      wordBlock 9 18 0x924a241188e452210c8441200cc763c1a0f47438).toArray

theorem row3163_length : List.length beta1betaModes.m1083.bad = 318 := by decide +kernel

theorem row3163_window0 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 1083).kinds (stencil GateBits.models[3]! 3163).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1083.bad beta1betaModes.m3163.bad row3163_addresses 0 100 = true := by decide +kernel

theorem row3163_window1 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 1083).kinds (stencil GateBits.models[3]! 3163).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1083.bad beta1betaModes.m3163.bad row3163_addresses 100 100 = true := by decide +kernel

theorem row3163_window2 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 1083).kinds (stencil GateBits.models[3]! 3163).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1083.bad beta1betaModes.m3163.bad row3163_addresses 200 87 = true := by decide +kernel

theorem row3163_window3 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 1083).kinds (stencil GateBits.models[3]! 3163).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1083.bad beta1betaModes.m3163.bad row3163_addresses 287 31 = true := by decide +kernel

theorem row3163 : Transfer.Receipt (stencil GateBits.models[3]! 1083) (stencil GateBits.models[3]! 3163)
    beta1betaModes.m1083.bad beta1betaModes.m3163.bad := by
  refine ⟨.reverse,⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩,row3163_addresses,by decide +kernel,by decide +kernel,Transfer.checked_windows ?_⟩
  have h := (Transfer.window_join (Transfer.window_join (Transfer.window_join row3163_window0 row3163_window1) row3163_window2) row3163_window3)
  rw [row3163_length]
  exact h

end Seven.GateSheet.beta1betaTransfers96
