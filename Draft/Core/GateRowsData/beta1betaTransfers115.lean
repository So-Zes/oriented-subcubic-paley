module

public import Draft.Core.GateRowsData.beta1betaModesPart0
public import Draft.Core.GateRowsData.beta1betaModesPart1
public import Draft.Core.GateRowsData.beta1betaModesPart3
public import Draft.Core.GateTransferReceipt

@[expose] public section

/-! # Rule maps and permuted exception indices on the printed elementary gate -/

namespace Seven.GateSheet.beta1betaTransfers115

open GateBits

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def row3404_addresses : Array Nat := (wordBlock 10 60 0x6d1b96ddb8701bf6f5be6b5b06bdb56c9b16d9c16e9ae6edb36f19d64d98651976659a66d9c679956598f61987635886298b6318e6419162592691a069da1695a66a1a96a9ab689a367dac ++
      wordBlock 10 60 0x81202806037a9e97b9f9799f67ddf5795eb7c1f27bdf17a1e77b1f37e1ed7d1e3791e1775dc77de075dd9761da789db779c8709cb725ca74dd6755d470dc6731d073dc7739cd745c4749c5 ++
      wordBlock 10 60 0x2b09a264a829ca92608e23c8d24092244952509625c8b2308a24c83214842087f2007e21c86224881f07b1f48183e1184a138220982a0d82e0c8520e842157fe067e9fb81e00815fe7f5fc ++
      wordBlock 10 60 0x330cb334c8324ca308c331ccf338c4360d6364d1368d0348d3350d535cdb314ba2ecbf2d8b72e0c0304b52ccb42f0bd2f8b9284a52989b2709e280a227ca32909d2a8b12c0b22b4ae2bcab ++
      wordBlock 10 60 0x455184651a445123e5044310e434f63e8fc42507420f73fd0543cfd40900405063e0fe40d0a3ed0b440de37cec3b4ef38cea380e1388e439ce93ace5398e8370f43d4f03c4f23ccee374c6 ++
      wordBlock 10 60 0x54151549535514b53d55529495354c4d937511334c92f515354ed424e1394f540505434e93c4f93f519314c1344a92d4b92b4b12549d28499224a520485234911646d1d4711e47d1345d14 ++
      wordBlock 10 60 0x441404c040080500003005835bd705c5765fd775e17d5e57a5ed7c5f980605845c973609745d5855b96d5795f5695c57560561575596458565589685b163599675a56a5ad5956d4851d4e ++
      wordBlock 10 60 0xdc3b11c42110450f44110c460f03e0fc400982f0d4340d8310c83309c300b02b0b82d0a0290a81a094170841f0781d0801b0702206019090230541603c100280b01c08018090340c03812 ++
      wordBlock 10 54 0x1a87a1c8751d8701dc6e1bc711cc741e0791b06b1b4591a467180681745e17c6119066188631945b1685c1344c15c581244813c4e12850154561445214c5412c3a0e438).toArray

theorem row3404_length : List.length beta1betaModes.m1836.bad = 534 := by decide +kernel

theorem row3404_window0 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩ (stencil GateBits.models[3]! 1836).kinds (stencil GateBits.models[3]! 3404).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1836.bad beta1betaModes.m3404.bad row3404_addresses 0 100 = true := by decide +kernel

theorem row3404_window1 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩ (stencil GateBits.models[3]! 1836).kinds (stencil GateBits.models[3]! 3404).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1836.bad beta1betaModes.m3404.bad row3404_addresses 100 100 = true := by decide +kernel

theorem row3404_window2 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩ (stencil GateBits.models[3]! 1836).kinds (stencil GateBits.models[3]! 3404).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1836.bad beta1betaModes.m3404.bad row3404_addresses 200 87 = true := by decide +kernel

theorem row3404_window3 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩ (stencil GateBits.models[3]! 1836).kinds (stencil GateBits.models[3]! 3404).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1836.bad beta1betaModes.m3404.bad row3404_addresses 287 70 = true := by decide +kernel

theorem row3404_window4 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩ (stencil GateBits.models[3]! 1836).kinds (stencil GateBits.models[3]! 3404).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1836.bad beta1betaModes.m3404.bad row3404_addresses 357 59 = true := by decide +kernel

theorem row3404_window5 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩ (stencil GateBits.models[3]! 1836).kinds (stencil GateBits.models[3]! 3404).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1836.bad beta1betaModes.m3404.bad row3404_addresses 416 53 = true := by decide +kernel

theorem row3404_window6 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩ (stencil GateBits.models[3]! 1836).kinds (stencil GateBits.models[3]! 3404).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1836.bad beta1betaModes.m3404.bad row3404_addresses 469 48 = true := by decide +kernel

theorem row3404_window7 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩ (stencil GateBits.models[3]! 1836).kinds (stencil GateBits.models[3]! 3404).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1836.bad beta1betaModes.m3404.bad row3404_addresses 517 17 = true := by decide +kernel

theorem row3404 : Transfer.Receipt (stencil GateBits.models[3]! 1836) (stencil GateBits.models[3]! 3404)
    beta1betaModes.m1836.bad beta1betaModes.m3404.bad := by
  refine ⟨.reverse,⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩,row3404_addresses,by decide +kernel,by decide +kernel,Transfer.checked_windows ?_⟩
  have h := (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join row3404_window0 row3404_window1) row3404_window2) row3404_window3) row3404_window4) row3404_window5) row3404_window6) row3404_window7)
  rw [row3404_length]
  exact h

def row3406_addresses : Array Nat := (wordBlock 10 60 0x789e374dd7751e4795d66b5c06fdbe6bdae6c5b26cdb0705c270dbb6f5bc721c96e9b5729b66e1cb6ddc4715b46e5c671d9a69da86859b689a06a9986919d6ad996799f695a66b19c68da9 ++
      wordBlock 10 60 0x8721b8762483a2387a118821f7adec7e5f77e200805ff7bdee7b6037d5f6815f07c9fa80a047f1fb7c5f37f9fd7d1dc739de775df785e0765cd731d1749cf741db769e6755e77a1ea7a5d8 ++
      wordBlock 10 60 0x92a539624c92e4f956459664d93a56896268fa3c8f6298be308ba278a2378ee318ae2c8ce328ea2a8e23f8d2398b6358da1a84a0685613852078220c8260a82e1685e198622183e2283610 ++
      wordBlock 10 60 0x2689b27ca227098280842248520881228882408322c8c23c8d23886244871b06d1d06e1bc791c0711f8721cc771e07c1f47a1d47b1fc801da4290e4491a4891e50946529024195e5a92654 ++
      wordBlock 10 60 0x338cf350d5348d6344d335cca310c3300c1308c7318cb320c5324b32bcb02c4b62f4b22dcb82e8bb2f0b42f8bf2e4b52a4a7290a5298a32b0ab2a0ae2a8ad248932749625c9e2849425499 ++
      wordBlock 10 60 0x45d1648528489133f4fc3a4f23f8f03d4f33d1003fd02404fb3a0e73bced3e0f7411053acee3c4fa3e5063a9074210a424ec40cf6368e0360e5364e3384e236cde398dc37ce4374d0330cd ++
      wordBlock 10 60 0x52d52545575996754d3d4f9314c9304bd44509434d5364cd345153b5053c4e13f4dd394e9404711d47d1e43520449194691b4b11143d104310b4b5234ad2449529451154612649d2a4b90e ++
      wordBlock 10 60 0x639956519663d976418a5a96b5b56c5b96f5c1715d1755d97c5f5805ed7e5c9785e57f5dd7a5cd60541615895b5715d521585795f5394f5354651d59569685254c551555a55658d4a59564 ++
      wordBlock 10 60 0xa02f0c0320b03106c1d0781f0702208c21098250802402c13030040141400c0a0480100800018110341a01c08054160640e060170240f0418c6058260d846158661d886499164d8d6258b ++
      wordBlock 10 60 0x188631a05f1745e1906b194691846a16854160591445014c4e13c5515c561485b170421344610c441144a124471304812c3f0dc350ec3e0f4360d0330e43c0e03a100410b8270b4290a82b ++
      wordBlock 10 3 0x6019867).toArray

theorem row3406_length : List.length beta1betaModes.m1812.bad = 603 := by decide +kernel

theorem row3406_window0 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 1812).kinds (stencil GateBits.models[3]! 3406).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1812.bad beta1betaModes.m3406.bad row3406_addresses 0 100 = true := by decide +kernel

theorem row3406_window1 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 1812).kinds (stencil GateBits.models[3]! 3406).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1812.bad beta1betaModes.m3406.bad row3406_addresses 100 100 = true := by decide +kernel

theorem row3406_window2 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 1812).kinds (stencil GateBits.models[3]! 3406).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1812.bad beta1betaModes.m3406.bad row3406_addresses 200 87 = true := by decide +kernel

theorem row3406_window3 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 1812).kinds (stencil GateBits.models[3]! 3406).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1812.bad beta1betaModes.m3406.bad row3406_addresses 287 70 = true := by decide +kernel

theorem row3406_window4 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 1812).kinds (stencil GateBits.models[3]! 3406).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1812.bad beta1betaModes.m3406.bad row3406_addresses 357 59 = true := by decide +kernel

theorem row3406_window5 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 1812).kinds (stencil GateBits.models[3]! 3406).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1812.bad beta1betaModes.m3406.bad row3406_addresses 416 53 = true := by decide +kernel

theorem row3406_window6 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 1812).kinds (stencil GateBits.models[3]! 3406).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1812.bad beta1betaModes.m3406.bad row3406_addresses 469 48 = true := by decide +kernel

theorem row3406_window7 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 1812).kinds (stencil GateBits.models[3]! 3406).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1812.bad beta1betaModes.m3406.bad row3406_addresses 517 44 = true := by decide +kernel

theorem row3406_window8 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 1812).kinds (stencil GateBits.models[3]! 3406).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1812.bad beta1betaModes.m3406.bad row3406_addresses 561 41 = true := by decide +kernel

theorem row3406_window9 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 1812).kinds (stencil GateBits.models[3]! 3406).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1812.bad beta1betaModes.m3406.bad row3406_addresses 602 1 = true := by decide +kernel

theorem row3406 : Transfer.Receipt (stencil GateBits.models[3]! 1812) (stencil GateBits.models[3]! 3406)
    beta1betaModes.m1812.bad beta1betaModes.m3406.bad := by
  refine ⟨.reverse,⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩,row3406_addresses,by decide +kernel,by decide +kernel,Transfer.checked_windows ?_⟩
  have h := (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join row3406_window0 row3406_window1) row3406_window2) row3406_window3) row3406_window4) row3406_window5) row3406_window6) row3406_window7) row3406_window8) row3406_window9)
  rw [row3406_length]
  exact h

theorem row3408 : Transfer.Receipt (stencil GateBits.models[3]! 1788) (stencil GateBits.models[3]! 3408)
    beta1betaModes.m1788.bad beta1betaModes.m3408.bad :=
  ⟨.reverse,⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩,(wordBlock 7 60 0x804185000993368d57ae60c56ac50a552b4e992254478fa04684e193068d9d2e48995285a3458f0e14482fe03e7af1cb86ed9dba ++
      wordBlock 7 12 0x203488c1c3c48a0e20586).toArray,
    by decide +kernel,by decide +kernel,by decide +kernel⟩

end Seven.GateSheet.beta1betaTransfers115
