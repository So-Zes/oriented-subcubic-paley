module

public import Draft.Core.GateRowsData.beta1betaModesPart0
public import Draft.Core.GateRowsData.beta1betaModesPart1
public import Draft.Core.GateRowsData.beta1betaModesPart2
public import Draft.Core.GateRowsData.beta1betaModesPart3
public import Draft.Core.GateTransferReceipt

@[expose] public section

/-! # Rule maps and permuted exception indices on the printed elementary gate -/

namespace Seven.GateSheet.beta1betaTransfers165

open GateBits

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def row4752_addresses : Array Nat := (wordBlock 10 60 0x6edbc6d5c8739b66ddad6b9af65d996699b679a5699a76a1a96a9ab6b1a3691b06cd9f6c598681a1689b26d19c675956598d6058263d8e6198861d9061183625806158a62d8c6459264d94 ++
      wordBlock 10 60 0x841f78160a82df5771e37a5e87c1d5759de77de0775f175dd8785ec7a9eb765e27b5ee769e5799e7791ef76dd073dca72dc96e1c4715c3731d174dc7719cd749d46f5be6fdc0705c26e5ba ++
      wordBlock 10 60 0x8d2338d6419262d8ba138521c86a1d86e298562488e228ae1685e2c84a188962a89e26866208861e87e28845f88060280e047edfc7f5fe7fe00819f97e9f28320d839f381e088260f7d1f6 ++
      wordBlock 10 60 0x23c821e08520c862108c240791e87b1846018c661a0671a46e194641a86b1d0751d8731886d1b0701bc711c8778e64290e4492a3a92e4591a2f8c2378e23b8fa3c8f6478fe318da4092232 ++
      wordBlock 10 60 0x29ca82a4ad2ccb42d4b62c0b72e0b92c4b2308a230ca62bcba278ab2a8ae28cac2f4be2ecbc27ca0284a421c912589726c9c274982649a250951f0802048d24c922248a2208e1f87f1f48b ++
      wordBlock 10 60 0x370f63dcf5380ec3b4eb3b8d63bcf835ce83a4e3390ea384e2394e639cf93e8db374f0378f33d0f13c8fb368d9360df350d3328cd31cce348cf320d0310cc32cd1354c5324c62fcc0304a5 ++
      wordBlock 10 60 0x4e1394f1354c12d4b92c4bd334c9264a1274a52a4ad3149125489234812143918459174651c43d124751e44d1f441144691b4451541d0b3f0ff3f50040d044310d3f908405024150942906 ++
      wordBlock 10 60 0x5dd705c57f5bd63591605b56c5956a5ad6659d685a5625856e57d5e54958555565515754d595715a56d5d5294c51546521495094750d4453d515414e5354b4ed3a4fd3e505404f5344dd36 ++
      wordBlock 10 60 0xb02f0b82d0741c0842008c2207c150581b0781805c190682b090290a8280942609c10044120501303c0c0340e0280b0240401c080000501801008035e97c5f57b5f9725cd785e5745d576 ++
      wordBlock 10 48 0x1244a12c4d1385013c511485b1785c1744c17c531505916855158571603d1083a0dc340d4360ec380e44710c45110460c8330f0481003e0fc410c031).toArray

theorem row4752_length : List.length beta1betaModes.m3080.bad = 588 := by decide +kernel

theorem row4752_window0 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩ (stencil GateBits.models[3]! 3080).kinds (stencil GateBits.models[3]! 4752).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m3080.bad beta1betaModes.m4752.bad row4752_addresses 0 100 = true := by decide +kernel

theorem row4752_window1 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩ (stencil GateBits.models[3]! 3080).kinds (stencil GateBits.models[3]! 4752).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m3080.bad beta1betaModes.m4752.bad row4752_addresses 100 100 = true := by decide +kernel

theorem row4752_window2 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩ (stencil GateBits.models[3]! 3080).kinds (stencil GateBits.models[3]! 4752).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m3080.bad beta1betaModes.m4752.bad row4752_addresses 200 87 = true := by decide +kernel

theorem row4752_window3 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩ (stencil GateBits.models[3]! 3080).kinds (stencil GateBits.models[3]! 4752).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m3080.bad beta1betaModes.m4752.bad row4752_addresses 287 70 = true := by decide +kernel

theorem row4752_window4 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩ (stencil GateBits.models[3]! 3080).kinds (stencil GateBits.models[3]! 4752).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m3080.bad beta1betaModes.m4752.bad row4752_addresses 357 59 = true := by decide +kernel

theorem row4752_window5 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩ (stencil GateBits.models[3]! 3080).kinds (stencil GateBits.models[3]! 4752).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m3080.bad beta1betaModes.m4752.bad row4752_addresses 416 53 = true := by decide +kernel

theorem row4752_window6 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩ (stencil GateBits.models[3]! 3080).kinds (stencil GateBits.models[3]! 4752).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m3080.bad beta1betaModes.m4752.bad row4752_addresses 469 48 = true := by decide +kernel

theorem row4752_window7 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩ (stencil GateBits.models[3]! 3080).kinds (stencil GateBits.models[3]! 4752).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m3080.bad beta1betaModes.m4752.bad row4752_addresses 517 44 = true := by decide +kernel

theorem row4752_window8 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩ (stencil GateBits.models[3]! 3080).kinds (stencil GateBits.models[3]! 4752).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m3080.bad beta1betaModes.m4752.bad row4752_addresses 561 27 = true := by decide +kernel

theorem row4752 : Transfer.Receipt (stencil GateBits.models[3]! 3080) (stencil GateBits.models[3]! 4752)
    beta1betaModes.m3080.bad beta1betaModes.m4752.bad := by
  refine ⟨.reverse,⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩,row4752_addresses,by decide +kernel,by decide +kernel,Transfer.checked_windows ?_⟩
  have h := (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join row4752_window0 row4752_window1) row4752_window2) row4752_window3) row4752_window4) row4752_window5) row4752_window6) row4752_window7) row4752_window8)
  rw [row4752_length]
  exact h

theorem row4864 : Transfer.Receipt (stencil GateBits.models[3]! 1650) (stencil GateBits.models[3]! 4864)
    beta1betaModes.m1650.bad beta1betaModes.m4864.bad :=
  ⟨.reverse,⟨[3,2,1,0,5,4],[1,0,3,2,5,4],[1,0,3,2,5,4]⟩,(wordBlock 4 12 0xa9b864571302).toArray,
    by decide +kernel,by decide +kernel,by decide +kernel⟩

def row4870_addresses : Array Nat := (wordBlock 8 60 0x797a7c7b7f7273706b6d6c6e6f7678777174756968656467666a626159585a5b56575f5e60635c5d52514a494b4c4d48505355544e4f424344454647 ++
      wordBlock 8 60 0x3335362f2c2d2e232726292825242b2a22211c1e1d201f1b18191a0f1514131210111617060c0b0a0907080d0e000102030405838480818285867d7e ++
      wordBlock 8 15 0x3b3c3d3e3f40413738393a30313234).toArray

theorem row4870_length : List.length beta1betaModes.m1656.bad = 135 := by decide +kernel

theorem row4870_window0 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,5,4],[1,0,3,2,5,4]⟩ (stencil GateBits.models[3]! 1656).kinds (stencil GateBits.models[3]! 4870).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1656.bad beta1betaModes.m4870.bad row4870_addresses 0 100 = true := by decide +kernel

theorem row4870_window1 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,5,4],[1,0,3,2,5,4]⟩ (stencil GateBits.models[3]! 1656).kinds (stencil GateBits.models[3]! 4870).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1656.bad beta1betaModes.m4870.bad row4870_addresses 100 35 = true := by decide +kernel

theorem row4870 : Transfer.Receipt (stencil GateBits.models[3]! 1656) (stencil GateBits.models[3]! 4870)
    beta1betaModes.m1656.bad beta1betaModes.m4870.bad := by
  refine ⟨.reverse,⟨[3,2,1,0,5,4],[1,0,3,2,5,4],[1,0,3,2,5,4]⟩,row4870_addresses,by decide +kernel,by decide +kernel,Transfer.checked_windows ?_⟩
  have h := (Transfer.window_join row4870_window0 row4870_window1)
  rw [row4870_length]
  exact h

theorem row4872 : Transfer.Receipt (stencil GateBits.models[3]! 1632) (stencil GateBits.models[3]! 4872)
    beta1betaModes.m1632.bad beta1betaModes.m4872.bad :=
  ⟨.reverse,⟨[3,2,1,0,5,4],[1,0,2,3,5,4],[1,0,2,3,5,4]⟩,(wordBlock 7 60 0x912684a973274d9ef5f3f810614787122c66ad1cba78edbb670b94ad54ad63164cd7b0448d0213c7d2a64ea12152c5cc19346ce1d ++
      wordBlock 7 30 0x9941c3c811242858c1a1c409040c2050c000d1a54ea55ad5ec59).toArray,
    by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem row4888 : Transfer.Receipt (stencil GateBits.models[3]! 1648) (stencil GateBits.models[3]! 4888)
    beta1betaModes.m1648.bad beta1betaModes.m4888.bad :=
  ⟨.reverse,⟨[3,2,1,0,5,4],[1,0,3,2,5,4],[1,0,3,2,5,4]⟩,(wordBlock 6 60 0x8e28607de75c6d76196965544d24503ce34b3092800420c41461c8efae36df4d79cefc2ec6dca99e8aabb26925).toArray,
    by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem row4890 : Transfer.Receipt (stencil GateBits.models[3]! 1624) (stencil GateBits.models[3]! 4890)
    beta1betaModes.m1624.bad beta1betaModes.m4890.bad :=
  ⟨.reverse,⟨[3,2,1,0,5,4],[1,0,3,2,5,4],[1,0,3,2,5,4]⟩,(wordBlock 7 60 0x86fddba6ef1cbd7d01c3460c99b65ec5aa556b55295c993ac508119e3e88ea4425cc9a2c6ca9c302048a0c2c60d0e3c8112638a12 ++
      wordBlock 7 15 0x142030404041891e5498b1a442).toArray,
    by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem row4896 : Transfer.Receipt (stencil GateBits.models[3]! 1630) (stencil GateBits.models[3]! 4896)
    beta1betaModes.m1630.bad beta1betaModes.m4896.bad :=
  ⟨.reverse,⟨[3,2,1,0,5,4],[1,0,3,2,5,4],[1,0,3,2,5,4]⟩,(wordBlock 6 60 0x4544933503ce3082c92871851020c0078d35ebbdb7e6cbf3cb0b6ec69aab9268689e28e57de81c75b5995d855a).toArray,
    by decide +kernel,by decide +kernel,by decide +kernel⟩

def row4942_addresses : Array Nat := (wordBlock 8 60 0x1415161712131c1d191a1b187d7e7f807a797b7c7877747376757271706f5152535455565758595a5b5c5d5e5f6062636461656668696a676c6d6e6b ++
      wordBlock 8 60 0xb080a0001030502044a4b4c4d4f4e50454443474946483c3d3e4240413f373639383b3a2b2a2d2c2f2e35343330313222231f1e2021282925262724 ++
      wordBlock 8 9 0xc0d0e100f11060709).toArray

theorem row4942_length : List.length beta1betaModes.m3834.bad = 129 := by decide +kernel

theorem row4942_window0 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩ (stencil GateBits.models[3]! 3834).kinds (stencil GateBits.models[3]! 4942).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m3834.bad beta1betaModes.m4942.bad row4942_addresses 0 100 = true := by decide +kernel

theorem row4942_window1 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩ (stencil GateBits.models[3]! 3834).kinds (stencil GateBits.models[3]! 4942).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m3834.bad beta1betaModes.m4942.bad row4942_addresses 100 29 = true := by decide +kernel

theorem row4942 : Transfer.Receipt (stencil GateBits.models[3]! 3834) (stencil GateBits.models[3]! 4942)
    beta1betaModes.m3834.bad beta1betaModes.m4942.bad := by
  refine ⟨.reverse,⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩,row4942_addresses,by decide +kernel,by decide +kernel,Transfer.checked_windows ?_⟩
  have h := (Transfer.window_join row4942_window0 row4942_window1)
  rw [row4942_length]
  exact h

theorem row4944 : Transfer.Receipt (stencil GateBits.models[3]! 3810) (stencil GateBits.models[3]! 4944)
    beta1betaModes.m3810.bad beta1betaModes.m4944.bad :=
  ⟨.reverse,⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩,(wordBlock 6 57 0x824a2c41461c10020e59a28e47de86075961a6dc5545d641149330d38fdf8d76cf49e8a6aaecb6ebf0c72).toArray,
    by decide +kernel,by decide +kernel,by decide +kernel⟩

end Seven.GateSheet.beta1betaTransfers165
