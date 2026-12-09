module

public import Draft.Core.GateRowsData.ScalarOrbit1x1309Join
public import Draft.Core.GateRowsData.AlphaIrreducible13Book
public import Draft.Core.GateRowsData.AlphaIrreducible13Expanded
public import Draft.Core.GateRowsData.AlphaIrreducible14Book
public import Draft.Core.GateRowsData.AlphaIrreducible14Expanded
public import Draft.Core.GateRowsData.AlphaScalarPrefixes
public import Draft.Core.GateRowsData.alpha1betaModesPart0
public import Draft.Core.GateRowsData.alpha1betaModesPart1
public import Draft.Core.GateRowsData.alpha1betaModesPart4
public import Draft.Core.GateRowsData.alpha1betaModesPart5
public import Draft.Core.GateRowsData.alpha1betaModesPart6
public import Draft.Core.GateScalarReceipt
public import Draft.Core.GateScalarWindows

@[expose] public section

/-! # Numerical least-prefix receipts for the alpha model -/

namespace Seven.GateSheet.AlphaScalarReceipts23

open GateBits Scalars

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem row1170 : Scalars.Receipt GateBits.models[1]! 1170 alpha1betaModes.m1170.bad :=
  Scalars.receipt (m := GateBits.models[1]!) (r := AlphaIrreducible13Modes.m1170) (expanded := AlphaIrreducible13Expanded.m1170.bad)
    (ids := AlphaPrefixes.p31) (addresses := (wordBlock 5 24 0xb560f52483bce2d59ca1a49cc41840).toArray)
    (by decide +kernel) (by decide +kernel) AlphaScalarPrefixes.p31 AlphaIrreducible13Book.complete1170
    (by decide +kernel) (by decide +kernel)

theorem row1188 : Scalars.Receipt GateBits.models[1]! 1188 alpha1betaModes.m1188.bad :=
  Scalars.receipt (m := GateBits.models[1]!) (r := AlphaIrreducible13Modes.m1188) (expanded := AlphaIrreducible13Expanded.m1188.bad)
    (ids := AlphaPrefixes.p0) (addresses := ([]).toArray)
    (by decide +kernel) (by decide +kernel) AlphaScalarPrefixes.p0 AlphaIrreducible13Book.complete1188
    (by decide +kernel) (by decide +kernel)

def row1301_addresses : Array Nat := (wordBlock 8 60 0x99988d8c8b8a8988878685847b7a7978777675747372494847464544434241403f3e2d2c2b2a292827262524232221201f1e09080706050403020100 ++
      wordBlock 8 60 0x747570716e6f6c6d6a6b6869676634353c3d3a3b3839363731302f2e3332171615141d1c1b1a1918adacabaaa9a8a7a6a5a4a3a2a1a09f9e9d9c9b9a ++
      wordBlock 8 60 0x51504f4e4d4c4b4a595810110e0f0c0d0a0b1213e2e3e1e0dfdedddcdbdad9d8d7d6d5d4d3d2d1d0cfce91908f8e9796959493928382818072737776 ++
      wordBlock 8 60 0xc3c2c1c0bfbebdbcbbbab9b8cdcccbcac9c8c7c6c5c4b7b6b5b4b3b2b1b0afae7e7f7c7d7574727376776564636261605f5e5d5c5b5a575655545352).toArray

theorem row1301_length : List.length AlphaIrreducible14Expanded.m1301.bad = 240 := by decide +kernel

theorem row1301_window0 : Scalars.locatedWindow AlphaIrreducible14Expanded.m1301.bad alpha1betaModes.m1301.bad row1301_addresses 0 100 = true := by decide +kernel

theorem row1301_window1 : Scalars.locatedWindow AlphaIrreducible14Expanded.m1301.bad alpha1betaModes.m1301.bad row1301_addresses 100 100 = true := by decide +kernel

theorem row1301_window2 : Scalars.locatedWindow AlphaIrreducible14Expanded.m1301.bad alpha1betaModes.m1301.bad row1301_addresses 200 40 = true := by decide +kernel

theorem row1301 : Scalars.Receipt GateBits.models[1]! 1301 alpha1betaModes.m1301.bad :=
  Scalars.receipt (m := GateBits.models[1]!) (r := AlphaIrreducible14Modes.m1301) (expanded := AlphaIrreducible14Expanded.m1301.bad)
    (ids := AlphaPrefixes.p32) (addresses := row1301_addresses)
    (by decide +kernel) (by decide +kernel) AlphaScalarPrefixes.p32 AlphaIrreducible14Book.complete1301
    (by decide +kernel) (Scalars.located_of_windows (by have h := (Scalars.locatedWindow_join (Scalars.locatedWindow_join row1301_window0 row1301_window1) row1301_window2); rw [row1301_length]; exact h))

def row1303_addresses : Array Nat := (wordBlock 7 60 0xc78b0e0bf7addab362bd6ab529d2a3427ce9b325ca93223c68b121c28301fa446890a03e788901e3868c16284880e182840608080 ++
      wordBlock 7 60 0xebd2edca54ea55932a5cc870613f8166c57ad427d19d3634791122be7af1dba70e4a942648d1b3a70c982c5c0800814103cf9b2e4 ++
      wordBlock 7 60 0x992e549ad5ec598d223c5894a9d4ab061437f028cfa1367376cd5a3364c5529509d72d60bd62b4c941030004284fbf3dfaf1e7b77 ++
      wordBlock 7 12 0xe7cb8f0dfbb6ecd7ab4e8).toArray

theorem row1303_length : List.length AlphaIrreducible14Expanded.m1303.bad = 192 := by decide +kernel

theorem row1303_window0 : Scalars.locatedWindow AlphaIrreducible14Expanded.m1303.bad alpha1betaModes.m1303.bad row1303_addresses 0 100 = true := by decide +kernel

theorem row1303_window1 : Scalars.locatedWindow AlphaIrreducible14Expanded.m1303.bad alpha1betaModes.m1303.bad row1303_addresses 100 92 = true := by decide +kernel

theorem row1303 : Scalars.Receipt GateBits.models[1]! 1303 alpha1betaModes.m1303.bad :=
  Scalars.receipt (m := GateBits.models[1]!) (r := AlphaIrreducible14Modes.m1303) (expanded := AlphaIrreducible14Expanded.m1303.bad)
    (ids := AlphaPrefixes.p31) (addresses := row1303_addresses)
    (by decide +kernel) (by decide +kernel) AlphaScalarPrefixes.p31 AlphaIrreducible14Book.complete1303
    (by decide +kernel) (Scalars.located_of_windows (by have h := (Scalars.locatedWindow_join row1303_window0 row1303_window1); rw [row1303_length]; exact h))

theorem row1309 : Scalars.Receipt GateBits.models[1]! 1309 alpha1betaModes.m1309.bad :=
  ScalarOrbit1x1309.receipt (ids := AlphaPrefixes.p311)
    AlphaScalarPrefixes.p311 AlphaIrreducible14Book.complete1309

def row1311_addresses : Array Nat := (wordBlock 11 60 0xae1582a8540a61482885009e1382684c0961282484808e118228440861082084007e0f81e83c0760e81c83806e0d81a8340660c81883005e0b8168140260480881001e0380680c0160180280400600800800 ++
      wordBlock 11 60 0x1262484889011e2384688c1162284488810e21842884106208408800fe1f83e87c0f61e83c8780ee1d83a8740e61c8388700de1b83686c0d61a8348680ce198328640c6188308600be1782e85c0b61682c858 ++
      wordBlock 11 60 0x292520a394628a510a19422825009f93e27a4f09d93a2724e09b93626a4d0999322624c09792e25a4b09592a2524a09392624a49091922242298528a4146288508a013e2784e89c1362684c89812e2584a894 ++
      wordBlock 11 60 0x516a2944a8850ea1942a844da9b135a6a4d29a133a664ca99131a624c29812fa5e4ba9712da5a4b29612ba564aa95129a524a294127a4e49a930ad95a2b2560ab9562aa550a99522a2540a794e29a530a594a ++
      wordBlock 11 60 0x602c017fafe5fabf17dafa5f2be17baf65eabd179af25e2bc177aee5dabb175aea5d2ba173ae65cab9171ae25c2b816fade5bab716dada5b2b616bad65aab5169ad25a2b414aa94526a4948a9051ea3946a8c ++
      wordBlock 11 60 0x6e8dcdb93716e0dbdb736d6d8dadb53696d0d9db33656c8d8db13616c0d7daf35d6b8d6dad3596b0d5dab3556a8d4da93516a0d3da734d698d2da5349690d1da3345688d0da1341680cfd9f30660ac1181b02 ++
      wordBlock 11 60 0x1ec3d4790f11dc3b4760ea1d63646d0d81ae3546b0d41a62d85b8b81722c0588b21662d05a8ae15e2b0568ab1522a8540a70560b01482a04a098138280460900500900e02000002002dedbd3796f0dddbb375 ++
      wordBlock 11 60 0x1bc3746e0db1a033c668ce1a4344658cc18c31c650c9190308618c5188300608bf17c2f05d8bd1744788e91f2404648d10d21c4708d91822e4548b1142264448811221e430859092143e47c0f41e63bc780f7 ++
      wordBlock 11 60 0x49492d24a4848e8f11da324668c118a2e45e8a915a2c45a8a114a2244689112a2744c8650a2154248450c21742c84c8410720c41482103204404800ff1fc3f47e0fa1f63a4740e71cc390728e21c63846f8e0 ++
      wordBlock 11 60 0x580a0d412815009fd3f2794f09dd3b2724e69c53827c4fa9ed3d2754e89bd372554a894d292574ac93d2724d498945282424869051ea3e4808fd1d2384728dd1b23546888110a1c43a87d0f21a43691523244 ++
      wordBlock 11 60 0x65acb195b2a652c859031f63cc758e31b628c4d9eb3c676ce99432764cc9592323644c698cb1862ec598ab12622c398830f61ac3185b0a612c2183ac9590b3165acd594b3d672c3584b1963ac5588afd5f2c1 ++
      wordBlock 11 60 0x81302205c0a80b011febfc7f6fe9ffbfe8590ae1742d83906e0f41d8350660c41782d0560a41381b03207c0e82304209403805006003f97f0fc9f8bf67eafddfa3f3672ce19bb3666acd198b30666cc997b2e ++
      wordBlock 11 60 0x2e85ccd71ad3566b0d49aa34e6a0b616b2dc5b4b496a2d059cb31652c6590b09622c057caf15d2b80881082003e0780e81c0360640d0170300580a80100000a1542985109e1342584908e1041f84508603c06 ++
      wordBlock 11 60 0x32c648c9990322638c79813005fcc618d31462cc398930c620c2983308608e29c6386710e11c136a6d8da1b337e700de1be3766f4dd1b83726dcd91b13606bcbe97e2e25c8bd97c2f45e4bc1702de5dcbb175 ++
      wordBlock 11 60 0x3ec7dd00a003fe7f8fe1fd3f67e8fc9f83e87d4f91f33e07c4ef1dc3ba760eb9da3b6758ec9a534c68cd21a1344664cc19f340678ce99c336668ea1d53a474ce51c93a0744e79ce39a730e59c7390654cb994 ++
      wordBlock 11 60 0x54aa9151aa2538a754da9a540a854c29953ca7d4ba964a69492ba564aa95126a4c4a294127a4e3dc7bcf69eb3d87a4f521041c83d0620d416828f39e83cc794f19e43c278904a0840681903a0440a808ef9e0 ++
      wordBlock 11 60 0x760ebdd73ad758e41c7ba9750eadd538e71ae31c5b8a712e21d3ba674ae91d1ba270ee19c1b85708df5be37f6fce09c0b8056ead95eabb578ae95cab8566ac958ab0568ad557aae55aab154aa8556aa953aa6 ++
      wordBlock 11 60 0x79ef51e9bd27a2fa1f3be67caf29e4bcc796f19e2bc878ef11e1bce79aef5de3bf77cf01e0bc27c8f8df13e1776ee9db3b576eee1dcbb4766e85d039f73ce75ce399730e6dcd39772ce49c8b95728e4dd93b1 ++
      wordBlock 11 21 0x3e07bef79eebdc7b6f69ecbd57acf61ebbec7d6fb5f73f07defa9f4bd0).toArray

theorem row1311_length : List.length AlphaIrreducible14Expanded.m1311.bad = 1101 := by decide +kernel

theorem row1311_window0 : Scalars.locatedWindow AlphaIrreducible14Expanded.m1311.bad alpha1betaModes.m1311.bad row1311_addresses 0 100 = true := by decide +kernel

theorem row1311_window1 : Scalars.locatedWindow AlphaIrreducible14Expanded.m1311.bad alpha1betaModes.m1311.bad row1311_addresses 100 100 = true := by decide +kernel

theorem row1311_window2 : Scalars.locatedWindow AlphaIrreducible14Expanded.m1311.bad alpha1betaModes.m1311.bad row1311_addresses 200 87 = true := by decide +kernel

theorem row1311_window3 : Scalars.locatedWindow AlphaIrreducible14Expanded.m1311.bad alpha1betaModes.m1311.bad row1311_addresses 287 70 = true := by decide +kernel

theorem row1311_window4 : Scalars.locatedWindow AlphaIrreducible14Expanded.m1311.bad alpha1betaModes.m1311.bad row1311_addresses 357 59 = true := by decide +kernel

theorem row1311_window5 : Scalars.locatedWindow AlphaIrreducible14Expanded.m1311.bad alpha1betaModes.m1311.bad row1311_addresses 416 53 = true := by decide +kernel

theorem row1311_window6 : Scalars.locatedWindow AlphaIrreducible14Expanded.m1311.bad alpha1betaModes.m1311.bad row1311_addresses 469 48 = true := by decide +kernel

theorem row1311_window7 : Scalars.locatedWindow AlphaIrreducible14Expanded.m1311.bad alpha1betaModes.m1311.bad row1311_addresses 517 44 = true := by decide +kernel

theorem row1311_window8 : Scalars.locatedWindow AlphaIrreducible14Expanded.m1311.bad alpha1betaModes.m1311.bad row1311_addresses 561 41 = true := by decide +kernel

theorem row1311_window9 : Scalars.locatedWindow AlphaIrreducible14Expanded.m1311.bad alpha1betaModes.m1311.bad row1311_addresses 602 39 = true := by decide +kernel

theorem row1311_window10 : Scalars.locatedWindow AlphaIrreducible14Expanded.m1311.bad alpha1betaModes.m1311.bad row1311_addresses 641 36 = true := by decide +kernel

theorem row1311_window11 : Scalars.locatedWindow AlphaIrreducible14Expanded.m1311.bad alpha1betaModes.m1311.bad row1311_addresses 677 35 = true := by decide +kernel

theorem row1311_window12 : Scalars.locatedWindow AlphaIrreducible14Expanded.m1311.bad alpha1betaModes.m1311.bad row1311_addresses 712 33 = true := by decide +kernel

theorem row1311_window13 : Scalars.locatedWindow AlphaIrreducible14Expanded.m1311.bad alpha1betaModes.m1311.bad row1311_addresses 745 32 = true := by decide +kernel

theorem row1311_window14 : Scalars.locatedWindow AlphaIrreducible14Expanded.m1311.bad alpha1betaModes.m1311.bad row1311_addresses 777 30 = true := by decide +kernel

theorem row1311_window15 : Scalars.locatedWindow AlphaIrreducible14Expanded.m1311.bad alpha1betaModes.m1311.bad row1311_addresses 807 29 = true := by decide +kernel

theorem row1311_window16 : Scalars.locatedWindow AlphaIrreducible14Expanded.m1311.bad alpha1betaModes.m1311.bad row1311_addresses 836 28 = true := by decide +kernel

theorem row1311_window17 : Scalars.locatedWindow AlphaIrreducible14Expanded.m1311.bad alpha1betaModes.m1311.bad row1311_addresses 864 28 = true := by decide +kernel

theorem row1311_window18 : Scalars.locatedWindow AlphaIrreducible14Expanded.m1311.bad alpha1betaModes.m1311.bad row1311_addresses 892 27 = true := by decide +kernel

theorem row1311_window19 : Scalars.locatedWindow AlphaIrreducible14Expanded.m1311.bad alpha1betaModes.m1311.bad row1311_addresses 919 26 = true := by decide +kernel

theorem row1311_window20 : Scalars.locatedWindow AlphaIrreducible14Expanded.m1311.bad alpha1betaModes.m1311.bad row1311_addresses 945 25 = true := by decide +kernel

theorem row1311_window21 : Scalars.locatedWindow AlphaIrreducible14Expanded.m1311.bad alpha1betaModes.m1311.bad row1311_addresses 970 25 = true := by decide +kernel

theorem row1311_window22 : Scalars.locatedWindow AlphaIrreducible14Expanded.m1311.bad alpha1betaModes.m1311.bad row1311_addresses 995 24 = true := by decide +kernel

theorem row1311_window23 : Scalars.locatedWindow AlphaIrreducible14Expanded.m1311.bad alpha1betaModes.m1311.bad row1311_addresses 1019 23 = true := by decide +kernel

theorem row1311_window24 : Scalars.locatedWindow AlphaIrreducible14Expanded.m1311.bad alpha1betaModes.m1311.bad row1311_addresses 1042 23 = true := by decide +kernel

theorem row1311_window25 : Scalars.locatedWindow AlphaIrreducible14Expanded.m1311.bad alpha1betaModes.m1311.bad row1311_addresses 1065 22 = true := by decide +kernel

theorem row1311_window26 : Scalars.locatedWindow AlphaIrreducible14Expanded.m1311.bad alpha1betaModes.m1311.bad row1311_addresses 1087 14 = true := by decide +kernel

theorem row1311 : Scalars.Receipt GateBits.models[1]! 1311 alpha1betaModes.m1311.bad :=
  Scalars.receipt (m := GateBits.models[1]!) (r := AlphaIrreducible14Modes.m1311) (expanded := AlphaIrreducible14Expanded.m1311.bad)
    (ids := AlphaPrefixes.p32) (addresses := row1311_addresses)
    (by decide +kernel) (by decide +kernel) AlphaScalarPrefixes.p32 AlphaIrreducible14Book.complete1311
    (by decide +kernel) (Scalars.located_of_windows (by have h := (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join row1311_window0 row1311_window1) row1311_window2) row1311_window3) row1311_window4) row1311_window5) row1311_window6) row1311_window7) row1311_window8) row1311_window9) row1311_window10) row1311_window11) row1311_window12) row1311_window13) row1311_window14) row1311_window15) row1311_window16) row1311_window17) row1311_window18) row1311_window19) row1311_window20) row1311_window21) row1311_window22) row1311_window23) row1311_window24) row1311_window25) row1311_window26); rw [row1311_length]; exact h))

end Seven.GateSheet.AlphaScalarReceipts23
