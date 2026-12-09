module

public import Draft.Core.GateRowsData.BetaIrreducible10Book
public import Draft.Core.GateRowsData.BetaIrreducible10Expanded
public import Draft.Core.GateRowsData.BetaIrreducible13Book
public import Draft.Core.GateRowsData.BetaIrreducible13Expanded
public import Draft.Core.GateRowsData.BetaIrreducible14Book
public import Draft.Core.GateRowsData.BetaIrreducible14Expanded
public import Draft.Core.GateRowsData.BetaIrreducible19Book
public import Draft.Core.GateRowsData.BetaIrreducible19Expanded
public import Draft.Core.GateRowsData.BetaIrreducible21Book
public import Draft.Core.GateRowsData.BetaIrreducible21Expanded
public import Draft.Core.GateRowsData.BetaIrreducible24Book
public import Draft.Core.GateRowsData.BetaIrreducible24Expanded
public import Draft.Core.GateRowsData.BetaIrreducible31Book
public import Draft.Core.GateRowsData.BetaIrreducible31Expanded
public import Draft.Core.GateRowsData.BetaIrreducible3Book
public import Draft.Core.GateRowsData.BetaIrreducible3Expanded
public import Draft.Core.GateRowsData.BetaIrreducible5Book
public import Draft.Core.GateRowsData.BetaIrreducible5Expanded
public import Draft.Core.GateRowsData.BetaIrreducible8Book
public import Draft.Core.GateRowsData.BetaIrreducible8Expanded
public import Draft.Core.GateRowsData.BetaScalarPrefixes
public import Draft.Core.GateRowsData.beta1betaModesPart0
public import Draft.Core.GateRowsData.beta1betaModesPart1
public import Draft.Core.GateRowsData.beta1betaModesPart2
public import Draft.Core.GateRowsData.beta1betaModesPart3
public import Draft.Core.GateScalarReceipt
public import Draft.Core.GateScalarWindows

@[expose] public section

/-! # Numerical least-prefix receipts for the beta model -/

namespace Seven.GateSheet.BetaScalarReceipts20

open GateBits Scalars

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem row1248 : Scalars.Receipt GateBits.models[3]! 1248 beta1betaModes.m1248.bad :=
  Scalars.receipt (m := GateBits.models[3]!) (r := BetaIrreducible14Modes.m1248) (expanded := BetaIrreducible14Expanded.m1248.bad)
    (ids := BetaPrefixes.p33) (addresses := (wordBlock 7 60 0x6ce1a9d3e78e1b3460ca1405c4070c1420316284828b121c07ef9ebc76e9ca5488d1162a50992224078e1a3058a12203860a10180 ++
      wordBlock 7 48 0x93225468eedf3a7ae5e3364c5a2e5eb562956a15274cc0284062c509101c301992e6c282f5db97cf1d37).toArray)
    (by decide +kernel) (by decide +kernel) BetaScalarPrefixes.p33 BetaIrreducible14Book.complete1248
    (by decide +kernel) (by decide +kernel)

def row1252_addresses : Array Nat := (wordBlock 9 60 0x32990c66230980be5e2e970b65a2c960ae562a950a652289409e4e26930964a248f87a3c1b8d86a34198c86230178b85a2c15884401a0c8602e16098480c050200c0400 ++
      wordBlock 9 60 0x69345a0cf6733598cb6532590c76331588c36130580bf5f2f578bb5d2e570b75b2d568b3592c560af572b558ab3c9e0ee763a9d0e672389c0de6e369b0d66a349a0ce66 ++
      wordBlock 9 60 0x803c1c0d00eeb73b8dbedb6bb4d9ecb63b0d7ebb5bacd5eab539acce632f96cae532792c8e431f8ec6e230f86c2e130782c0b85c0df6f375b8db6d365b0d76b355a8d3 ++
      wordBlock 9 60 0x4a25554a951281429849245208f47235268943a31168a44219067c3d9e9088541205007f3e9f89047230ec74391c0c46632160ac602f170b454290f8703c1d0d8542411 ++
      wordBlock 9 60 0xb8db6d97fc05f6fd77bb5bedd6ab45a6cf66b5d8ac365b258eb358ab556af54a9d4aa34fa7536a160afd7ab55dae56e994ba529950a75228d4a9d4fa79369a4e2652c97 ++
      wordBlock 9 60 0x1288828120602c14090401fd9ebf57a7d1e7f2f93cde3eff73b7e0f1787bdddd369751a7d268f45a1d067f3d9dce66f1589c2e130d81c1e0af97bbd5e6f175ba5cee172 ++
      wordBlock 9 60 0x87c3a1b0181401ff0b853f9fafc84bd5f6fa7c3ddf2f67a3c5e6f077bc9ceee73395c8e3713b5d8ea75ba5d0442290c84411f9006431198b85a2c158c05e28138984823 ++
      wordBlock 9 60 0xa4d228b44a3d1a7137a150e83409b4d67f3e97cd2673298cc25b2c95caa5d2491c8245218fc7a391b8d462331d8bc5a53279349651158a44e0f068440e0b0488c42250c ++
      wordBlock 9 45 0x1daecf63afd6eaf53a7d2e77479bcce4f2f95d0e7f1791c7e370787c2e06ff89bddf6f3778cc5e130d85c1607073d9e4ee7539).toArray

theorem row1252_length : List.length BetaIrreducible21Expanded.m1252.bad = 525 := by decide +kernel

theorem row1252_window0 : Scalars.locatedWindow BetaIrreducible21Expanded.m1252.bad beta1betaModes.m1252.bad row1252_addresses 0 100 = true := by decide +kernel

theorem row1252_window1 : Scalars.locatedWindow BetaIrreducible21Expanded.m1252.bad beta1betaModes.m1252.bad row1252_addresses 100 100 = true := by decide +kernel

theorem row1252_window2 : Scalars.locatedWindow BetaIrreducible21Expanded.m1252.bad beta1betaModes.m1252.bad row1252_addresses 200 87 = true := by decide +kernel

theorem row1252_window3 : Scalars.locatedWindow BetaIrreducible21Expanded.m1252.bad beta1betaModes.m1252.bad row1252_addresses 287 70 = true := by decide +kernel

theorem row1252_window4 : Scalars.locatedWindow BetaIrreducible21Expanded.m1252.bad beta1betaModes.m1252.bad row1252_addresses 357 59 = true := by decide +kernel

theorem row1252_window5 : Scalars.locatedWindow BetaIrreducible21Expanded.m1252.bad beta1betaModes.m1252.bad row1252_addresses 416 53 = true := by decide +kernel

theorem row1252_window6 : Scalars.locatedWindow BetaIrreducible21Expanded.m1252.bad beta1betaModes.m1252.bad row1252_addresses 469 48 = true := by decide +kernel

theorem row1252_window7 : Scalars.locatedWindow BetaIrreducible21Expanded.m1252.bad beta1betaModes.m1252.bad row1252_addresses 517 8 = true := by decide +kernel

theorem row1252 : Scalars.Receipt GateBits.models[3]! 1252 beta1betaModes.m1252.bad :=
  Scalars.receipt (m := GateBits.models[3]!) (r := BetaIrreducible21Modes.m1252) (expanded := BetaIrreducible21Expanded.m1252.bad)
    (ids := BetaPrefixes.p331) (addresses := row1252_addresses)
    (by decide +kernel) (by decide +kernel) BetaScalarPrefixes.p331 BetaIrreducible21Book.complete1252
    (by decide +kernel) (Scalars.located_of_windows (by have h := (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join row1252_window0 row1252_window1) row1252_window2) row1252_window3) row1252_window4) row1252_window5) row1252_window6) row1252_window7); rw [row1252_length]; exact h))

def row1254_addresses : Array Nat := (wordBlock 10 60 0x1d4741cc721c4701bc6e1b46c1ac6a1a46819c66194641404f1384d1304b12849120461144410c360d4340cc320c4300bc2e0b42c0ac2a0a4280741c06c1a0641802c0a0240800c0200400 ++
      wordBlock 10 60 0x3e8f93e0f73d8ac2acaa2a4a829ca6294a428ca2284a027c9e2749c26c9a2649825c962549424c922449023c8e2348c22c8a2248821c862148420c82204801fc7e1f47c1ec7a1e4781dc76 ++
      wordBlock 10 60 0x76dda765d8715c470dc2705c06fdbe6f5bc6edba6e5b86ddb66d5b46bdac6adaa6a5a869da6695a167d1545113449114410f4390d4310b4290942107419054110340901400ff3f8fd3f0fb ++
      wordBlock 10 60 0x1845c16c5f1785d11c43114440f0390ec3a0e0370b02b0c02f0b82d0a02a0a427094260902306017058150500701805011f07bdee7b5ec7adea7a5e879de6795e478de2785e077dde775dc ++
      wordBlock 10 60 0x394e438ce2380e137cde374dc368db35cd9360d6340cf338cd354d3350d2344c6314c72c0ae2bccc32cca324c830cc1300bd310c22fcbe2f0bb2e8b32c8b12e4b82dcb62d4b42b46018c62 ++
      wordBlock 10 60 0x721b36b5ae6a1aa6a5a569da6691a06799c66996661976759b66587655926519363d916418e6358c6258862d8a619805fd856118260d813c8f13b8ed3c0ef3acea3a4e839ce63d4f33d0ec ++
      wordBlock 10 60 0xbc290a02a088210801f0781804c120441003c0e0300d8c22c8ba2d8a62b8aa348ce328c62f8a22789626892228862087e1e8761c88dcc735cb729d6751d175dd574dd2741cf739c971dc6 ++
      wordBlock 10 60 0x4f13d4d93b4d5344cd1e4751c4691b4651845d2d4c9314b1304ad2f4b92a4a5264952448d224852047d2849d161645815c5a15053148561545111043114421003f1043d0f82e0b42c0ac30 ++
      wordBlock 10 60 0x5ad6a5a1675a57c5f97d5ed7a5dd755d9795e16658560595645896357d5a56558559575555454d515414f5495e5755c56d4e5314b5254852947519455354351140509414fd3a4e5384dd3e ++
      wordBlock 10 60 0x86a1184e128621785a158420f83a0d8320b8260881e068160480e0a806027e5f87f2007edff7e9fe7f5f57ddf67d1f37c9f16c9b16c1a96a1aa699a569da3689745c1735bd6e5b5725b171 ++
      wordBlock 10 3 0x2148661b).toArray

theorem row1254_length : List.length BetaIrreducible10Expanded.m1254.bad = 603 := by decide +kernel

theorem row1254_window0 : Scalars.locatedWindow BetaIrreducible10Expanded.m1254.bad beta1betaModes.m1254.bad row1254_addresses 0 100 = true := by decide +kernel

theorem row1254_window1 : Scalars.locatedWindow BetaIrreducible10Expanded.m1254.bad beta1betaModes.m1254.bad row1254_addresses 100 100 = true := by decide +kernel

theorem row1254_window2 : Scalars.locatedWindow BetaIrreducible10Expanded.m1254.bad beta1betaModes.m1254.bad row1254_addresses 200 87 = true := by decide +kernel

theorem row1254_window3 : Scalars.locatedWindow BetaIrreducible10Expanded.m1254.bad beta1betaModes.m1254.bad row1254_addresses 287 70 = true := by decide +kernel

theorem row1254_window4 : Scalars.locatedWindow BetaIrreducible10Expanded.m1254.bad beta1betaModes.m1254.bad row1254_addresses 357 59 = true := by decide +kernel

theorem row1254_window5 : Scalars.locatedWindow BetaIrreducible10Expanded.m1254.bad beta1betaModes.m1254.bad row1254_addresses 416 53 = true := by decide +kernel

theorem row1254_window6 : Scalars.locatedWindow BetaIrreducible10Expanded.m1254.bad beta1betaModes.m1254.bad row1254_addresses 469 48 = true := by decide +kernel

theorem row1254_window7 : Scalars.locatedWindow BetaIrreducible10Expanded.m1254.bad beta1betaModes.m1254.bad row1254_addresses 517 44 = true := by decide +kernel

theorem row1254_window8 : Scalars.locatedWindow BetaIrreducible10Expanded.m1254.bad beta1betaModes.m1254.bad row1254_addresses 561 41 = true := by decide +kernel

theorem row1254_window9 : Scalars.locatedWindow BetaIrreducible10Expanded.m1254.bad beta1betaModes.m1254.bad row1254_addresses 602 1 = true := by decide +kernel

theorem row1254 : Scalars.Receipt GateBits.models[3]! 1254 beta1betaModes.m1254.bad :=
  Scalars.receipt (m := GateBits.models[3]!) (r := BetaIrreducible10Modes.m1254) (expanded := BetaIrreducible10Expanded.m1254.bad)
    (ids := BetaPrefixes.p331) (addresses := row1254_addresses)
    (by decide +kernel) (by decide +kernel) BetaScalarPrefixes.p331 BetaIrreducible10Book.complete1254
    (by decide +kernel) (Scalars.located_of_windows (by have h := (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join row1254_window0 row1254_window1) row1254_window2) row1254_window3) row1254_window4) row1254_window5) row1254_window6) row1254_window7) row1254_window8) row1254_window9); rw [row1254_length]; exact h))

def row1260_addresses : Array Nat := (wordBlock 8 60 0x919051504f4e4d4c4b4a494847464544434241403f3e3d3c292827262524232221201f1e1d1c1b1a191817161514131211100f0e0d0c0b0a09020100 ++
      wordBlock 8 60 0x827b7a3331322e2d2f2b3b3a393837353634302c2a131211100d0e0c0b09161715140f0a080706abaaa9a8a7a6a5a4a3a2a1a09f9e9d979695949392 ++
      wordBlock 8 60 0xd0e0c0b171615140a12131110090f030504c3c2c1c0c8c7c6c5c4cecdcccbcac99a99989c9b9190927e7f807d7c8f8e8d83818b8a898c8885878684 ++
      wordBlock 8 60 0xbebdb7b6b5b4bcbbbab9b8b3adacb0aeaf909291676566797875747377726e71706f6d6b6a6c69766864565557626163545c5b5a605f5e5d59535852 ++
      wordBlock 8 3 0xb2b1bf).toArray

theorem row1260_length : List.length BetaIrreducible5Expanded.m1260.bad = 243 := by decide +kernel

theorem row1260_window0 : Scalars.locatedWindow BetaIrreducible5Expanded.m1260.bad beta1betaModes.m1260.bad row1260_addresses 0 100 = true := by decide +kernel

theorem row1260_window1 : Scalars.locatedWindow BetaIrreducible5Expanded.m1260.bad beta1betaModes.m1260.bad row1260_addresses 100 100 = true := by decide +kernel

theorem row1260_window2 : Scalars.locatedWindow BetaIrreducible5Expanded.m1260.bad beta1betaModes.m1260.bad row1260_addresses 200 43 = true := by decide +kernel

theorem row1260 : Scalars.Receipt GateBits.models[3]! 1260 beta1betaModes.m1260.bad :=
  Scalars.receipt (m := GateBits.models[3]!) (r := BetaIrreducible5Modes.m1260) (expanded := BetaIrreducible5Expanded.m1260.bad)
    (ids := BetaPrefixes.p33) (addresses := row1260_addresses)
    (by decide +kernel) (by decide +kernel) BetaScalarPrefixes.p33 BetaIrreducible5Book.complete1260
    (by decide +kernel) (Scalars.located_of_windows (by have h := (Scalars.locatedWindow_join (Scalars.locatedWindow_join row1260_window0 row1260_window1) row1260_window2); rw [row1260_length]; exact h))

theorem row1270 : Scalars.Receipt GateBits.models[3]! 1270 beta1betaModes.m1270.bad :=
  Scalars.receipt (m := GateBits.models[3]!) (r := BetaIrreducible19Modes.m1270) (expanded := BetaIrreducible19Expanded.m1270.bad)
    (ids := BetaPrefixes.p33) (addresses := (wordBlock 6 36 0x82175e7d038d3cc2ca8e269961445348314471b5d6549207182040).toArray)
    (by decide +kernel) (by decide +kernel) BetaScalarPrefixes.p33 BetaIrreducible19Book.complete1270
    (by decide +kernel) (by decide +kernel)

theorem row1272 : Scalars.Receipt GateBits.models[3]! 1272 beta1betaModes.m1272.bad :=
  Scalars.receipt (m := GateBits.models[3]!) (r := BetaIrreducible8Modes.m1272) (expanded := BetaIrreducible8Expanded.m1272.bad)
    (ids := BetaPrefixes.p33) (addresses := (wordBlock 7 60 0x85020af62c172752a12264a8d121404480f1c30682060008508d9ab466c96ac56a94a84e992a42a5099216284880e182840608080 ++
      wordBlock 7 33 0x3e7ef5e3b74ddc39509d4a54898e1d3e78d9a3260b170200205040e1c4).toArray)
    (by decide +kernel) (by decide +kernel) BetaScalarPrefixes.p33 BetaIrreducible8Book.complete1272
    (by decide +kernel) (by decide +kernel)

def row1278_addresses : Array Nat := (wordBlock 8 60 0x77767574737271706f6867666564636261603a39383736353433323130201f1e1d1c1b1a191817161514131211100f0e0d0c0b0a0908070605040300 ++
      wordBlock 8 60 0x8f8e8d8b878c8a89886d6e6c6b696a6062615e5d5f5c5b5a59585657552d2c2e2f2a292b28272422212326250f0e0d0c11100305040b0a0907060801 ++
      wordBlock 8 60 0x868584807f837e82817c7d7b7a787961606252545351504b4c4a4f4e4d494847464345444240413d3f3e3c3b0d0c11100f0e0807060305040a090b02).toArray

theorem row1278_length : List.length BetaIrreducible3Expanded.m1278.bad = 180 := by decide +kernel

theorem row1278_window0 : Scalars.locatedWindow BetaIrreducible3Expanded.m1278.bad beta1betaModes.m1278.bad row1278_addresses 0 100 = true := by decide +kernel

theorem row1278_window1 : Scalars.locatedWindow BetaIrreducible3Expanded.m1278.bad beta1betaModes.m1278.bad row1278_addresses 100 80 = true := by decide +kernel

theorem row1278 : Scalars.Receipt GateBits.models[3]! 1278 beta1betaModes.m1278.bad :=
  Scalars.receipt (m := GateBits.models[3]!) (r := BetaIrreducible3Modes.m1278) (expanded := BetaIrreducible3Expanded.m1278.bad)
    (ids := BetaPrefixes.p33) (addresses := row1278_addresses)
    (by decide +kernel) (by decide +kernel) BetaScalarPrefixes.p33 BetaIrreducible3Book.complete1278
    (by decide +kernel) (Scalars.located_of_windows (by have h := (Scalars.locatedWindow_join row1278_window0 row1278_window1); rw [row1278_length]; exact h))

def row1298_addresses : Array Nat := (wordBlock 8 60 0x7020378777675747364636261605f5e5d5c5b5a59585749484746454442232221201f1e1d1c1b1a1918171613120d0c0b0a09080706050403020100 ++
      wordBlock 8 60 0x908000107069291908f8e8d6f706b6c676871726d6e696a6566565552515354433f3e3b3a373641403d3c39383534141510110908050401000b0a06 ++
      wordBlock 8 51 0x8a8988878c8b807f86857e7d84837c7b82817a794e4d504f4b4c4a2d2c33322b2a313029282f2e272625240e0f05040b0a0203).toArray

theorem row1298_length : List.length BetaIrreducible31Expanded.m1298.bad = 171 := by decide +kernel

theorem row1298_window0 : Scalars.locatedWindow BetaIrreducible31Expanded.m1298.bad beta1betaModes.m1298.bad row1298_addresses 0 100 = true := by decide +kernel

theorem row1298_window1 : Scalars.locatedWindow BetaIrreducible31Expanded.m1298.bad beta1betaModes.m1298.bad row1298_addresses 100 71 = true := by decide +kernel

theorem row1298 : Scalars.Receipt GateBits.models[3]! 1298 beta1betaModes.m1298.bad :=
  Scalars.receipt (m := GateBits.models[3]!) (r := BetaIrreducible31Modes.m1298) (expanded := BetaIrreducible31Expanded.m1298.bad)
    (ids := BetaPrefixes.p33) (addresses := row1298_addresses)
    (by decide +kernel) (by decide +kernel) BetaScalarPrefixes.p33 BetaIrreducible31Book.complete1298
    (by decide +kernel) (Scalars.located_of_windows (by have h := (Scalars.locatedWindow_join row1298_window0 row1298_window1); rw [row1298_length]; exact h))

def row1300_addresses : Array Nat := (wordBlock 10 60 0x1805f1785d1705b1685916057158551505314851140360d4340cc320c4300bc2e0b42c0ac2a0a42809c260942408c220842007c1e0641803c0e0340c02c0a0240801c060140400c0200400 ++
      wordBlock 10 60 0x46919461173bcee3b4ec3acea3a4e839ce6394e438ce2384e037cde374dc36cda364d835cd6354d434cd2344d033cce334cc32cca324c831cc61b86d1b06b1a8691a067198651906318861 ++
      wordBlock 10 60 0x715c470dc2705c06fdbe6f5bc6edba6e5b86ddb66d5b46cdb26c5b06bdae6b5ac6adaa669996619763d8e6358c62d8a6252f4b92d4b12b4a9294a1274992549123489214811f4791d4711b ++
      wordBlock 10 60 0xa86a0a7e9ea769ca6e9aa2287a1a85a12839f67c9ee7a9e60f83a0d8320b82a098220781a058120380a01801ff7f9fd7f1fb7e9f97e1f77d9f57d1f37c9f17c1ef7b9ed7b1ca725c871dc6 ++
      wordBlock 10 60 0xbeaf9be2f7bdaf5bd2f3bcaf1bc2efbbaedbb2ebbaae9ba2e7b9ae5b92e3b8ae1b82dfb0ec2b06c0afebeaf6bcaeebaae6b8adeb6ad6b4aceb2ac6b0abeaeab6acaaeaaaa6a6a96a4a8ea2 ++
      wordBlock 10 60 0x2a44f13843108411003f0f83d1304a124461344b12047114440f03b0e8390e03706c1a05c160541400c020040002c0a0240801c0601404c2b09c2307c1b05c1303c0b01c02ffbfafdbf2fb ++
      wordBlock 10 60 0x3f8fd3f10d4310340907419044150b42908424f13c0f73d8f43d4fb3e8f83e4f33c8c6320c7314c4308c32fcbe2ecba2f4bc2e0b92dcb62ccb2304c02d4b42b8ad2c4b02bcac2aca829caa ++
      wordBlock 10 60 0x78de1781de775dc765d8751d574dd26a5a869da6659956519364991641866158861d8460d7f6017e5f57c609815e97b5c5705e1795dd765d1755cd724390f44d12459144551144101400ff ++
      wordBlock 10 60 0xa027f9fa779e2729c66b9b26899e6a9a6669965b9725a9665895e5697a5d956749ce769d66f9c26d9ba63992629866097deb7a5ea7a1e7769db759d7745d0735cc739cf72de5789df799e4 ++
      wordBlock 10 60 0xd5b55d5353d4b62d8763d935dd735eb72dbb76deb66dab5ad5b22c9b1ac7b32cdb2acbb5ed8b4ed4b4ad1b42cfb3ac4b16a8a8ea2a82a1a92a5a769ca6e9aa7e9ea6698a5a97a5694a0682 ++
      wordBlock 10 60 0x1ec7a1d8751c8711d0731c06f0741c04c120441001c060140400c020040002c0a02408df37bde777df77ade376dd372dc375dcf71dbf6edb76cdaf6ada768d9f66d9760d7f5bd6b59d6357 ++
      wordBlock 10 60 0x4c93a4ed394e1364dd354d1314c0c7318c8298a5290a32709b258952609726899284a2250932809f2789d2388d2408f2308b2289124889220801fc872188520881210831e47e1f4781f077 ++
      wordBlock 10 60 0x6719d685a067d9e66d6e5b56c5bd6b5a963591695a167599655655a56157585625815f5755e5715b53d4e5515354956555505454d5313e4fd3d4f14b529405054852547519445154350933 ++
      wordBlock 10 60 0x8de388da358f63c8ea3b8fa4891e4a926338d2318ca469164490e42906308be2e8b62c86a198aa2b85e1885a1584a13852258a6248a22388a2789a218821f8461087a1d8721b695a468da2 ++
      wordBlock 10 60 0xc8321c4b13c7b1fc771cc6b1bc6718c5b17c4311c3f0ec370cc2f15c52a7a82a1a96a4a8aa3a6e9aa7e9ea769ca4291a4a93a3e8ea368ca2e8aa26539523f9024c92e4f94a519424e93639 ++
      wordBlock 10 48 0xd3b4dd474cd434bd3f4ad1b49d1748d1347d0f42d073bceb39ce337cdb35cd340cff32ccf31cc32fcbb2dcb32bcab26ca327ca73ecf73cc8b25c9323).toArray

theorem row1300_length : List.length BetaIrreducible24Expanded.m1300.bad = 948 := by decide +kernel

theorem row1300_window0 : Scalars.locatedWindow BetaIrreducible24Expanded.m1300.bad beta1betaModes.m1300.bad row1300_addresses 0 100 = true := by decide +kernel

theorem row1300_window1 : Scalars.locatedWindow BetaIrreducible24Expanded.m1300.bad beta1betaModes.m1300.bad row1300_addresses 100 100 = true := by decide +kernel

theorem row1300_window2 : Scalars.locatedWindow BetaIrreducible24Expanded.m1300.bad beta1betaModes.m1300.bad row1300_addresses 200 87 = true := by decide +kernel

theorem row1300_window3 : Scalars.locatedWindow BetaIrreducible24Expanded.m1300.bad beta1betaModes.m1300.bad row1300_addresses 287 70 = true := by decide +kernel

theorem row1300_window4 : Scalars.locatedWindow BetaIrreducible24Expanded.m1300.bad beta1betaModes.m1300.bad row1300_addresses 357 59 = true := by decide +kernel

theorem row1300_window5 : Scalars.locatedWindow BetaIrreducible24Expanded.m1300.bad beta1betaModes.m1300.bad row1300_addresses 416 53 = true := by decide +kernel

theorem row1300_window6 : Scalars.locatedWindow BetaIrreducible24Expanded.m1300.bad beta1betaModes.m1300.bad row1300_addresses 469 48 = true := by decide +kernel

theorem row1300_window7 : Scalars.locatedWindow BetaIrreducible24Expanded.m1300.bad beta1betaModes.m1300.bad row1300_addresses 517 44 = true := by decide +kernel

theorem row1300_window8 : Scalars.locatedWindow BetaIrreducible24Expanded.m1300.bad beta1betaModes.m1300.bad row1300_addresses 561 41 = true := by decide +kernel

theorem row1300_window9 : Scalars.locatedWindow BetaIrreducible24Expanded.m1300.bad beta1betaModes.m1300.bad row1300_addresses 602 39 = true := by decide +kernel

theorem row1300_window10 : Scalars.locatedWindow BetaIrreducible24Expanded.m1300.bad beta1betaModes.m1300.bad row1300_addresses 641 36 = true := by decide +kernel

theorem row1300_window11 : Scalars.locatedWindow BetaIrreducible24Expanded.m1300.bad beta1betaModes.m1300.bad row1300_addresses 677 35 = true := by decide +kernel

theorem row1300_window12 : Scalars.locatedWindow BetaIrreducible24Expanded.m1300.bad beta1betaModes.m1300.bad row1300_addresses 712 33 = true := by decide +kernel

theorem row1300_window13 : Scalars.locatedWindow BetaIrreducible24Expanded.m1300.bad beta1betaModes.m1300.bad row1300_addresses 745 32 = true := by decide +kernel

theorem row1300_window14 : Scalars.locatedWindow BetaIrreducible24Expanded.m1300.bad beta1betaModes.m1300.bad row1300_addresses 777 30 = true := by decide +kernel

theorem row1300_window15 : Scalars.locatedWindow BetaIrreducible24Expanded.m1300.bad beta1betaModes.m1300.bad row1300_addresses 807 29 = true := by decide +kernel

theorem row1300_window16 : Scalars.locatedWindow BetaIrreducible24Expanded.m1300.bad beta1betaModes.m1300.bad row1300_addresses 836 28 = true := by decide +kernel

theorem row1300_window17 : Scalars.locatedWindow BetaIrreducible24Expanded.m1300.bad beta1betaModes.m1300.bad row1300_addresses 864 28 = true := by decide +kernel

theorem row1300_window18 : Scalars.locatedWindow BetaIrreducible24Expanded.m1300.bad beta1betaModes.m1300.bad row1300_addresses 892 27 = true := by decide +kernel

theorem row1300_window19 : Scalars.locatedWindow BetaIrreducible24Expanded.m1300.bad beta1betaModes.m1300.bad row1300_addresses 919 26 = true := by decide +kernel

theorem row1300_window20 : Scalars.locatedWindow BetaIrreducible24Expanded.m1300.bad beta1betaModes.m1300.bad row1300_addresses 945 3 = true := by decide +kernel

theorem row1300 : Scalars.Receipt GateBits.models[3]! 1300 beta1betaModes.m1300.bad :=
  Scalars.receipt (m := GateBits.models[3]!) (r := BetaIrreducible24Modes.m1300) (expanded := BetaIrreducible24Expanded.m1300.bad)
    (ids := BetaPrefixes.p331) (addresses := row1300_addresses)
    (by decide +kernel) (by decide +kernel) BetaScalarPrefixes.p331 BetaIrreducible24Book.complete1300
    (by decide +kernel) (Scalars.located_of_windows (by have h := (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join row1300_window0 row1300_window1) row1300_window2) row1300_window3) row1300_window4) row1300_window5) row1300_window6) row1300_window7) row1300_window8) row1300_window9) row1300_window10) row1300_window11) row1300_window12) row1300_window13) row1300_window14) row1300_window15) row1300_window16) row1300_window17) row1300_window18) row1300_window19) row1300_window20); rw [row1300_length]; exact h))

def row1302_addresses : Array Nat := (wordBlock 8 60 0x8f8e8d8c8b7c7b7a797877767574737271706f605f5e5d5c5756555431302f2e2d2c2b2a2928272625241d1c1b1a19180f0e09080706050403020100 ++
      wordBlock 8 60 0x878883847f80898a858681827d7e6e6c6d6a6b5b5a595851504d4c494853524f4e4b4a474622231f1e212017160d0c0b0a0302010005049493929190 ++
      wordBlock 8 60 0x99a09f98979e9d96956765666968636461623f3e45443d3c43423b3a41403938373635343332151413121110010005040302b6b5b4b3b2aeadb1b0af ++
      wordBlock 8 15 0xaaa9a8a7a6a5a4a3acab9c9ba2a19a).toArray

theorem row1302_length : List.length BetaIrreducible13Expanded.m1302.bad = 195 := by decide +kernel

theorem row1302_window0 : Scalars.locatedWindow BetaIrreducible13Expanded.m1302.bad beta1betaModes.m1302.bad row1302_addresses 0 100 = true := by decide +kernel

theorem row1302_window1 : Scalars.locatedWindow BetaIrreducible13Expanded.m1302.bad beta1betaModes.m1302.bad row1302_addresses 100 95 = true := by decide +kernel

theorem row1302 : Scalars.Receipt GateBits.models[3]! 1302 beta1betaModes.m1302.bad :=
  Scalars.receipt (m := GateBits.models[3]!) (r := BetaIrreducible13Modes.m1302) (expanded := BetaIrreducible13Expanded.m1302.bad)
    (ids := BetaPrefixes.p33) (addresses := row1302_addresses)
    (by decide +kernel) (by decide +kernel) BetaScalarPrefixes.p33 BetaIrreducible13Book.complete1302
    (by decide +kernel) (Scalars.located_of_windows (by have h := (Scalars.locatedWindow_join row1302_window0 row1302_window1); rw [row1302_length]; exact h))

end Seven.GateSheet.BetaScalarReceipts20
