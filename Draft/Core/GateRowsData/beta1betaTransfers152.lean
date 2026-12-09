module

public import Draft.Core.GateRowsData.alpha1betaModesPart3
public import Draft.Core.GateRowsData.beta1betaModesPart0
public import Draft.Core.GateRowsData.beta1betaModesPart2
public import Draft.Core.GateRowsData.beta1betaModesPart3
public import Draft.Core.GateRowsData.beta1betaModesPart4
public import Draft.Core.GateTransferReceipt

@[expose] public section

/-! # Rule maps and permuted exception indices on the printed elementary gate -/

namespace Seven.GateSheet.beta1betaTransfers152

open GateBits

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def row4132_addresses : Array Nat := (wordBlock 10 60 0x60983601816318a6358b6399063d9164d92655946599761d86625886118557d5e5755c58d62585605956459d665bd735b9725c5705dd765d5795d1785fd7d5f97c5ed7a5b56c5a5685ad6a ++
      wordBlock 10 60 0x741d1739cf755d3751d2761d9759d76c1b16c9b36fdbe701c1711c5709c670dc76d9b76d1b56e5b86edba6f5bc661996699b68da2699a469da56a9ab6a1a96b9ac6bdad685a06719d6799f ++
      wordBlock 10 60 0x7e1f97e9fb7f9ff7f1fd8020180a038120581a0782a0b8220c8260d83a0f781e1789e37d9f7791e5799e77a1e97a9eb7b9f07bdf17b1ed7c9f37d1f5721c9729cb769dc76ddd779df731cd ++
      wordBlock 10 60 0x2709d21487210862449024893220892288b2308d23c8e20480208831ec7a1f47c1f87f1ac6d1a86c1cc721d0751d8771e4781bc6e1c4701685c16c5d18460188631946419c661a4681785f ++
      wordBlock 10 60 0x340d1338cf348d3350d52d8b72d0b52f8bf300c1308c3310c5320c6324c72e8bb2e0b92f0bd2b8af2c0b12c8b32a0a92a8ab2b0ad2789f280a1288a3290a5298a72509525897260992689b ++
      wordBlock 10 60 0x425084290b4310d4450f4410e4491339ce6394e4384e038ce23ecff3e8fe3f0fd405003acea3b0ed3a4e83c4ef3c0ee3ccf23d0f53e4f73e0f6330cd328cb358d7360d9368dc36cdd378df ++
      wordBlock 10 60 0x53150535515394f549535695856d5955155559574611946d1a4711d47d1e4d9374d1384d53949524485204892349d264ad294a9284bd2e4cd314c9304b12d40d02415044551445d1641d06 ++
      wordBlock 10 60 0xd425098270a0290a82b0b00d03c0c0381805814054170641a0741e06c1c0801f048130401100001008030100501807020090280b4f13d4e93b4f93f501415114550943519475214a5254b ++
      wordBlock 10 48 0x1545615c581645014851150530f83c0f43b13c4e0fc4010c41108441144611c491204c1344b128360dc380e43a0902208c210c0310bc2d0b8330c834).toArray

theorem row4132_length : List.length beta1betaModes.m2052.bad = 528 := by decide +kernel

theorem row4132_window0 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩ (stencil GateBits.models[3]! 2052).kinds (stencil GateBits.models[3]! 4132).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m2052.bad beta1betaModes.m4132.bad row4132_addresses 0 100 = true := by decide +kernel

theorem row4132_window1 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩ (stencil GateBits.models[3]! 2052).kinds (stencil GateBits.models[3]! 4132).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m2052.bad beta1betaModes.m4132.bad row4132_addresses 100 100 = true := by decide +kernel

theorem row4132_window2 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩ (stencil GateBits.models[3]! 2052).kinds (stencil GateBits.models[3]! 4132).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m2052.bad beta1betaModes.m4132.bad row4132_addresses 200 87 = true := by decide +kernel

theorem row4132_window3 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩ (stencil GateBits.models[3]! 2052).kinds (stencil GateBits.models[3]! 4132).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m2052.bad beta1betaModes.m4132.bad row4132_addresses 287 70 = true := by decide +kernel

theorem row4132_window4 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩ (stencil GateBits.models[3]! 2052).kinds (stencil GateBits.models[3]! 4132).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m2052.bad beta1betaModes.m4132.bad row4132_addresses 357 59 = true := by decide +kernel

theorem row4132_window5 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩ (stencil GateBits.models[3]! 2052).kinds (stencil GateBits.models[3]! 4132).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m2052.bad beta1betaModes.m4132.bad row4132_addresses 416 53 = true := by decide +kernel

theorem row4132_window6 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩ (stencil GateBits.models[3]! 2052).kinds (stencil GateBits.models[3]! 4132).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m2052.bad beta1betaModes.m4132.bad row4132_addresses 469 48 = true := by decide +kernel

theorem row4132_window7 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩ (stencil GateBits.models[3]! 2052).kinds (stencil GateBits.models[3]! 4132).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m2052.bad beta1betaModes.m4132.bad row4132_addresses 517 11 = true := by decide +kernel

theorem row4132 : Transfer.Receipt (stencil GateBits.models[3]! 2052) (stencil GateBits.models[3]! 4132)
    beta1betaModes.m2052.bad beta1betaModes.m4132.bad := by
  refine ⟨.reverse,⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩,row4132_addresses,by decide +kernel,by decide +kernel,Transfer.checked_windows ?_⟩
  have h := (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join row4132_window0 row4132_window1) row4132_window2) row4132_window3) row4132_window4) row4132_window5) row4132_window6) row4132_window7)
  rw [row4132_length]
  exact h

theorem row4134 : Transfer.Receipt (stencil GateBits.models[3]! 2028) (stencil GateBits.models[3]! 4134)
    beta1betaModes.m2028.bad beta1betaModes.m4134.bad :=
  ⟨.reverse,⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩,([]).toArray,
    by decide +kernel,by decide +kernel,by decide +kernel⟩

def row4140_addresses : Array Nat := (wordBlock 11 60 0x73ce6dcfb9572ce4dca3696d4db1b5b6d6dcdc5b7b706e4dcdba3756ced99b437a6f6df1c0b826fadfdbf3806ecdddbc37969ed39a8b506a6d49adb5d6b4d71afb616bcd81b1b656c4d91ab3576b0d65aa355 ++
      wordBlock 11 60 0x7b0f5deb3d5756ea9d6bac740e85d1ba474ae89d3ba6750ea5dcbb8776edddd3bd778f01df3c177eec1d7bae764ec5db3b5766ed1c4b8a718e2dc6b8e71ee41c8b92708e0dc2b8870ce1dcbb98732e75ce39a ++
      wordBlock 11 60 0x840f7df03e17c4f91f1bea7cefa1f4be57ccfadf63ff800fb5f73f37defc9f83f17e8fd9fabf77f2fe9fc3fb7f8ff9febcf79cf41e8bc5784f0de23c878ef19e53c9796f31e6bdb7baf71ef3da7b2f51e9bd2 ++
      wordBlock 11 60 0x23c468901272524ac919262504a89112c2484b49290f2224388811322a4488a1172324588c403809006014098150160340781102e0640d81d04a09c0f8210460a41582d05e0c41983506e0ec1c83d0861141f ++
      wordBlock 11 60 0x306600c115f2aa55cad95e2a8558ad15c2b0574ac96b2c258cb396a2c0588b316c2d0590b716d2d2594b79732e25c8b813e2804e89e13f2824ec9e9392664d4979382644d0971362604dc9891d23e46c9091c ++
      wordBlock 11 60 0x39873ce39c939a748ea1d33aa618c418431461cc4985316640ca19132a630cb18e324634cb98f32652ca514f29a538a61512a6540a9143284514a2147292518a41792f65d4bb9782f45d0bb17d2fe5f0bf181 ++
      wordBlock 11 60 0x4348650d9a635069cd4998332668cd99c33c674cf9a0342688d21a334a758ec1d73b26a8d61ae3686acd69af36a6c8d81b63706ccd89b73726e8de1be3806ecde9bf382708e21c338a740e51d1396738e31c8 ++
      wordBlock 11 60 0x3ba778f01df3c2788f19e43cc794f39e83d47a4f59ec3dc7c0f91ed3de7c4f99f83f87e4fe9f43ec7e8ff1f53ee7ecffa0040480501a0e4108490520f41284d05a0440c8310820540e83508a1442c8550ba18 ++
      wordBlock 11 60 0x4e098130a624c898d32a6646c8cd1923146a8d11ba384728e91622845c8bd1822d4528a915a3e47e90120a4548890921a4a49291d25a484989191da3c47a8710ea1e43e88110a2244689112a2644e768ed9dc ++
      wordBlock 11 60 0x542a8d522a9556aa1552a754cab156aae51ea394a290522a4949a9852aa594ba9b538a654d2a053ca7d4ea5c4b29612ea5a4b69792fa4d49c95d29a514a493d2a2504aa95933a684d69a93626e4da9bd34a71 ++
      wordBlock 11 60 0x566ad95aabf578af55c2be576add5caba5a4b4d612c3588b2163ac558cb3565acc594b3d672c95a0b4541284506a1943a85512a2145a8a51aa313b2724e69dd3a2754f69e13ca7a4fa9f13f27f502a0152aa2 ++
      wordBlock 11 60 0x5b4b616cadd5b6b716f2df5c0b85712e35c8b9574ae65ceba175aea61ac3987b0b620c31782f15eabc979af45ecbdd7c2f95fcbe97dafc5fabfd80301606c198130460ac298430960eb05602af562ac1592b4 ++
      wordBlock 11 60 0x634c6d8e31d63cc7d90323648c859132564cc9d94329654cad9632d65ccbd98331664ccd9a33566ccdd9c339676ce99e33d67ccfda0341684d0da234568cd1da4349694d31a5b4d5debb976aec5a8b556b2d7 ++
      wordBlock 11 60 0xa4154298560b015c2c8320740f01a0330760f41a82e06c0bc1b8300700a8160310720ac168000080180100100a01c0180e0140300400f0160340481002c0480a01102e04c0ab12622c4d8a31562cc658bb18 ++
      wordBlock 11 60 0xe21f8420740ec1fc428750ee1e84007810c1ec4087910e1f04107d1060680d81c03c0740f820042090110250460a01302904e0600c8400841101f0410861141f84808c1242384e0a01282604f0a212c26854 ++
      wordBlock 11 60 0x1522a8540a213c2804e0a313e2844e8a714a2985205e0c017c308620c6198320670ca1a0350690d61682d85c0ba2284408b1122404908c11c2444988d11e2504b09512e2604d0991361c83606e0e01cc3686f ++
      wordBlock 11 60 0x17a2b0568ae15e2c0590b11662d05a8e61d039c748ea1d83ac768c417c300610c517e304618c6190328660c719232c668ce1a033c688e11aa3806a0e21a43586e0e31a635c6e8df1ca3646d8de1c83606d0ab ++
      wordBlock 11 39 0x3f8800ff2024088410420c40c8490520e4288610b21a3b8780ef1e23cc7a8f21e83ec7e8f71f23e87e0f61f02d85c0b71722e85e0bb).toArray

theorem row4140_length : List.length beta1betaModes.m2034.bad = 1059 := by decide +kernel

theorem row4140_window0 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩ (stencil GateBits.models[3]! 2034).kinds (stencil GateBits.models[3]! 4140).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m2034.bad beta1betaModes.m4140.bad row4140_addresses 0 100 = true := by decide +kernel

theorem row4140_window1 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩ (stencil GateBits.models[3]! 2034).kinds (stencil GateBits.models[3]! 4140).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m2034.bad beta1betaModes.m4140.bad row4140_addresses 100 100 = true := by decide +kernel

theorem row4140_window2 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩ (stencil GateBits.models[3]! 2034).kinds (stencil GateBits.models[3]! 4140).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m2034.bad beta1betaModes.m4140.bad row4140_addresses 200 87 = true := by decide +kernel

theorem row4140_window3 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩ (stencil GateBits.models[3]! 2034).kinds (stencil GateBits.models[3]! 4140).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m2034.bad beta1betaModes.m4140.bad row4140_addresses 287 70 = true := by decide +kernel

theorem row4140_window4 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩ (stencil GateBits.models[3]! 2034).kinds (stencil GateBits.models[3]! 4140).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m2034.bad beta1betaModes.m4140.bad row4140_addresses 357 59 = true := by decide +kernel

theorem row4140_window5 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩ (stencil GateBits.models[3]! 2034).kinds (stencil GateBits.models[3]! 4140).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m2034.bad beta1betaModes.m4140.bad row4140_addresses 416 53 = true := by decide +kernel

theorem row4140_window6 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩ (stencil GateBits.models[3]! 2034).kinds (stencil GateBits.models[3]! 4140).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m2034.bad beta1betaModes.m4140.bad row4140_addresses 469 48 = true := by decide +kernel

theorem row4140_window7 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩ (stencil GateBits.models[3]! 2034).kinds (stencil GateBits.models[3]! 4140).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m2034.bad beta1betaModes.m4140.bad row4140_addresses 517 44 = true := by decide +kernel

theorem row4140_window8 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩ (stencil GateBits.models[3]! 2034).kinds (stencil GateBits.models[3]! 4140).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m2034.bad beta1betaModes.m4140.bad row4140_addresses 561 41 = true := by decide +kernel

theorem row4140_window9 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩ (stencil GateBits.models[3]! 2034).kinds (stencil GateBits.models[3]! 4140).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m2034.bad beta1betaModes.m4140.bad row4140_addresses 602 39 = true := by decide +kernel

theorem row4140_window10 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩ (stencil GateBits.models[3]! 2034).kinds (stencil GateBits.models[3]! 4140).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m2034.bad beta1betaModes.m4140.bad row4140_addresses 641 36 = true := by decide +kernel

theorem row4140_window11 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩ (stencil GateBits.models[3]! 2034).kinds (stencil GateBits.models[3]! 4140).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m2034.bad beta1betaModes.m4140.bad row4140_addresses 677 35 = true := by decide +kernel

theorem row4140_window12 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩ (stencil GateBits.models[3]! 2034).kinds (stencil GateBits.models[3]! 4140).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m2034.bad beta1betaModes.m4140.bad row4140_addresses 712 33 = true := by decide +kernel

theorem row4140_window13 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩ (stencil GateBits.models[3]! 2034).kinds (stencil GateBits.models[3]! 4140).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m2034.bad beta1betaModes.m4140.bad row4140_addresses 745 32 = true := by decide +kernel

theorem row4140_window14 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩ (stencil GateBits.models[3]! 2034).kinds (stencil GateBits.models[3]! 4140).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m2034.bad beta1betaModes.m4140.bad row4140_addresses 777 30 = true := by decide +kernel

theorem row4140_window15 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩ (stencil GateBits.models[3]! 2034).kinds (stencil GateBits.models[3]! 4140).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m2034.bad beta1betaModes.m4140.bad row4140_addresses 807 29 = true := by decide +kernel

theorem row4140_window16 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩ (stencil GateBits.models[3]! 2034).kinds (stencil GateBits.models[3]! 4140).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m2034.bad beta1betaModes.m4140.bad row4140_addresses 836 28 = true := by decide +kernel

theorem row4140_window17 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩ (stencil GateBits.models[3]! 2034).kinds (stencil GateBits.models[3]! 4140).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m2034.bad beta1betaModes.m4140.bad row4140_addresses 864 28 = true := by decide +kernel

theorem row4140_window18 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩ (stencil GateBits.models[3]! 2034).kinds (stencil GateBits.models[3]! 4140).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m2034.bad beta1betaModes.m4140.bad row4140_addresses 892 27 = true := by decide +kernel

theorem row4140_window19 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩ (stencil GateBits.models[3]! 2034).kinds (stencil GateBits.models[3]! 4140).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m2034.bad beta1betaModes.m4140.bad row4140_addresses 919 26 = true := by decide +kernel

theorem row4140_window20 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩ (stencil GateBits.models[3]! 2034).kinds (stencil GateBits.models[3]! 4140).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m2034.bad beta1betaModes.m4140.bad row4140_addresses 945 25 = true := by decide +kernel

theorem row4140_window21 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩ (stencil GateBits.models[3]! 2034).kinds (stencil GateBits.models[3]! 4140).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m2034.bad beta1betaModes.m4140.bad row4140_addresses 970 25 = true := by decide +kernel

theorem row4140_window22 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩ (stencil GateBits.models[3]! 2034).kinds (stencil GateBits.models[3]! 4140).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m2034.bad beta1betaModes.m4140.bad row4140_addresses 995 24 = true := by decide +kernel

theorem row4140_window23 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩ (stencil GateBits.models[3]! 2034).kinds (stencil GateBits.models[3]! 4140).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m2034.bad beta1betaModes.m4140.bad row4140_addresses 1019 23 = true := by decide +kernel

theorem row4140_window24 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩ (stencil GateBits.models[3]! 2034).kinds (stencil GateBits.models[3]! 4140).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m2034.bad beta1betaModes.m4140.bad row4140_addresses 1042 17 = true := by decide +kernel

theorem row4140 : Transfer.Receipt (stencil GateBits.models[3]! 2034) (stencil GateBits.models[3]! 4140)
    beta1betaModes.m2034.bad beta1betaModes.m4140.bad := by
  refine ⟨.reverse,⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩,row4140_addresses,by decide +kernel,by decide +kernel,Transfer.checked_windows ?_⟩
  have h := (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join row4140_window0 row4140_window1) row4140_window2) row4140_window3) row4140_window4) row4140_window5) row4140_window6) row4140_window7) row4140_window8) row4140_window9) row4140_window10) row4140_window11) row4140_window12) row4140_window13) row4140_window14) row4140_window15) row4140_window16) row4140_window17) row4140_window18) row4140_window19) row4140_window20) row4140_window21) row4140_window22) row4140_window23) row4140_window24)
  rw [row4140_length]
  exact h

theorem row4158 : Transfer.Receipt (stencil GateBits.models[3]! 2026) (stencil GateBits.models[3]! 4158)
    beta1betaModes.m2026.bad beta1betaModes.m4158.bad :=
  ⟨.reverse,⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩,(wordBlock 6 54 0x69b71d5d665855441149338f30d0420c01461c424a2c8d35cb3b2dbafc31aab9e4966a688a38217de).toArray,
    by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem row4388 : Transfer.Receipt (stencil GateBits.models[1]! 1585) (stencil GateBits.models[3]! 4388)
    alpha1betaModes.m1585.bad beta1betaModes.m4388.bad :=
  ⟨.restore ⟨0,4,1,0⟩,⟨[1,0,2,3,0,4],[4,0,2,3,1,5],[1,4,2,3,0,5]⟩,(wordBlock 7 60 0x363c58a1211563c0943de5b769bbab49a85db41e4f5739d2eb32949e45a90a04c911e7711cfdc64c17b668ce1c18145f3d8a04002 ++
      wordBlock 7 60 0x1a32a42b468ce26fc334bbf978c4e8b0b144f5b7729961ca8edcedf79bafad78cc721d3860b8806549922238349d3a086191bf63f).toArray,
    by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem row4390 : Transfer.Receipt (stencil GateBits.models[1]! 1603) (stencil GateBits.models[3]! 4390)
    alpha1betaModes.m1603.bad beta1betaModes.m4390.bad :=
  ⟨.restore ⟨0,4,1,0⟩,⟨[1,0,2,3,0,4],[4,0,2,3,1,5],[1,4,2,3,0,5]⟩,(wordBlock 5 27 0x2923231676b9e58c8d59d119be2d0d0440).toArray,
    by decide +kernel,by decide +kernel,by decide +kernel⟩

end Seven.GateSheet.beta1betaTransfers152
