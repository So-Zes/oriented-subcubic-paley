module

public import Draft.Core.GateRowsData.alpha1betaModesPart5
public import Draft.Core.GateRowsData.beta1betaModesPart4
public import Draft.Core.GateTransferReceipt

@[expose] public section

/-! # Rule maps and permuted exception indices on the printed elementary gate -/

namespace Seven.GateSheet.beta1betaTransfers6

open GateBits

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def row338_addresses : Array Nat := (wordBlock 11 60 0x6652bac1b0c9015096f3e390b3eeb657ea534619249a6911da68b82819401734d9a3d27dcc4b589b179d8b4f6f70de41aeb89d0e648302a45292534a8954c0e91cb998f41579cdd960cf6afb3eac135e4c4e0 ++
      wordBlock 11 60 0x84d09df3c8a7d122d72bbb9b4fca4e4057b33b97548f946d55f5491a95251793c195af56443239051d67fd0ba3ad263c52ca614ca9a34a8f2e79d5cc3a6ce166ab869ad10196d82a78bba824955f3056bb445 ++
      wordBlock 11 60 0x6cb13db4c51746dbe314548d6b817ed178b341dcbcf7a8ebd2b9af5ae92d1cec609855219450f87ecd2aeb3a8452e1d24c68cd4e98abb78753e6224558d0eba65c6c8dcebe664708ff516a6457ae35e2c2c25 ++
      wordBlock 11 60 0x8fb0258bb5190cd4a43d44632c8aa941883306aae566a154be873bd7df3728832c6bcda29cbc0a24f0a89b316d5611ea373b1cf769fb967ccd8de5449aff131ce45d80935274cef85f0c218be9a92fdaabb5f ++
      wordBlock 11 60 0xb130b9baad976b0d9db438ad4b6d8e35387703ac0baa7fb30214b4b6ed1ea1956b908ef1f74dba190f60f3c796d0aa623d07b501e795377c33e1bf4d07c53e9bfd026acfae4954b884d85fbcabab30b200434 ++
      wordBlock 11 60 0x660e4a5633767ed15a73df814b6240cf5a83502b4b1a8e34a2a33897d925a08afc7874560bba77f72f6144f6a873617f3c4a3306d82bc9a4b07da3b748e70b61accf9fb0728db5a964d91e5c4ab00db1e745b ++
      wordBlock 11 60 0x5c2c6eb6c0b63f5c990d77666ce1a058668358da33d7802b56394eca555918a3e5a1300e95d2ea634ce9aaed63b5be07b2baf8cd59e58c688ece78d3b698f6e042d78f73ce9ed686fac59c44935e2c7ab8410 ++
      wordBlock 11 60 0x97d39ac3d65760de9c232771753e09d54720e6d84d888bedb5d4bcf5a51865fce7b1559dd92da6f8e1d7c50d654e32a8414722e89b93ad7a2b52324659933aac6b11a70ed1c03bf8a6f4e33c6a8db1be2b4bc ++
      wordBlock 11 60 0x59b45aa8d267292cdcd2ec6a9406b7357a42d75b04b7676d9dd03fa8a12eaaf42374349e62b436e0eb1ff46399158615b717ff589bbb508a51a62c38164ae2aa6c1271b54dc7393ab6e5672b6b750f3568c5a ++
      wordBlock 11 60 0x614c396e2e79a6ba57bd7a602d6dfaacf941482ab57b60ee7e714219d0c2d87cf0620b76474a26b929653ca96ccbc17db36ab12bd823627f0b4258d24ab55f5843a69c909275b0d9e8c4d8c2df92f452833f0 ++
      wordBlock 11 60 0x6dcb4e60d8b99b0f994bba5f4cb9ac3be883446bac16886cbde43a57992ee71bd2994f598934d6f0f723e53eb1f0ce6747e7bcde6c83b8932b917b3006b2fcd6749e93b47eaad7967312d833999c3081a145c ++
      wordBlock 11 60 0x2509bcfb0cc14cb0453ac221881486a0688d121ec2d68e93b571383772f9244cd29f90367f2e364cfb61e54e88ebfdc7bc57e326e6f51a83b471e34df7e8fe5fe477805019f02e891b28681aef64142296c8c ++
      wordBlock 11 60 0x14a57d211e4068239102ab5582611489f36c7f0682351084710f2a6056abcc207525c6213ea7e27865c8ba234583545d8ec3567a8f48f22f89a0332812086f4e38e935a1ace003131866d4f0264c018493a6e ++
      wordBlock 11 60 0x287f88ca180d855cef8bc0127b4f62a90c4544931f72ce4e4e694d4548d8b124400e9681600b4c82a0dc8853409a539a8210c69525248498938439a620c445082500645952a0560067812b25704e9844a153 ++
      wordBlock 11 60 0x52e52cdf1c82d8a649627827ea6d4f83b0229e95b2b719a3f4b010a2d0a25049d041e838bb1772f29753ca511fc42d019e53fa828e991542a744ea9d722c858c29562b4660ec89b154b30ed80d3e019c9522d ++
      wordBlock 11 60 0x49291525a4d53077927a5353473120a8858aa3164aca34468cd21f241a770498a457eaed65a954e491d3b2774348710e9254d84e002aa2026ae46890e328398b92a7560b19478e72e6a35488e82e8a4c6b16a ++
      wordBlock 11 60 0x106144a2a0839e6655d0470f4b20b1a9415e3ac770901e65f95a1241ee3f160102092374849343828091c96626e06c580e3224670e5211282a1c7281e28c81ce91ce3a875921ac351ca29481d85247694b270 ++
      wordBlock 11 60 0x3f23e81e874196328091f84f6ae0ac87920263d1923a0fa84d0a0000a04c96228b37e970398c84ea5612908911a2493689713a3ec218781463fcc6a3057c578840ac26a7094281c09c2047216e424a18a1240 ++
      wordBlock 11 60 0x506af0ad8ab3781ec8299146e2b8e307f0a4170342240d41c8ae18b0821dc6c016400a115e95d0f841cc923847a20029a190a81747697b43e4ac0822e4e81547517a436a74458580c08980786f3eaad44f0f8 ++
      wordBlock 11 60 0x3ba46c900910dc254621232fe6c13595225a288801304028c49b20427613c410b12265c0cf23f28672c8a0b328878cfd8cf4f8a955707013460caa8a030e284c487e15a658b48d40b6194388400ec35c0a9ff ++
      wordBlock 11 60 0x6c1b46180e3e69a95995036a0e82104809a500e4a3e0426a0110253d697c7792124498c1985f0bc2f8051ee4c4aa8a61b106e7d07c83c37005c2204a27470d1d99d33e0040ea2b1ec9c5231f10983890616d ++
      wordBlock 11 60 0x2e2008591e21e088478a220703d1141543f411481a342c20a81a863180030f7a655625387a9820720f82310f32a12c9e9c447807c1f92f36e8bc54818374b1c1011834285d33864564a003482e35c0c0a7a25 ++
      wordBlock 11 60 0x1c05d45a8b623a6a88f1ac4cc9fc6e1333765907093e38a5ac478c22fa6bc8801a33482c440b72f069c17a555382288d08c54208c12057170010f0a5854051c8fa5e17a25862980364324c70d93260646f16f ++
      wordBlock 11 45 0x280b22e4031e64b2a8ca40bf25289c4c8c63026cc671314663686f8b45480a4f3aad3525241685a174020f425b5505286089c18e618da18a1a434cc80db).toArray

theorem row338_length : List.length (alpha1betaModes.m1087.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1087).kinds)) = 1425 := by decide +kernel

theorem row338_window0 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,4,2,3,1,6,5],[0,4,2,3,1,6,5]⟩ (stencil GateBits.models[10]! 1087).kinds (stencil GateBits.models[3]! 338).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1087.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1087).kinds)) beta1betaModes.m338.bad row338_addresses 0 100 = true := by decide +kernel

theorem row338_window1 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,4,2,3,1,6,5],[0,4,2,3,1,6,5]⟩ (stencil GateBits.models[10]! 1087).kinds (stencil GateBits.models[3]! 338).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1087.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1087).kinds)) beta1betaModes.m338.bad row338_addresses 100 100 = true := by decide +kernel

theorem row338_window2 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,4,2,3,1,6,5],[0,4,2,3,1,6,5]⟩ (stencil GateBits.models[10]! 1087).kinds (stencil GateBits.models[3]! 338).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1087.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1087).kinds)) beta1betaModes.m338.bad row338_addresses 200 87 = true := by decide +kernel

theorem row338_window3 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,4,2,3,1,6,5],[0,4,2,3,1,6,5]⟩ (stencil GateBits.models[10]! 1087).kinds (stencil GateBits.models[3]! 338).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1087.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1087).kinds)) beta1betaModes.m338.bad row338_addresses 287 70 = true := by decide +kernel

theorem row338_window4 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,4,2,3,1,6,5],[0,4,2,3,1,6,5]⟩ (stencil GateBits.models[10]! 1087).kinds (stencil GateBits.models[3]! 338).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1087.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1087).kinds)) beta1betaModes.m338.bad row338_addresses 357 59 = true := by decide +kernel

theorem row338_window5 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,4,2,3,1,6,5],[0,4,2,3,1,6,5]⟩ (stencil GateBits.models[10]! 1087).kinds (stencil GateBits.models[3]! 338).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1087.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1087).kinds)) beta1betaModes.m338.bad row338_addresses 416 53 = true := by decide +kernel

theorem row338_window6 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,4,2,3,1,6,5],[0,4,2,3,1,6,5]⟩ (stencil GateBits.models[10]! 1087).kinds (stencil GateBits.models[3]! 338).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1087.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1087).kinds)) beta1betaModes.m338.bad row338_addresses 469 48 = true := by decide +kernel

theorem row338_window7 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,4,2,3,1,6,5],[0,4,2,3,1,6,5]⟩ (stencil GateBits.models[10]! 1087).kinds (stencil GateBits.models[3]! 338).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1087.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1087).kinds)) beta1betaModes.m338.bad row338_addresses 517 44 = true := by decide +kernel

theorem row338_window8 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,4,2,3,1,6,5],[0,4,2,3,1,6,5]⟩ (stencil GateBits.models[10]! 1087).kinds (stencil GateBits.models[3]! 338).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1087.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1087).kinds)) beta1betaModes.m338.bad row338_addresses 561 41 = true := by decide +kernel

theorem row338_window9 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,4,2,3,1,6,5],[0,4,2,3,1,6,5]⟩ (stencil GateBits.models[10]! 1087).kinds (stencil GateBits.models[3]! 338).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1087.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1087).kinds)) beta1betaModes.m338.bad row338_addresses 602 39 = true := by decide +kernel

theorem row338_window10 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,4,2,3,1,6,5],[0,4,2,3,1,6,5]⟩ (stencil GateBits.models[10]! 1087).kinds (stencil GateBits.models[3]! 338).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1087.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1087).kinds)) beta1betaModes.m338.bad row338_addresses 641 36 = true := by decide +kernel

theorem row338_window11 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,4,2,3,1,6,5],[0,4,2,3,1,6,5]⟩ (stencil GateBits.models[10]! 1087).kinds (stencil GateBits.models[3]! 338).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1087.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1087).kinds)) beta1betaModes.m338.bad row338_addresses 677 35 = true := by decide +kernel

theorem row338_window12 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,4,2,3,1,6,5],[0,4,2,3,1,6,5]⟩ (stencil GateBits.models[10]! 1087).kinds (stencil GateBits.models[3]! 338).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1087.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1087).kinds)) beta1betaModes.m338.bad row338_addresses 712 33 = true := by decide +kernel

theorem row338_window13 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,4,2,3,1,6,5],[0,4,2,3,1,6,5]⟩ (stencil GateBits.models[10]! 1087).kinds (stencil GateBits.models[3]! 338).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1087.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1087).kinds)) beta1betaModes.m338.bad row338_addresses 745 32 = true := by decide +kernel

theorem row338_window14 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,4,2,3,1,6,5],[0,4,2,3,1,6,5]⟩ (stencil GateBits.models[10]! 1087).kinds (stencil GateBits.models[3]! 338).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1087.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1087).kinds)) beta1betaModes.m338.bad row338_addresses 777 30 = true := by decide +kernel

theorem row338_window15 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,4,2,3,1,6,5],[0,4,2,3,1,6,5]⟩ (stencil GateBits.models[10]! 1087).kinds (stencil GateBits.models[3]! 338).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1087.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1087).kinds)) beta1betaModes.m338.bad row338_addresses 807 29 = true := by decide +kernel

theorem row338_window16 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,4,2,3,1,6,5],[0,4,2,3,1,6,5]⟩ (stencil GateBits.models[10]! 1087).kinds (stencil GateBits.models[3]! 338).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1087.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1087).kinds)) beta1betaModes.m338.bad row338_addresses 836 28 = true := by decide +kernel

theorem row338_window17 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,4,2,3,1,6,5],[0,4,2,3,1,6,5]⟩ (stencil GateBits.models[10]! 1087).kinds (stencil GateBits.models[3]! 338).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1087.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1087).kinds)) beta1betaModes.m338.bad row338_addresses 864 28 = true := by decide +kernel

theorem row338_window18 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,4,2,3,1,6,5],[0,4,2,3,1,6,5]⟩ (stencil GateBits.models[10]! 1087).kinds (stencil GateBits.models[3]! 338).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1087.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1087).kinds)) beta1betaModes.m338.bad row338_addresses 892 27 = true := by decide +kernel

theorem row338_window19 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,4,2,3,1,6,5],[0,4,2,3,1,6,5]⟩ (stencil GateBits.models[10]! 1087).kinds (stencil GateBits.models[3]! 338).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1087.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1087).kinds)) beta1betaModes.m338.bad row338_addresses 919 26 = true := by decide +kernel

theorem row338_window20 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,4,2,3,1,6,5],[0,4,2,3,1,6,5]⟩ (stencil GateBits.models[10]! 1087).kinds (stencil GateBits.models[3]! 338).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1087.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1087).kinds)) beta1betaModes.m338.bad row338_addresses 945 25 = true := by decide +kernel

theorem row338_window21 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,4,2,3,1,6,5],[0,4,2,3,1,6,5]⟩ (stencil GateBits.models[10]! 1087).kinds (stencil GateBits.models[3]! 338).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1087.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1087).kinds)) beta1betaModes.m338.bad row338_addresses 970 25 = true := by decide +kernel

theorem row338_window22 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,4,2,3,1,6,5],[0,4,2,3,1,6,5]⟩ (stencil GateBits.models[10]! 1087).kinds (stencil GateBits.models[3]! 338).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1087.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1087).kinds)) beta1betaModes.m338.bad row338_addresses 995 24 = true := by decide +kernel

theorem row338_window23 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,4,2,3,1,6,5],[0,4,2,3,1,6,5]⟩ (stencil GateBits.models[10]! 1087).kinds (stencil GateBits.models[3]! 338).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1087.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1087).kinds)) beta1betaModes.m338.bad row338_addresses 1019 23 = true := by decide +kernel

theorem row338_window24 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,4,2,3,1,6,5],[0,4,2,3,1,6,5]⟩ (stencil GateBits.models[10]! 1087).kinds (stencil GateBits.models[3]! 338).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1087.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1087).kinds)) beta1betaModes.m338.bad row338_addresses 1042 23 = true := by decide +kernel

theorem row338_window25 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,4,2,3,1,6,5],[0,4,2,3,1,6,5]⟩ (stencil GateBits.models[10]! 1087).kinds (stencil GateBits.models[3]! 338).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1087.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1087).kinds)) beta1betaModes.m338.bad row338_addresses 1065 22 = true := by decide +kernel

theorem row338_window26 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,4,2,3,1,6,5],[0,4,2,3,1,6,5]⟩ (stencil GateBits.models[10]! 1087).kinds (stencil GateBits.models[3]! 338).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1087.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1087).kinds)) beta1betaModes.m338.bad row338_addresses 1087 22 = true := by decide +kernel

theorem row338_window27 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,4,2,3,1,6,5],[0,4,2,3,1,6,5]⟩ (stencil GateBits.models[10]! 1087).kinds (stencil GateBits.models[3]! 338).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1087.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1087).kinds)) beta1betaModes.m338.bad row338_addresses 1109 22 = true := by decide +kernel

theorem row338_window28 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,4,2,3,1,6,5],[0,4,2,3,1,6,5]⟩ (stencil GateBits.models[10]! 1087).kinds (stencil GateBits.models[3]! 338).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1087.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1087).kinds)) beta1betaModes.m338.bad row338_addresses 1131 21 = true := by decide +kernel

theorem row338_window29 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,4,2,3,1,6,5],[0,4,2,3,1,6,5]⟩ (stencil GateBits.models[10]! 1087).kinds (stencil GateBits.models[3]! 338).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1087.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1087).kinds)) beta1betaModes.m338.bad row338_addresses 1152 21 = true := by decide +kernel

theorem row338_window30 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,4,2,3,1,6,5],[0,4,2,3,1,6,5]⟩ (stencil GateBits.models[10]! 1087).kinds (stencil GateBits.models[3]! 338).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1087.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1087).kinds)) beta1betaModes.m338.bad row338_addresses 1173 20 = true := by decide +kernel

theorem row338_window31 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,4,2,3,1,6,5],[0,4,2,3,1,6,5]⟩ (stencil GateBits.models[10]! 1087).kinds (stencil GateBits.models[3]! 338).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1087.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1087).kinds)) beta1betaModes.m338.bad row338_addresses 1193 20 = true := by decide +kernel

theorem row338_window32 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,4,2,3,1,6,5],[0,4,2,3,1,6,5]⟩ (stencil GateBits.models[10]! 1087).kinds (stencil GateBits.models[3]! 338).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1087.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1087).kinds)) beta1betaModes.m338.bad row338_addresses 1213 20 = true := by decide +kernel

theorem row338_window33 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,4,2,3,1,6,5],[0,4,2,3,1,6,5]⟩ (stencil GateBits.models[10]! 1087).kinds (stencil GateBits.models[3]! 338).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1087.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1087).kinds)) beta1betaModes.m338.bad row338_addresses 1233 19 = true := by decide +kernel

theorem row338_window34 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,4,2,3,1,6,5],[0,4,2,3,1,6,5]⟩ (stencil GateBits.models[10]! 1087).kinds (stencil GateBits.models[3]! 338).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1087.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1087).kinds)) beta1betaModes.m338.bad row338_addresses 1252 19 = true := by decide +kernel

theorem row338_window35 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,4,2,3,1,6,5],[0,4,2,3,1,6,5]⟩ (stencil GateBits.models[10]! 1087).kinds (stencil GateBits.models[3]! 338).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1087.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1087).kinds)) beta1betaModes.m338.bad row338_addresses 1271 19 = true := by decide +kernel

theorem row338_window36 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,4,2,3,1,6,5],[0,4,2,3,1,6,5]⟩ (stencil GateBits.models[10]! 1087).kinds (stencil GateBits.models[3]! 338).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1087.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1087).kinds)) beta1betaModes.m338.bad row338_addresses 1290 19 = true := by decide +kernel

theorem row338_window37 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,4,2,3,1,6,5],[0,4,2,3,1,6,5]⟩ (stencil GateBits.models[10]! 1087).kinds (stencil GateBits.models[3]! 338).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1087.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1087).kinds)) beta1betaModes.m338.bad row338_addresses 1309 18 = true := by decide +kernel

theorem row338_window38 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,4,2,3,1,6,5],[0,4,2,3,1,6,5]⟩ (stencil GateBits.models[10]! 1087).kinds (stencil GateBits.models[3]! 338).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1087.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1087).kinds)) beta1betaModes.m338.bad row338_addresses 1327 18 = true := by decide +kernel

theorem row338_window39 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,4,2,3,1,6,5],[0,4,2,3,1,6,5]⟩ (stencil GateBits.models[10]! 1087).kinds (stencil GateBits.models[3]! 338).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1087.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1087).kinds)) beta1betaModes.m338.bad row338_addresses 1345 18 = true := by decide +kernel

theorem row338_window40 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,4,2,3,1,6,5],[0,4,2,3,1,6,5]⟩ (stencil GateBits.models[10]! 1087).kinds (stencil GateBits.models[3]! 338).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1087.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1087).kinds)) beta1betaModes.m338.bad row338_addresses 1363 18 = true := by decide +kernel

theorem row338_window41 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,4,2,3,1,6,5],[0,4,2,3,1,6,5]⟩ (stencil GateBits.models[10]! 1087).kinds (stencil GateBits.models[3]! 338).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1087.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1087).kinds)) beta1betaModes.m338.bad row338_addresses 1381 17 = true := by decide +kernel

theorem row338_window42 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,4,2,3,1,6,5],[0,4,2,3,1,6,5]⟩ (stencil GateBits.models[10]! 1087).kinds (stencil GateBits.models[3]! 338).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1087.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1087).kinds)) beta1betaModes.m338.bad row338_addresses 1398 17 = true := by decide +kernel

theorem row338_window43 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,4,2,3,1,6,5],[0,4,2,3,1,6,5]⟩ (stencil GateBits.models[10]! 1087).kinds (stencil GateBits.models[3]! 338).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1087.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1087).kinds)) beta1betaModes.m338.bad row338_addresses 1415 10 = true := by decide +kernel

theorem row338 : Transfer.Receipt (stencil GateBits.models[10]! 1087) (stencil GateBits.models[3]! 338)
    (alpha1betaModes.m1087.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1087).kinds)) beta1betaModes.m338.bad := by
  refine ⟨.restore ⟨2,5,3,1⟩,⟨[3,2,0,1,4,0],[0,4,2,3,1,6,5],[0,4,2,3,1,6,5]⟩,row338_addresses,by decide +kernel,by decide +kernel,Transfer.checked_windows ?_⟩
  have h := (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join row338_window0 row338_window1) row338_window2) row338_window3) row338_window4) row338_window5) row338_window6) row338_window7) row338_window8) row338_window9) row338_window10) row338_window11) row338_window12) row338_window13) row338_window14) row338_window15) row338_window16) row338_window17) row338_window18) row338_window19) row338_window20) row338_window21) row338_window22) row338_window23) row338_window24) row338_window25) row338_window26) row338_window27) row338_window28) row338_window29) row338_window30) row338_window31) row338_window32) row338_window33) row338_window34) row338_window35) row338_window36) row338_window37) row338_window38) row338_window39) row338_window40) row338_window41) row338_window42) row338_window43)
  rw [row338_length]
  exact h

end Seven.GateSheet.beta1betaTransfers6
