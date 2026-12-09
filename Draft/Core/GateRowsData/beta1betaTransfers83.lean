module

public import Draft.Core.GateRowsData.beta1betaModesPart0
public import Draft.Core.GateRowsData.beta1betaModesPart1
public import Draft.Core.GateRowsData.beta1betaModesPart3
public import Draft.Core.GateRowsData.beta1betaModesPart4
public import Draft.Core.GateTransferReceipt

@[expose] public section

/-! # Rule maps and permuted exception indices on the printed elementary gate -/

namespace Seven.GateSheet.beta1betaTransfers83

open GateBits

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def row3001_addresses : Array Nat := (wordBlock 9 60 0x793cdf6f87cbb5dcf47abf1ff0177bc1e2fa7ebf9ecf7823a1d2ea75bb1ccde6fb49a6e16cb69b0db6e375c6e468345a8d572b9dc4d66bb8198cd65b399ec663b2192ca ++
      wordBlock 9 60 0x27940944d2613896522c968a6512b10c883e1f91c90391e0f4763a201048a462112470371b4522b1b864362f058343a1f138c472110983c2a17128cc6a21118b40a0700 ++
      wordBlock 9 60 0x4ba61229247a41149a4b2090686439f8fe753b1dd00813c1e4f488449ecf87d42214e4733a1c0e26e379a8d6623199cd05d3017cc25e32194d86d331a4b65c2a154ae58 ++
      wordBlock 9 60 0x10100203000140c070430d88c56030584be59ad172ba592c170bc5eadd6ab657afd76b1562b55caa4e2754aa65028942a3522a1529e4fa6d56a74ca351c954a22d1893 ++
      wordBlock 9 45 0x31180c866341a8b05a2b150b85e27140844423120944c290e878381b0f88026170c0502a120c8682c0a058301c0f048342011).toArray

theorem row3001_length : List.length beta1betaModes.m2541.bad = 285 := by decide +kernel

theorem row3001_window0 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 2541).kinds (stencil GateBits.models[3]! 3001).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m2541.bad beta1betaModes.m3001.bad row3001_addresses 0 100 = true := by decide +kernel

theorem row3001_window1 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 2541).kinds (stencil GateBits.models[3]! 3001).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m2541.bad beta1betaModes.m3001.bad row3001_addresses 100 100 = true := by decide +kernel

theorem row3001_window2 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 2541).kinds (stencil GateBits.models[3]! 3001).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m2541.bad beta1betaModes.m3001.bad row3001_addresses 200 85 = true := by decide +kernel

theorem row3001 : Transfer.Receipt (stencil GateBits.models[3]! 2541) (stencil GateBits.models[3]! 3001)
    beta1betaModes.m2541.bad beta1betaModes.m3001.bad := by
  refine ⟨.reverse,⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩,row3001_addresses,by decide +kernel,by decide +kernel,Transfer.checked_windows ?_⟩
  have h := (Transfer.window_join (Transfer.window_join row3001_window0 row3001_window1) row3001_window2)
  rw [row3001_length]
  exact h

def row3002_addresses : Array Nat := (wordBlock 11 60 0x88706a1ac3688d1162444488f1262a4558bb17a0941384308a1642d8790f62644d8cd06e2fc1482d0ba2744f8ad15e3046182f06211c2485f0c21f43f81b0460840e81f026054088170320140380901603407 ++
      wordBlock 11 60 0x93d27e54caa9732ea60cc28dd1c238c6d8df1961a42b82b18e324198b912e2543186518a19c2584d14228c588b319e3446983907613c2886f0e2204418d507a294538b516e35c6c83f08214c2a8730ea1dc42 ++
      wordBlock 11 60 0x9632ca5dcbc9873123e48e91f316634728e720a41c9392924a4ac9692f28e524b39692f65f49c93b2d65b47d95d31e644768ef21643487931266534a796f2e25fcc08fd2be3ac848f12a264cca8f31ea44489 ++
      wordBlock 11 60 0x9a946a6c4d99c9396794f39f53ee8550ba194728ed24a4b33e89cd5a3735e84cda9b73aa75cf49eb3f27ed0da1d47a8fd26a4f1ee55cac91522e464ad9031d25149a93723652ccb9991fe4049092328250cb0 ++
      wordBlock 11 60 0x30c5f4c717e30e63668514a2b3fa80d169ad43e734e7a0540e8950499b33a6ecde9bf372704e19d93b67b4f79ff40288511a4148668d05a0d3a274cee9df34a69ce29c73c278cf89f341e84517a3146691523 ++
      wordBlock 11 60 0x3546a4d59a731e6b8de1bb3266e8da99432a6c8cc99a33866cd19a43446b4e1192320660d81b1340684d99b434a67cdf9c12f85c4c018a3185ccbb9742ea5d8c2972312610c09823065ecbc1792f462cc417f ++
      wordBlock 11 60 0x3ce738f21e63c478cf29c33d87c8ef9ea3e2784ea1e038a754f81c738c724e41da3a2748e81d63ae7bcec9ee398734f99f43ea7d8e99cb39e710f69e932c674d79bd34c65ccf1b636e6f8dc1b9380644d61a8 ++
      wordBlock 11 60 0x42c7e1079f94228c1052223fa7ecfe21e45682d1022342a861012003fe7f901a0143684d0a20e4207e90920d41082512a2642e86503a1d43e8691923346a8d11b2374588b51722f3d676cee1dd3bc7a0e51d8 ++
      wordBlock 11 60 0x4ac95d2e25e4d690131a5a4d49052324248e9511c23e49e941292514a690d222694929212524b4c49551d23b478915262604728fd26a4e4ca99933a6847a9752fa0c448819022054388c5139f74548a114a21 ++
      wordBlock 11 60 0x506a1944a8b4e09c5392754e69d1482805189d93ba78522a514226d5369bd4fa8151a9e53d27b534a754f2824fa9f942a8751ca3d3e2924dca7150288514a85512a554caa153aa9554aad562644b69852c259 ++
      wordBlock 11 60 0x58cb1d642dc5beac562ae15c6ba15f2bb578af55fac05d8b75572cc5c4acd672c9594b2d6f2e45d2ba960aed59aad167ae05caac9612c35a4b4d6a2d55acb5d6c2d95b4b6d36295548a594ba985469fd49a99 ++
      wordBlock 11 60 0x60ec2184b17630c6591b2464accd9a33567ed01a0b4b698d357baf85f2be97dafc5fac2d8530c61ac698db1c650c9993b2966ccdd9c342686d11772ef5e0b4157ae656aad95baeb560b9d5c2b9574ab5622d1 ++
      wordBlock 11 60 0x6c6d99b3b6c6eededbfb4e6b2ca98331265ccbd7f2ff600c058130f620c458eb1e63ecad9632d672ce99db4568cd1d78af25e6c398b303608c1589b1462ac8190b22660cc59933c67acf9a4349694bd17aaf6 ++
      wordBlock 11 60 0x76ee35c8b9c73ae25ccb9a73ce8dd23a875ae0dc73926e4d81a7b656d6d85b83716a8d79afb686dade1be3806a2d6dae3736acdb9a93696dede5beb816a6d75ba3576a0d69b53756ecde9bf3826b0d91aab62 ++
      wordBlock 11 60 0x796f31e83d47b0f09eebde7d4fadf8bc379af45eabdf778ee5dd3bb770ef5df397764e61c2bb0762e21d13ac72ae59cfba5752ebdc3b8f728ecdc53ae708e19c9ba074cea9da3b5716e41cdbb6718e85d3bab ++
      wordBlock 11 60 0xc0580101705e00c03813046ff200bff800fedfebfe7f4fd9fbbf47f0fe5fabdc7cefa1e0be97b2f19f23ca7b4f6df73f2790f39e93d67c2f89f63c47defcde4bcf7a6f5df1be6780fb5e2bc77c0f95f83bf ++
      wordBlock 11 60 0xea1d82b85b0c61902a8580ba0240700b014030068190340941301001e06c0e02904e0b01402a0560000a0300620c80901103e0741101e0400841682e0080e01c83702a004028330680d41d0080760601b024 ++
      wordBlock 11 60 0x126254500a514c2a44d0961422702b0590e01702605e0ce0f430843088114238460a41bc3584e09e1342805109412c3405a0c4120248650cc1b03905f0a61501e06a0e21801f04007e1082086d0d21b839874 ++
      wordBlock 11 60 0x1b03686d8bf190344680cb1803045a08510c2743c08713e29040880104210418a816225c5509b1142784c0990ee2445608f11c22044892116230468941202ac5107a0f229c5187d0f61f03f07f15e2c0568ae ++
      wordBlock 11 60 0x1ec3f86f0ee1da44c820e61d039c748ea1ee4208490520c3f0778f11f03e48a9172303c87a0bb1742f85e0bd166330668ce1883146a8d41922dc5b0c61642d45c8b819e30c610ca18e3706e8d21a63586b8d9 ++
      wordBlock 11 60 0x2864809094024c4b89f13f2604f09e93426a4d89b9382724ec9d1222844bc9894128848c921272164288a10d21c43c8811122c4007f9122063e8838eb1fa404761021e03cc860df1c0384710e31ea3ec720e5 ++
      wordBlock 11 60 0x2ca520a3147292528a916d2de52ca61532b2568ad94529a538b015f2cc554ab95c2ba53cb816e2bc584b11632c859cb41692d45acb61562b0540a89542584b4959322504648d11d23846c8f11f24a4cc9492a).toArray

theorem row3002_length : List.length beta1betaModes.m2568.bad = 1320 := by decide +kernel

theorem row3002_window0 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 2568).kinds (stencil GateBits.models[3]! 3002).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m2568.bad beta1betaModes.m3002.bad row3002_addresses 0 100 = true := by decide +kernel

theorem row3002_window1 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 2568).kinds (stencil GateBits.models[3]! 3002).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m2568.bad beta1betaModes.m3002.bad row3002_addresses 100 100 = true := by decide +kernel

theorem row3002_window2 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 2568).kinds (stencil GateBits.models[3]! 3002).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m2568.bad beta1betaModes.m3002.bad row3002_addresses 200 87 = true := by decide +kernel

theorem row3002_window3 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 2568).kinds (stencil GateBits.models[3]! 3002).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m2568.bad beta1betaModes.m3002.bad row3002_addresses 287 70 = true := by decide +kernel

theorem row3002_window4 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 2568).kinds (stencil GateBits.models[3]! 3002).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m2568.bad beta1betaModes.m3002.bad row3002_addresses 357 59 = true := by decide +kernel

theorem row3002_window5 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 2568).kinds (stencil GateBits.models[3]! 3002).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m2568.bad beta1betaModes.m3002.bad row3002_addresses 416 53 = true := by decide +kernel

theorem row3002_window6 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 2568).kinds (stencil GateBits.models[3]! 3002).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m2568.bad beta1betaModes.m3002.bad row3002_addresses 469 48 = true := by decide +kernel

theorem row3002_window7 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 2568).kinds (stencil GateBits.models[3]! 3002).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m2568.bad beta1betaModes.m3002.bad row3002_addresses 517 44 = true := by decide +kernel

theorem row3002_window8 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 2568).kinds (stencil GateBits.models[3]! 3002).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m2568.bad beta1betaModes.m3002.bad row3002_addresses 561 41 = true := by decide +kernel

theorem row3002_window9 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 2568).kinds (stencil GateBits.models[3]! 3002).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m2568.bad beta1betaModes.m3002.bad row3002_addresses 602 39 = true := by decide +kernel

theorem row3002_window10 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 2568).kinds (stencil GateBits.models[3]! 3002).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m2568.bad beta1betaModes.m3002.bad row3002_addresses 641 36 = true := by decide +kernel

theorem row3002_window11 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 2568).kinds (stencil GateBits.models[3]! 3002).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m2568.bad beta1betaModes.m3002.bad row3002_addresses 677 35 = true := by decide +kernel

theorem row3002_window12 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 2568).kinds (stencil GateBits.models[3]! 3002).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m2568.bad beta1betaModes.m3002.bad row3002_addresses 712 33 = true := by decide +kernel

theorem row3002_window13 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 2568).kinds (stencil GateBits.models[3]! 3002).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m2568.bad beta1betaModes.m3002.bad row3002_addresses 745 32 = true := by decide +kernel

theorem row3002_window14 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 2568).kinds (stencil GateBits.models[3]! 3002).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m2568.bad beta1betaModes.m3002.bad row3002_addresses 777 30 = true := by decide +kernel

theorem row3002_window15 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 2568).kinds (stencil GateBits.models[3]! 3002).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m2568.bad beta1betaModes.m3002.bad row3002_addresses 807 29 = true := by decide +kernel

theorem row3002_window16 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 2568).kinds (stencil GateBits.models[3]! 3002).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m2568.bad beta1betaModes.m3002.bad row3002_addresses 836 28 = true := by decide +kernel

theorem row3002_window17 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 2568).kinds (stencil GateBits.models[3]! 3002).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m2568.bad beta1betaModes.m3002.bad row3002_addresses 864 28 = true := by decide +kernel

theorem row3002_window18 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 2568).kinds (stencil GateBits.models[3]! 3002).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m2568.bad beta1betaModes.m3002.bad row3002_addresses 892 27 = true := by decide +kernel

theorem row3002_window19 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 2568).kinds (stencil GateBits.models[3]! 3002).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m2568.bad beta1betaModes.m3002.bad row3002_addresses 919 26 = true := by decide +kernel

theorem row3002_window20 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 2568).kinds (stencil GateBits.models[3]! 3002).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m2568.bad beta1betaModes.m3002.bad row3002_addresses 945 25 = true := by decide +kernel

theorem row3002_window21 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 2568).kinds (stencil GateBits.models[3]! 3002).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m2568.bad beta1betaModes.m3002.bad row3002_addresses 970 25 = true := by decide +kernel

theorem row3002_window22 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 2568).kinds (stencil GateBits.models[3]! 3002).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m2568.bad beta1betaModes.m3002.bad row3002_addresses 995 24 = true := by decide +kernel

theorem row3002_window23 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 2568).kinds (stencil GateBits.models[3]! 3002).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m2568.bad beta1betaModes.m3002.bad row3002_addresses 1019 23 = true := by decide +kernel

theorem row3002_window24 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 2568).kinds (stencil GateBits.models[3]! 3002).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m2568.bad beta1betaModes.m3002.bad row3002_addresses 1042 23 = true := by decide +kernel

theorem row3002_window25 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 2568).kinds (stencil GateBits.models[3]! 3002).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m2568.bad beta1betaModes.m3002.bad row3002_addresses 1065 22 = true := by decide +kernel

theorem row3002_window26 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 2568).kinds (stencil GateBits.models[3]! 3002).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m2568.bad beta1betaModes.m3002.bad row3002_addresses 1087 22 = true := by decide +kernel

theorem row3002_window27 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 2568).kinds (stencil GateBits.models[3]! 3002).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m2568.bad beta1betaModes.m3002.bad row3002_addresses 1109 22 = true := by decide +kernel

theorem row3002_window28 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 2568).kinds (stencil GateBits.models[3]! 3002).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m2568.bad beta1betaModes.m3002.bad row3002_addresses 1131 21 = true := by decide +kernel

theorem row3002_window29 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 2568).kinds (stencil GateBits.models[3]! 3002).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m2568.bad beta1betaModes.m3002.bad row3002_addresses 1152 21 = true := by decide +kernel

theorem row3002_window30 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 2568).kinds (stencil GateBits.models[3]! 3002).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m2568.bad beta1betaModes.m3002.bad row3002_addresses 1173 20 = true := by decide +kernel

theorem row3002_window31 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 2568).kinds (stencil GateBits.models[3]! 3002).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m2568.bad beta1betaModes.m3002.bad row3002_addresses 1193 20 = true := by decide +kernel

theorem row3002_window32 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 2568).kinds (stencil GateBits.models[3]! 3002).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m2568.bad beta1betaModes.m3002.bad row3002_addresses 1213 20 = true := by decide +kernel

theorem row3002_window33 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 2568).kinds (stencil GateBits.models[3]! 3002).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m2568.bad beta1betaModes.m3002.bad row3002_addresses 1233 19 = true := by decide +kernel

theorem row3002_window34 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 2568).kinds (stencil GateBits.models[3]! 3002).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m2568.bad beta1betaModes.m3002.bad row3002_addresses 1252 19 = true := by decide +kernel

theorem row3002_window35 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 2568).kinds (stencil GateBits.models[3]! 3002).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m2568.bad beta1betaModes.m3002.bad row3002_addresses 1271 19 = true := by decide +kernel

theorem row3002_window36 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 2568).kinds (stencil GateBits.models[3]! 3002).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m2568.bad beta1betaModes.m3002.bad row3002_addresses 1290 19 = true := by decide +kernel

theorem row3002_window37 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 2568).kinds (stencil GateBits.models[3]! 3002).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m2568.bad beta1betaModes.m3002.bad row3002_addresses 1309 11 = true := by decide +kernel

theorem row3002 : Transfer.Receipt (stencil GateBits.models[3]! 2568) (stencil GateBits.models[3]! 3002)
    beta1betaModes.m2568.bad beta1betaModes.m3002.bad := by
  refine ⟨.reverse,⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩,row3002_addresses,by decide +kernel,by decide +kernel,Transfer.checked_windows ?_⟩
  have h := (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join row3002_window0 row3002_window1) row3002_window2) row3002_window3) row3002_window4) row3002_window5) row3002_window6) row3002_window7) row3002_window8) row3002_window9) row3002_window10) row3002_window11) row3002_window12) row3002_window13) row3002_window14) row3002_window15) row3002_window16) row3002_window17) row3002_window18) row3002_window19) row3002_window20) row3002_window21) row3002_window22) row3002_window23) row3002_window24) row3002_window25) row3002_window26) row3002_window27) row3002_window28) row3002_window29) row3002_window30) row3002_window31) row3002_window32) row3002_window33) row3002_window34) row3002_window35) row3002_window36) row3002_window37)
  rw [row3002_length]
  exact h

end Seven.GateSheet.beta1betaTransfers83
