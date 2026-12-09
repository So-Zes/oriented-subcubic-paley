module

public import Draft.Core.GateRowsData.BetaIrreducible29Book
public import Draft.Core.GateRowsData.BetaIrreducible29Expanded
public import Draft.Core.GateRowsData.BetaScalarPrefixes
public import Draft.Core.GateRowsData.beta1betaModesPart3
public import Draft.Core.GateScalarReceipt
public import Draft.Core.GateScalarWindows

@[expose] public section

/-! # Numerical least-prefix receipts for the beta model -/

namespace Seven.GateSheet.BetaScalarReceipts56

open GateBits Scalars

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def row3166_addresses : Array Nat := (wordBlock 11 60 0xc21802f85e0ba1702d85a0b21602b8560aa150298520a21402784e09a1302584a0920a01382604a090118220420800f81e03a0700d81a0320600b81602a050098120220400780e01a0300580a01201000800 ++
      wordBlock 11 60 0x22844c8911122043c8710d21842c7a8f41e63c8788f01de3b8768ec1d63a8748e81ce398728e41c6388708da1b23606b8d61aa350698d21a2340678ce19a330658ca192320638c618a310618660ca19031862 ++
      wordBlock 11 60 0x386708e09c037e6f8de9bc3766e8dc9ae35a6b0d59aa3526a0d39a634a690d19a2342680cf99e328630c598a312620c39862584ac9512925049c9312524848c9112124047c8f11d23846c8d11923045c8b115 ++
      wordBlock 11 60 0x4528a113a2644a89111a224428810fa1e43a8710da1a4328610ba1642a85109a1242284107a0e41a788f09e03be778ee9dc3b6768ec9d83ae758ea9d43a6748e89d039e738e69cc396728e49c838e718e29c4 ++
      wordBlock 11 60 0x63ac718db1a632c618bb1662ac5189b12622c4187b04606c0980b005febf97eadc5b6b696cad85aeb596aad45a6b4968ad059eb3966a3e47a8f11da3a4728e11ba3646a8d119a324628c117a2e45a8b115a2a ++
      wordBlock 11 60 0x714e25c438770ce15c2383704e05c037f6fcdf5be37b6f4de5bc3776ecdd5ba3736e4dc59fb3e67acf19db3a672ce19bb3666acd199b32662cc197b2e65acb195b2a652ca193b2664ac9191b22642c818fb1e ++
      wordBlock 11 60 0x1562a4540a61582a8538a51742e4570ad07e0f81e83c08c11c22844086108208480800ec1d03905c0b01502f05a0ac1483706c0cc1883806a0d01903001000c0139772ce55ca393724e45c838f71ce35c638b ++
      wordBlock 11 60 0x2064088510921041c7f0fc1f43fc7e8fb1f23e07b8f6202400700df1bc33c668cb1a0338660ca190318620c918e314618d61a83486b8d51a63445f8be17a2f05d8c21823005b8b61662c05c0b51682c8588af ++
      wordBlock 11 60 0x3626bcd99a734c68cd119e33e6a4d41a434a684d019d324640c719332263cc6983304604c017f2fc614c217d2f85ecbd1772f25e0ba9742e05b8b69762e65c8b896f2d85a4b39652d65a8b41662c841882904 ++
      wordBlock 11 60 0x558aad552a9550a9d4f29d538a6d592b1560abd572ad40680900a003f67e8f91f13de7c0fc1f63e87e4fb9f53e683105a0941481d0420540c810ff9fe3fa7f0f61ed3dc7acf21e33d27a0f39e63ca7a8d91b0 ++
      wordBlock 11 60 0x692d218530e61ac3185afe5fabfd742e75ccb95722e35c4b85762eb5d4ba5702df5bcb7565ac9594b2163ac4598b15632bf57aaf95e2b9576ae95c2c3584b0160ab756aad15b2b354ca95522a3544a855029f ++
      wordBlock 11 60 0x813021fc3f97f4fddf8bf67eafd1f9bf27e0dbdb73706d6da1b4b676ccdb1b6b6a6b8d75ad35b6c8d95b1b626c0d79b0b5f6b0d65abb566aad51a634768cd15a2343684d05a03526a0d39a9b5169ed35a5b4a ++
      wordBlock 11 60 0xf81ec3d0821062044007f10c2144207e0e41c4380760f21d43c0740ee1cc3606b0de1a8370690d01b43380700c016094148270460ac0d80f019ff3fd7f6ff20240280101601c017ff05a07c1081d02a0640b ++
      wordBlock 11 60 0x2704dc9b1352683746e0db18c324628c818831c618d41ae34c6b0d21aa344668d019833c658ce194290518a213c274508a013e25c4c09c12c26c4a0951342644988a11c2344488c11022c4389212223c4807d ++
      wordBlock 11 60 0x348694ce19833665ccd196332654ac9602c257caf15d2b856cad1582c6588a69572ac524a414c28e518a594528850ca51422a2554a81542a653ca914e2784eca093a2725009f93e27a4c09992f2644b89892d ++
      wordBlock 11 60 0x4fa9f13da664ca9a133a584ae9692ca554ac9452a2504a693d2924e4c298d302624c897d2624d4969752f25c4b692924a4848e91922a4448690920a4047e6d8db9b53686e0d19a23526a0d01a134e698cf99e ++
      wordBlock 11 60 0x5e2bf17dafa5f2be17baf65eabc177aee5daa4d4ca9a530a5d4929652aa5147a8e520a354628b512a2943a8850ca1548a84504a0d40a704de9b936a7a4f29e13ba764ea9d139a724e29b135a6a4d2a013fa7e ++
      wordBlock 11 60 0x78af11e33c8782f0de13c077cefde3bb5768ec9d9bbd776ef1dd3b876eee5db3ae762eb5d7bb0758eadd33a5748e8dd13a1740e7dcdb9e734e75ccb9c730ea5d43a7754c2583b0860cc157eaff5fcbd179af2 ++
      wordBlock 11 39 0xfa1f3be57ccf91f7be17c0f8df13de7bef69eebd97b8f61edbd77dcf55eb3d47d8fadf6bea7d2f45e93d37a0f3de6bcc796f29e4bce).toArray

theorem row3166_length : List.length BetaIrreducible29Expanded.m3166.bad = 1119 := by decide +kernel

theorem row3166_window0 : Scalars.locatedWindow BetaIrreducible29Expanded.m3166.bad beta1betaModes.m3166.bad row3166_addresses 0 100 = true := by decide +kernel

theorem row3166_window1 : Scalars.locatedWindow BetaIrreducible29Expanded.m3166.bad beta1betaModes.m3166.bad row3166_addresses 100 100 = true := by decide +kernel

theorem row3166_window2 : Scalars.locatedWindow BetaIrreducible29Expanded.m3166.bad beta1betaModes.m3166.bad row3166_addresses 200 87 = true := by decide +kernel

theorem row3166_window3 : Scalars.locatedWindow BetaIrreducible29Expanded.m3166.bad beta1betaModes.m3166.bad row3166_addresses 287 70 = true := by decide +kernel

theorem row3166_window4 : Scalars.locatedWindow BetaIrreducible29Expanded.m3166.bad beta1betaModes.m3166.bad row3166_addresses 357 59 = true := by decide +kernel

theorem row3166_window5 : Scalars.locatedWindow BetaIrreducible29Expanded.m3166.bad beta1betaModes.m3166.bad row3166_addresses 416 53 = true := by decide +kernel

theorem row3166_window6 : Scalars.locatedWindow BetaIrreducible29Expanded.m3166.bad beta1betaModes.m3166.bad row3166_addresses 469 48 = true := by decide +kernel

theorem row3166_window7 : Scalars.locatedWindow BetaIrreducible29Expanded.m3166.bad beta1betaModes.m3166.bad row3166_addresses 517 44 = true := by decide +kernel

theorem row3166_window8 : Scalars.locatedWindow BetaIrreducible29Expanded.m3166.bad beta1betaModes.m3166.bad row3166_addresses 561 41 = true := by decide +kernel

theorem row3166_window9 : Scalars.locatedWindow BetaIrreducible29Expanded.m3166.bad beta1betaModes.m3166.bad row3166_addresses 602 39 = true := by decide +kernel

theorem row3166_window10 : Scalars.locatedWindow BetaIrreducible29Expanded.m3166.bad beta1betaModes.m3166.bad row3166_addresses 641 36 = true := by decide +kernel

theorem row3166_window11 : Scalars.locatedWindow BetaIrreducible29Expanded.m3166.bad beta1betaModes.m3166.bad row3166_addresses 677 35 = true := by decide +kernel

theorem row3166_window12 : Scalars.locatedWindow BetaIrreducible29Expanded.m3166.bad beta1betaModes.m3166.bad row3166_addresses 712 33 = true := by decide +kernel

theorem row3166_window13 : Scalars.locatedWindow BetaIrreducible29Expanded.m3166.bad beta1betaModes.m3166.bad row3166_addresses 745 32 = true := by decide +kernel

theorem row3166_window14 : Scalars.locatedWindow BetaIrreducible29Expanded.m3166.bad beta1betaModes.m3166.bad row3166_addresses 777 30 = true := by decide +kernel

theorem row3166_window15 : Scalars.locatedWindow BetaIrreducible29Expanded.m3166.bad beta1betaModes.m3166.bad row3166_addresses 807 29 = true := by decide +kernel

theorem row3166_window16 : Scalars.locatedWindow BetaIrreducible29Expanded.m3166.bad beta1betaModes.m3166.bad row3166_addresses 836 28 = true := by decide +kernel

theorem row3166_window17 : Scalars.locatedWindow BetaIrreducible29Expanded.m3166.bad beta1betaModes.m3166.bad row3166_addresses 864 28 = true := by decide +kernel

theorem row3166_window18 : Scalars.locatedWindow BetaIrreducible29Expanded.m3166.bad beta1betaModes.m3166.bad row3166_addresses 892 27 = true := by decide +kernel

theorem row3166_window19 : Scalars.locatedWindow BetaIrreducible29Expanded.m3166.bad beta1betaModes.m3166.bad row3166_addresses 919 26 = true := by decide +kernel

theorem row3166_window20 : Scalars.locatedWindow BetaIrreducible29Expanded.m3166.bad beta1betaModes.m3166.bad row3166_addresses 945 25 = true := by decide +kernel

theorem row3166_window21 : Scalars.locatedWindow BetaIrreducible29Expanded.m3166.bad beta1betaModes.m3166.bad row3166_addresses 970 25 = true := by decide +kernel

theorem row3166_window22 : Scalars.locatedWindow BetaIrreducible29Expanded.m3166.bad beta1betaModes.m3166.bad row3166_addresses 995 24 = true := by decide +kernel

theorem row3166_window23 : Scalars.locatedWindow BetaIrreducible29Expanded.m3166.bad beta1betaModes.m3166.bad row3166_addresses 1019 23 = true := by decide +kernel

theorem row3166_window24 : Scalars.locatedWindow BetaIrreducible29Expanded.m3166.bad beta1betaModes.m3166.bad row3166_addresses 1042 23 = true := by decide +kernel

theorem row3166_window25 : Scalars.locatedWindow BetaIrreducible29Expanded.m3166.bad beta1betaModes.m3166.bad row3166_addresses 1065 22 = true := by decide +kernel

theorem row3166_window26 : Scalars.locatedWindow BetaIrreducible29Expanded.m3166.bad beta1betaModes.m3166.bad row3166_addresses 1087 22 = true := by decide +kernel

theorem row3166_window27 : Scalars.locatedWindow BetaIrreducible29Expanded.m3166.bad beta1betaModes.m3166.bad row3166_addresses 1109 10 = true := by decide +kernel

theorem row3166 : Scalars.Receipt GateBits.models[3]! 3166 beta1betaModes.m3166.bad :=
  Scalars.receipt (m := GateBits.models[3]!) (r := BetaIrreducible29Modes.m3166) (expanded := BetaIrreducible29Expanded.m3166.bad)
    (ids := BetaPrefixes.p331) (addresses := row3166_addresses)
    (by decide +kernel) (by decide +kernel) BetaScalarPrefixes.p331 BetaIrreducible29Book.complete3166
    (by decide +kernel) (Scalars.located_of_windows (by have h := (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join row3166_window0 row3166_window1) row3166_window2) row3166_window3) row3166_window4) row3166_window5) row3166_window6) row3166_window7) row3166_window8) row3166_window9) row3166_window10) row3166_window11) row3166_window12) row3166_window13) row3166_window14) row3166_window15) row3166_window16) row3166_window17) row3166_window18) row3166_window19) row3166_window20) row3166_window21) row3166_window22) row3166_window23) row3166_window24) row3166_window25) row3166_window26) row3166_window27); rw [row3166_length]; exact h))

end Seven.GateSheet.BetaScalarReceipts56
