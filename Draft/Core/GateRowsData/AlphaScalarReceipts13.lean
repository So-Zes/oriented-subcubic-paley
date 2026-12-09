module

public import Draft.Core.GateRowsData.ScalarOrbit1x1085Join
public import Draft.Core.GateRowsData.AlphaIrreducible11Book
public import Draft.Core.GateRowsData.AlphaIrreducible11Expanded
public import Draft.Core.GateRowsData.AlphaScalarPrefixes
public import Draft.Core.GateRowsData.alpha1betaModesPart5
public import Draft.Core.GateRowsData.alpha1betaModesPart6
public import Draft.Core.GateScalarReceipt
public import Draft.Core.GateScalarWindows

@[expose] public section

/-! # Numerical least-prefix receipts for the alpha model -/

namespace Seven.GateSheet.AlphaScalarReceipts13

open GateBits Scalars

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem row1085 : Scalars.Receipt GateBits.models[1]! 1085 alpha1betaModes.m1085.bad :=
  ScalarOrbit1x1085.receipt (ids := AlphaPrefixes.p32)
    AlphaScalarPrefixes.p32 AlphaIrreducible11Book.complete1085

def row1087_addresses : Array Nat := (wordBlock 11 60 0xd41a4340670cc194320630c41843005f0bc0b81682c0560a81482804e098128240460881082003e0780e81c0360680c81802e0580a8140260480881001e0380680c0160280480800e0180280400600800800 ++
      wordBlock 11 60 0x2b6568ac9582ae5589092023e4788e91c2364688c91822e4588a9142263f07d8fa1f23e07b8f61ea3d0798f21e23c0778ee1da3b0758ea1d23a07387b0f41e43c0770ec1d43a0730e41c43806f0dc1b43606b ++
      wordBlock 11 60 0x32e658ca994326648c899031e638c698c316628c498830e618c2984306608c09802fe5f8be97c2f65e8bc9782ee5d8ba9742e65c8b89702de5b8b696c2d65a8b49682ce598b29642c6588b09602be578ae95c ++
      wordBlock 11 60 0x58eb1962ac443a8710da1a4328610ba1642a85109a1242284107a0e41a83105a0a41282103a0640a81101a02402800ff9fe3fa7f0fd9fa3f27e0fb9f63ea7d0f99f2346688d09a033e678ce99c336668cc998 ++
      wordBlock 11 60 0x662cc197b2e65acb195b2a652ca193b2664ac9191b22642c818fb1e63ac718db1a632c618bb1662ac5189b12622c4187b0e61ac3185b0a612ba5742e75ccb95722e35c4b85702df5bcb756e2d85aeb5966acc ++
      wordBlock 11 60 0x7defb9f6bec7d6fa9f4be87cef99f2be47c6f89f0be07bef79eebdc7b6f69ecbd87aef59eabd47a6f49e8bd079ef01dfbbe77aef1ddbb876eed9dabb46dadb1b5b6a6d2da1b3b666cad91b1b626c2cd199b32 ++
      wordBlock 11 60 0x8ab15229c528a314227c4e89b13225c4a89312223c4688b11221c428831021fc3e87b0f21dc3a8730e21bc3686b0d219c328630c217c2e85b0b215c2a8530a213c2684b09211bf87eefd9fabf47e6fc9f8bf0 ++
      wordBlock 11 60 0x600bc18c8e91b23245c8a91322243c8690b21241c829032023fc7e8fb1f23dc7a8f31e23bc768eb1d239c728e31c237c6e8db1b235c6a8d31a233c668cb19231c628c31822fc5e8bb1722dc5a8b31622bc56 ++
      wordBlock 11 60 0x192334660cb1cc37c6f0db1b83646d0dd1b03586a8d70b41382584d0980f41f83e0780ec1c83706c108208400740e01a0350660c82e05d0b61602b0550a6150288520a013c2c85708c1142204309412424047 ++
      wordBlock 11 60 0x36c6ccd89b436a6c8d69a434a550a99522a2554a814f29c534a614b294524a394821c4448910f22042c831072084148690c214424841012064087f8fe2003f4708e01ca388720e31a834c690d11a033c670ca ++
      wordBlock 11 60 0x3e07acf51e93ca78cf21e23c277cee9e03bc768d61ab3546a4d41a634e7c4ec1d73ac754e91c638a764ea1d33a2740e79cd39c730e59c938e728e41c4386704e01bf37c6f4de1ba3606bcd71c23766e0dc9b7 ++
      wordBlock 11 60 0x5b2b556a2cb594b25642c2582b015fabe586a714ca98566ac958ab0544a814fa9e56aaf15d2bd576ae55bab856cad157aa655aaad572ac554aa154aa7546a95522a153aa6d4d1ef3dc7b4f61e83ce798ee1db ++
      wordBlock 11 60 0x6a6d49aab546a2d31a5b4a68ed19a4b4868ad11afb5e6c0d71adb5d6b4d65ac3576acd41a7b4e69ad0da1341680cfd9e33d67cced9c33666ece59d33560ec1982b03608c017fafe5fac21813015f8bed6d2db ++
      wordBlock 11 60 0x83706a0cc2282f04e03c0880d01604c1882d0560a41082303e0740c81703605412807012014017feffa003fd7f8fedfd3f979cf35e63cb794f25dd3b9768ed9dabb3764ec1d8bae75aebdd63ab754ea5d43a7 ++
      wordBlock 11 60 0xadd5aeb6569ad5596b2561ac5582a8551a9d53ea6d4ca9752aa4549a8d51e9a535a674ba95d2aa5350ea2541a854fea053ca774fa9ed3aa6f4e69c536a634ca97d30a5b4b294527a4d49610c2083f07a0ec1c ++
      wordBlock 11 60 0x1422804f87e0f81f6bc57baf55e6add5aaab552a9d52abf57aaed5cab3562abd56a8b622c0d7db1f63ac858db15632c5d89b0f61ac2585b0560ec057fafd5f2b6d67ad159ab1d76aef5d2b9d75ae55beb8d70 ++
      wordBlock 11 60 0x1702dc570ad1682d85a8c81582ac628c618830c610c118e3005f89b15429c548a812a250498921222684808f13225c4c08e12c2304688a116294530a41102184288410e20c400821022243f89e13a28c4e0a2 ++
      wordBlock 11 60 0x4d099933a654c498531a644c09550f21f2825009f93e28c4f49e13b274514a21432844e09c9332624c89812f26e4b49712c2564a89493626a4d09412724c494921232442f85e8bc1742e45d8b11602cc590af ++
      wordBlock 11 60 0x4a490d212514829011fa5049e9352724c49492525a4847c8dd1ea3b4748f11c2394d68a114a2744c8d912a2446a88d112344668c918a2f4608b91622b45a8a910a204be9792e25d4b6969352594b095d34a56 ++
      wordBlock 11 60 0x5daba9762eb5a6b4968ad059eb394a293524a454828f52ea3946a804fe9f93ea8c4f69f13d283516a214528950ca1d42a845049c5382794ec9e13ba744ea9cd3926f4dc9b540a6c52ca552324748a9112a253 ++
      wordBlock 11 60 0x734e71cdb82702e01bfb7e72ee59cab99730e51c9b92722e41c738f718e2dc6b8a712e19c43876f6df5be37a70ae11c1b786eedd9bab746e6de5b93716e0dbdb72f45e6bc9782f15f4be57c2f75ecbbd772f5 ++
      wordBlock 11 60 0x9692ca59cb19612be5bca395d2865049e93f28a56c9d93926e54cab9512aa53ca594d2925649893525e4cc9692925649c9292324247bc878ef19e2bc3788f05e13b5768ed9d1ba2740e85ceb9f73ce99d2ba4 ++
      wordBlock 11 60 0x9cd39673ce49bf37a6e4dd9c738a6dcda9b3406804fe9ff3f67e4fb9f53e67c4f69ef31a62cc49b130e614c19ad35e6acd49a534e674d199f34266ccb99533264cc097f2f65f4c898f2ee5e4ba9732da5acb8 ++
      wordBlock 11 51 0x13ca7acf49e746e9251aa334628bd23a454869051fa3d4768e4f1a1545a84d13a2b45289510a1f44687508a0f41a82d03a094368650ba05386784ef9dd38276cec9d33ae754e8).toArray

theorem row1087_length : List.length AlphaIrreducible11Expanded.m1087.bad = 1431 := by decide +kernel

theorem row1087_window0 : Scalars.locatedWindow AlphaIrreducible11Expanded.m1087.bad alpha1betaModes.m1087.bad row1087_addresses 0 100 = true := by decide +kernel

theorem row1087_window1 : Scalars.locatedWindow AlphaIrreducible11Expanded.m1087.bad alpha1betaModes.m1087.bad row1087_addresses 100 100 = true := by decide +kernel

theorem row1087_window2 : Scalars.locatedWindow AlphaIrreducible11Expanded.m1087.bad alpha1betaModes.m1087.bad row1087_addresses 200 87 = true := by decide +kernel

theorem row1087_window3 : Scalars.locatedWindow AlphaIrreducible11Expanded.m1087.bad alpha1betaModes.m1087.bad row1087_addresses 287 70 = true := by decide +kernel

theorem row1087_window4 : Scalars.locatedWindow AlphaIrreducible11Expanded.m1087.bad alpha1betaModes.m1087.bad row1087_addresses 357 59 = true := by decide +kernel

theorem row1087_window5 : Scalars.locatedWindow AlphaIrreducible11Expanded.m1087.bad alpha1betaModes.m1087.bad row1087_addresses 416 53 = true := by decide +kernel

theorem row1087_window6 : Scalars.locatedWindow AlphaIrreducible11Expanded.m1087.bad alpha1betaModes.m1087.bad row1087_addresses 469 48 = true := by decide +kernel

theorem row1087_window7 : Scalars.locatedWindow AlphaIrreducible11Expanded.m1087.bad alpha1betaModes.m1087.bad row1087_addresses 517 44 = true := by decide +kernel

theorem row1087_window8 : Scalars.locatedWindow AlphaIrreducible11Expanded.m1087.bad alpha1betaModes.m1087.bad row1087_addresses 561 41 = true := by decide +kernel

theorem row1087_window9 : Scalars.locatedWindow AlphaIrreducible11Expanded.m1087.bad alpha1betaModes.m1087.bad row1087_addresses 602 39 = true := by decide +kernel

theorem row1087_window10 : Scalars.locatedWindow AlphaIrreducible11Expanded.m1087.bad alpha1betaModes.m1087.bad row1087_addresses 641 36 = true := by decide +kernel

theorem row1087_window11 : Scalars.locatedWindow AlphaIrreducible11Expanded.m1087.bad alpha1betaModes.m1087.bad row1087_addresses 677 35 = true := by decide +kernel

theorem row1087_window12 : Scalars.locatedWindow AlphaIrreducible11Expanded.m1087.bad alpha1betaModes.m1087.bad row1087_addresses 712 33 = true := by decide +kernel

theorem row1087_window13 : Scalars.locatedWindow AlphaIrreducible11Expanded.m1087.bad alpha1betaModes.m1087.bad row1087_addresses 745 32 = true := by decide +kernel

theorem row1087_window14 : Scalars.locatedWindow AlphaIrreducible11Expanded.m1087.bad alpha1betaModes.m1087.bad row1087_addresses 777 30 = true := by decide +kernel

theorem row1087_window15 : Scalars.locatedWindow AlphaIrreducible11Expanded.m1087.bad alpha1betaModes.m1087.bad row1087_addresses 807 29 = true := by decide +kernel

theorem row1087_window16 : Scalars.locatedWindow AlphaIrreducible11Expanded.m1087.bad alpha1betaModes.m1087.bad row1087_addresses 836 28 = true := by decide +kernel

theorem row1087_window17 : Scalars.locatedWindow AlphaIrreducible11Expanded.m1087.bad alpha1betaModes.m1087.bad row1087_addresses 864 28 = true := by decide +kernel

theorem row1087_window18 : Scalars.locatedWindow AlphaIrreducible11Expanded.m1087.bad alpha1betaModes.m1087.bad row1087_addresses 892 27 = true := by decide +kernel

theorem row1087_window19 : Scalars.locatedWindow AlphaIrreducible11Expanded.m1087.bad alpha1betaModes.m1087.bad row1087_addresses 919 26 = true := by decide +kernel

theorem row1087_window20 : Scalars.locatedWindow AlphaIrreducible11Expanded.m1087.bad alpha1betaModes.m1087.bad row1087_addresses 945 25 = true := by decide +kernel

theorem row1087_window21 : Scalars.locatedWindow AlphaIrreducible11Expanded.m1087.bad alpha1betaModes.m1087.bad row1087_addresses 970 25 = true := by decide +kernel

theorem row1087_window22 : Scalars.locatedWindow AlphaIrreducible11Expanded.m1087.bad alpha1betaModes.m1087.bad row1087_addresses 995 24 = true := by decide +kernel

theorem row1087_window23 : Scalars.locatedWindow AlphaIrreducible11Expanded.m1087.bad alpha1betaModes.m1087.bad row1087_addresses 1019 23 = true := by decide +kernel

theorem row1087_window24 : Scalars.locatedWindow AlphaIrreducible11Expanded.m1087.bad alpha1betaModes.m1087.bad row1087_addresses 1042 23 = true := by decide +kernel

theorem row1087_window25 : Scalars.locatedWindow AlphaIrreducible11Expanded.m1087.bad alpha1betaModes.m1087.bad row1087_addresses 1065 22 = true := by decide +kernel

theorem row1087_window26 : Scalars.locatedWindow AlphaIrreducible11Expanded.m1087.bad alpha1betaModes.m1087.bad row1087_addresses 1087 22 = true := by decide +kernel

theorem row1087_window27 : Scalars.locatedWindow AlphaIrreducible11Expanded.m1087.bad alpha1betaModes.m1087.bad row1087_addresses 1109 22 = true := by decide +kernel

theorem row1087_window28 : Scalars.locatedWindow AlphaIrreducible11Expanded.m1087.bad alpha1betaModes.m1087.bad row1087_addresses 1131 21 = true := by decide +kernel

theorem row1087_window29 : Scalars.locatedWindow AlphaIrreducible11Expanded.m1087.bad alpha1betaModes.m1087.bad row1087_addresses 1152 21 = true := by decide +kernel

theorem row1087_window30 : Scalars.locatedWindow AlphaIrreducible11Expanded.m1087.bad alpha1betaModes.m1087.bad row1087_addresses 1173 20 = true := by decide +kernel

theorem row1087_window31 : Scalars.locatedWindow AlphaIrreducible11Expanded.m1087.bad alpha1betaModes.m1087.bad row1087_addresses 1193 20 = true := by decide +kernel

theorem row1087_window32 : Scalars.locatedWindow AlphaIrreducible11Expanded.m1087.bad alpha1betaModes.m1087.bad row1087_addresses 1213 20 = true := by decide +kernel

theorem row1087_window33 : Scalars.locatedWindow AlphaIrreducible11Expanded.m1087.bad alpha1betaModes.m1087.bad row1087_addresses 1233 19 = true := by decide +kernel

theorem row1087_window34 : Scalars.locatedWindow AlphaIrreducible11Expanded.m1087.bad alpha1betaModes.m1087.bad row1087_addresses 1252 19 = true := by decide +kernel

theorem row1087_window35 : Scalars.locatedWindow AlphaIrreducible11Expanded.m1087.bad alpha1betaModes.m1087.bad row1087_addresses 1271 19 = true := by decide +kernel

theorem row1087_window36 : Scalars.locatedWindow AlphaIrreducible11Expanded.m1087.bad alpha1betaModes.m1087.bad row1087_addresses 1290 19 = true := by decide +kernel

theorem row1087_window37 : Scalars.locatedWindow AlphaIrreducible11Expanded.m1087.bad alpha1betaModes.m1087.bad row1087_addresses 1309 18 = true := by decide +kernel

theorem row1087_window38 : Scalars.locatedWindow AlphaIrreducible11Expanded.m1087.bad alpha1betaModes.m1087.bad row1087_addresses 1327 18 = true := by decide +kernel

theorem row1087_window39 : Scalars.locatedWindow AlphaIrreducible11Expanded.m1087.bad alpha1betaModes.m1087.bad row1087_addresses 1345 18 = true := by decide +kernel

theorem row1087_window40 : Scalars.locatedWindow AlphaIrreducible11Expanded.m1087.bad alpha1betaModes.m1087.bad row1087_addresses 1363 18 = true := by decide +kernel

theorem row1087_window41 : Scalars.locatedWindow AlphaIrreducible11Expanded.m1087.bad alpha1betaModes.m1087.bad row1087_addresses 1381 17 = true := by decide +kernel

theorem row1087_window42 : Scalars.locatedWindow AlphaIrreducible11Expanded.m1087.bad alpha1betaModes.m1087.bad row1087_addresses 1398 17 = true := by decide +kernel

theorem row1087_window43 : Scalars.locatedWindow AlphaIrreducible11Expanded.m1087.bad alpha1betaModes.m1087.bad row1087_addresses 1415 16 = true := by decide +kernel

theorem row1087 : Scalars.Receipt GateBits.models[1]! 1087 alpha1betaModes.m1087.bad :=
  Scalars.receipt (m := GateBits.models[1]!) (r := AlphaIrreducible11Modes.m1087) (expanded := AlphaIrreducible11Expanded.m1087.bad)
    (ids := AlphaPrefixes.p312) (addresses := row1087_addresses)
    (by decide +kernel) (by decide +kernel) AlphaScalarPrefixes.p312 AlphaIrreducible11Book.complete1087
    (by decide +kernel) (Scalars.located_of_windows (by have h := (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join row1087_window0 row1087_window1) row1087_window2) row1087_window3) row1087_window4) row1087_window5) row1087_window6) row1087_window7) row1087_window8) row1087_window9) row1087_window10) row1087_window11) row1087_window12) row1087_window13) row1087_window14) row1087_window15) row1087_window16) row1087_window17) row1087_window18) row1087_window19) row1087_window20) row1087_window21) row1087_window22) row1087_window23) row1087_window24) row1087_window25) row1087_window26) row1087_window27) row1087_window28) row1087_window29) row1087_window30) row1087_window31) row1087_window32) row1087_window33) row1087_window34) row1087_window35) row1087_window36) row1087_window37) row1087_window38) row1087_window39) row1087_window40) row1087_window41) row1087_window42) row1087_window43); rw [row1087_length]; exact h))

end Seven.GateSheet.AlphaScalarReceipts13
