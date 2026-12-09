module

public import Draft.Core.GateRowsData.ScalarOrbit1x1795Join
public import Draft.Core.GateRowsData.AlphaIrreducible16Book
public import Draft.Core.GateRowsData.AlphaIrreducible16Expanded
public import Draft.Core.GateRowsData.AlphaIrreducible17Book
public import Draft.Core.GateRowsData.AlphaIrreducible17Expanded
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

namespace Seven.GateSheet.AlphaScalarReceipts30

open GateBits Scalars

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem row1650 : Scalars.Receipt GateBits.models[1]! 1650 alpha1betaModes.m1650.bad :=
  Scalars.receipt (m := GateBits.models[1]!) (r := AlphaIrreducible16Modes.m1650) (expanded := AlphaIrreducible16Expanded.m1650.bad)
    (ids := AlphaPrefixes.p0) (addresses := ([]).toArray)
    (by decide +kernel) (by decide +kernel) AlphaScalarPrefixes.p0 AlphaIrreducible16Book.complete1650
    (by decide +kernel) (by decide +kernel)

theorem row1656 : Scalars.Receipt GateBits.models[1]! 1656 alpha1betaModes.m1656.bad :=
  Scalars.receipt (m := GateBits.models[1]!) (r := AlphaIrreducible17Modes.m1656) (expanded := AlphaIrreducible17Expanded.m1656.bad)
    (ids := AlphaPrefixes.p0) (addresses := ([]).toArray)
    (by decide +kernel) (by decide +kernel) AlphaScalarPrefixes.p0 AlphaIrreducible17Book.complete1656
    (by decide +kernel) (by decide +kernel)

def row1787_addresses : Array Nat := (wordBlock 8 60 0x8f8e8d8c8b8a7d7c7b7a79787776757473724f4e4d4c4b4a49484746454439383736353433323130131211100f0e0d0c0b0a09080706050403020100 ++
      wordBlock 8 60 0x6f6e6d6c6a6b696867663b3a434241403f3e3d3c2f2e2524272623222d2c2b2a2928000105040203a3a2a1a09f9e9d9c9b9a99989796959493929190 ++
      wordBlock 8 60 0x20211b1a1c1d1918171615141f1e030200010405e3e2e0e1dedfdcdddadbd8d9d7d6d4d5d3d2d0d1cecfcccdcacb81807f7e89888786858483827170 ++
      wordBlock 8 60 0xc9c8b8b9b6b7b4b5b2b3b0b1c7c6c5c4c3c2c1c0bfbebdbcbbbaaeafacadaaaba8a9a6a7a5a46564636261605f5e5d5c5b5a59585756555453525150).toArray

theorem row1787_length : List.length AlphaIrreducible17Expanded.m1787.bad = 240 := by decide +kernel

theorem row1787_window0 : Scalars.locatedWindow AlphaIrreducible17Expanded.m1787.bad alpha1betaModes.m1787.bad row1787_addresses 0 100 = true := by decide +kernel

theorem row1787_window1 : Scalars.locatedWindow AlphaIrreducible17Expanded.m1787.bad alpha1betaModes.m1787.bad row1787_addresses 100 100 = true := by decide +kernel

theorem row1787_window2 : Scalars.locatedWindow AlphaIrreducible17Expanded.m1787.bad alpha1betaModes.m1787.bad row1787_addresses 200 40 = true := by decide +kernel

theorem row1787 : Scalars.Receipt GateBits.models[1]! 1787 alpha1betaModes.m1787.bad :=
  Scalars.receipt (m := GateBits.models[1]!) (r := AlphaIrreducible17Modes.m1787) (expanded := AlphaIrreducible17Expanded.m1787.bad)
    (ids := AlphaPrefixes.p32) (addresses := row1787_addresses)
    (by decide +kernel) (by decide +kernel) AlphaScalarPrefixes.p32 AlphaIrreducible17Book.complete1787
    (by decide +kernel) (Scalars.located_of_windows (by have h := (Scalars.locatedWindow_join (Scalars.locatedWindow_join row1787_window0 row1787_window1) row1787_window2); rw [row1787_length]; exact h))

def row1789_addresses : Array Nat := (wordBlock 7 60 0xa54684f9d3664b950a0c07ef9ebc5ab15aa52a12a446890a03e78e9c3668c982e58a9426488901e3868c16284880e182840608080 ++
      wordBlock 7 60 0xedd7a73911e345890e4ba76e1cb76c9d31c3a78f9022489850e1820206000a344850172c68d993054a0d163050e1e204d7ad56a53 ++
      wordBlock 7 60 0xbb72dd9b561ab466c98b05eb89922241021448c60d162878e1220e1d3c7c1030e143040004d193660b172857cf7f5e386fe5c76ee ++
      wordBlock 7 15 0x1b34ebd582fe4c787168cf9b2de).toArray

theorem row1789_length : List.length AlphaIrreducible17Expanded.m1789.bad = 195 := by decide +kernel

theorem row1789_window0 : Scalars.locatedWindow AlphaIrreducible17Expanded.m1789.bad alpha1betaModes.m1789.bad row1789_addresses 0 100 = true := by decide +kernel

theorem row1789_window1 : Scalars.locatedWindow AlphaIrreducible17Expanded.m1789.bad alpha1betaModes.m1789.bad row1789_addresses 100 95 = true := by decide +kernel

theorem row1789 : Scalars.Receipt GateBits.models[1]! 1789 alpha1betaModes.m1789.bad :=
  Scalars.receipt (m := GateBits.models[1]!) (r := AlphaIrreducible17Modes.m1789) (expanded := AlphaIrreducible17Expanded.m1789.bad)
    (ids := AlphaPrefixes.p31) (addresses := row1789_addresses)
    (by decide +kernel) (by decide +kernel) AlphaScalarPrefixes.p31 AlphaIrreducible17Book.complete1789
    (by decide +kernel) (Scalars.located_of_windows (by have h := (Scalars.locatedWindow_join row1789_window0 row1789_window1); rw [row1789_length]; exact h))

theorem row1795 : Scalars.Receipt GateBits.models[1]! 1795 alpha1betaModes.m1795.bad :=
  ScalarOrbit1x1795.receipt (ids := AlphaPrefixes.p311)
    AlphaScalarPrefixes.p311 AlphaIrreducible17Book.complete1795

def row1797_addresses : Array Nat := (wordBlock 11 60 0xe21c03786e0da1b03586a0d21a0338660ca190318620c21802f85e0ba1702d85a0b21602b82e05a0b01582a0520a01382604a090118220260480881001e0380680c0160280480800e0180280400600800800 ++
      wordBlock 11 60 0x1de3b8768ec1d63a8748e81ce398728e41c6388708e01be3786e8dc1b62604b89612a250498921222404788e11a2304588a1122204388610a210418821022003f87e0fa1f03d87a0f21e03b8760ea1d039872 ++
      wordBlock 11 60 0x3ea7d0f99f23e27c0f79ee3da7b0f59ea3d24788e91c2364688c91822e4588a9142264488891021e4388690c2164288490820e41882904206408809001fe3f87e8fc1f63e87c8f81ee3d87a8f41e63c8788f0 ++
      wordBlock 11 60 0x4f29e13ba764ea9d139a724e29c137a6e4da9b135a6a4d29a133a664ca99131a624c28a113a2644a89111a224428810fa1e43a8710da1a4328610ba1642a81101a02402800ff9fe3fa7f0fd9fa3f27e0fb9f6 ++
      wordBlock 11 60 0x5fcbf57e2fb5f4be57c2f75ecbd57a2f3552aa153aa654aa9151aa2542a814fa9e53aa714da9a532a614ba9652aa5149a92522a4147a8e51aa3145a8a512a2143a8650aa1141a82502a013fa7e4fa9f13da7a ++
      wordBlock 11 60 0x4ce59c33766ccd59a333664cc59832f65ccb59632b654ca59432764cc9592323644c859031f63cc758e31b634c658c31762cc558a313624c458830f61cc358630b614c258430760cc1582303604c05802ff ++
      wordBlock 11 60 0x19031c630c518830c5d0b91702dc5b0b51682cc520a314c2944f09d13826c510a014227c4d0990ac1542a0530a013c270520a21302684b0940500a82004207c0f01d0360700d01903005c0b00100001402003 ++
      wordBlock 11 60 0x386708e09c037e6e4dc1bb3746f8de9bc34c694d69ab3526b8d61aa35069c6a0d31a4344680cf19c334610c11802fc5f0bd1782ec580af1642c4570ad1582ac540a71542a46d0d91ac3546c0d719832c650c9 ++
      wordBlock 11 60 0x416824f79f03e67d0f91f13d87acf49ea3da7b8f21e33b6768ee9dc3c4780f09df3bc744e81cf39a738e61cb36e6d8d91b136a6d0d99b035e7a0f39e63ca760eb1d43b275cea9d33a4728e49c838e718e29c4 ++
      wordBlock 11 60 0x5cab5169ad15a4b3d672d059ab11612c3580b055fab3568ac5592b055cabd562ad554aad2e25b4bc9752fa604b49652b2554ae96128a524a093d2724d4a894d09a144228490820f41a8390420740a8190620a ++
      wordBlock 11 60 0x79ef45e73cc79af5deb3d57a8f49e9bcb794b9171ae25c2b816fadd5bcb716dad95b4b5d6b2d85aab2965acc590b25632c758aaf95e2bd574ae15b2bb572add5aaf25debb976af05e2bad74ae75d8ba9742e6 ++
      wordBlock 11 60 0xa0120440980d01e0240580500e00c007dafb1f5bea7d0fa5efbde7c2f81eebdc81902a05c1081f03a06bfc7faff9ffbf97f0fe9fdbf67eefd5fa3f17e0fcdf93ef7dcf9df33e57c8f8df13db7b4f65ec3d0 ++
      wordBlock 11 60 0x2664c09792e25a4c89894e29a530a59522a2540a792a2524b09592624a4a0939232444909092023e1242404708c110228430841041f03d07e1001a8360760f01d0390660c81a0310600bc1b83800600800800 ++
      wordBlock 11 60 0x326648ca994322640c698c316628c498830e5a8b49652d0590b39632cc588b094a292520a394628a510a19602be578ae95a2b2570ad9422825009f93e27a4f09d93a2724e09b9582ae550a99562aa4d89a934 ++
      wordBlock 11 60 0x4588b9159f13e47c0f79f33e87a4f51ee3da7acf618630a5f4be184306604c01822fe5f8d21a3342680d119f33c5ecbd1792f05dcbb1752e85ccce99c336668b79722dc5c4b69702d85acc798e332660cb996 ++
      wordBlock 11 60 0x6e0db5a5b4c692d29a334868ed15b636a6d6da5b4367686d11a0b42680ce99db3c67acfd9f24749092d26249494915232434889052123c4748ed1ca4047e8f51f2374708d51b2334688c918a2a4528bd1822d ++
      wordBlock 11 60 0x718e39c6b8b712e29c3b8870ae19c7b90708e0db2b666c6d91b0b626bad79afb606aed61ad35c6b6d65c0381704dfdbf37c6fadedab34e69ad49aab516a8d41a9b4f6f4de1bcb776dcdbdb9b766e4dd5b8b74 ++
      wordBlock 11 57 0x3b576cecdda3b1764eb9d83ad75ef21e4bc678ef11e2baa752eadd63a874ef0ddfbc0782f09debbe744e85d23a373ee81cf39d738e6dd2ba672ee61ccb9a72ce55ddbbc772ee9dc3b7722e49c9b94).toArray

theorem row1797_length : List.length AlphaIrreducible17Expanded.m1797.bad = 1077 := by decide +kernel

theorem row1797_window0 : Scalars.locatedWindow AlphaIrreducible17Expanded.m1797.bad alpha1betaModes.m1797.bad row1797_addresses 0 100 = true := by decide +kernel

theorem row1797_window1 : Scalars.locatedWindow AlphaIrreducible17Expanded.m1797.bad alpha1betaModes.m1797.bad row1797_addresses 100 100 = true := by decide +kernel

theorem row1797_window2 : Scalars.locatedWindow AlphaIrreducible17Expanded.m1797.bad alpha1betaModes.m1797.bad row1797_addresses 200 87 = true := by decide +kernel

theorem row1797_window3 : Scalars.locatedWindow AlphaIrreducible17Expanded.m1797.bad alpha1betaModes.m1797.bad row1797_addresses 287 70 = true := by decide +kernel

theorem row1797_window4 : Scalars.locatedWindow AlphaIrreducible17Expanded.m1797.bad alpha1betaModes.m1797.bad row1797_addresses 357 59 = true := by decide +kernel

theorem row1797_window5 : Scalars.locatedWindow AlphaIrreducible17Expanded.m1797.bad alpha1betaModes.m1797.bad row1797_addresses 416 53 = true := by decide +kernel

theorem row1797_window6 : Scalars.locatedWindow AlphaIrreducible17Expanded.m1797.bad alpha1betaModes.m1797.bad row1797_addresses 469 48 = true := by decide +kernel

theorem row1797_window7 : Scalars.locatedWindow AlphaIrreducible17Expanded.m1797.bad alpha1betaModes.m1797.bad row1797_addresses 517 44 = true := by decide +kernel

theorem row1797_window8 : Scalars.locatedWindow AlphaIrreducible17Expanded.m1797.bad alpha1betaModes.m1797.bad row1797_addresses 561 41 = true := by decide +kernel

theorem row1797_window9 : Scalars.locatedWindow AlphaIrreducible17Expanded.m1797.bad alpha1betaModes.m1797.bad row1797_addresses 602 39 = true := by decide +kernel

theorem row1797_window10 : Scalars.locatedWindow AlphaIrreducible17Expanded.m1797.bad alpha1betaModes.m1797.bad row1797_addresses 641 36 = true := by decide +kernel

theorem row1797_window11 : Scalars.locatedWindow AlphaIrreducible17Expanded.m1797.bad alpha1betaModes.m1797.bad row1797_addresses 677 35 = true := by decide +kernel

theorem row1797_window12 : Scalars.locatedWindow AlphaIrreducible17Expanded.m1797.bad alpha1betaModes.m1797.bad row1797_addresses 712 33 = true := by decide +kernel

theorem row1797_window13 : Scalars.locatedWindow AlphaIrreducible17Expanded.m1797.bad alpha1betaModes.m1797.bad row1797_addresses 745 32 = true := by decide +kernel

theorem row1797_window14 : Scalars.locatedWindow AlphaIrreducible17Expanded.m1797.bad alpha1betaModes.m1797.bad row1797_addresses 777 30 = true := by decide +kernel

theorem row1797_window15 : Scalars.locatedWindow AlphaIrreducible17Expanded.m1797.bad alpha1betaModes.m1797.bad row1797_addresses 807 29 = true := by decide +kernel

theorem row1797_window16 : Scalars.locatedWindow AlphaIrreducible17Expanded.m1797.bad alpha1betaModes.m1797.bad row1797_addresses 836 28 = true := by decide +kernel

theorem row1797_window17 : Scalars.locatedWindow AlphaIrreducible17Expanded.m1797.bad alpha1betaModes.m1797.bad row1797_addresses 864 28 = true := by decide +kernel

theorem row1797_window18 : Scalars.locatedWindow AlphaIrreducible17Expanded.m1797.bad alpha1betaModes.m1797.bad row1797_addresses 892 27 = true := by decide +kernel

theorem row1797_window19 : Scalars.locatedWindow AlphaIrreducible17Expanded.m1797.bad alpha1betaModes.m1797.bad row1797_addresses 919 26 = true := by decide +kernel

theorem row1797_window20 : Scalars.locatedWindow AlphaIrreducible17Expanded.m1797.bad alpha1betaModes.m1797.bad row1797_addresses 945 25 = true := by decide +kernel

theorem row1797_window21 : Scalars.locatedWindow AlphaIrreducible17Expanded.m1797.bad alpha1betaModes.m1797.bad row1797_addresses 970 25 = true := by decide +kernel

theorem row1797_window22 : Scalars.locatedWindow AlphaIrreducible17Expanded.m1797.bad alpha1betaModes.m1797.bad row1797_addresses 995 24 = true := by decide +kernel

theorem row1797_window23 : Scalars.locatedWindow AlphaIrreducible17Expanded.m1797.bad alpha1betaModes.m1797.bad row1797_addresses 1019 23 = true := by decide +kernel

theorem row1797_window24 : Scalars.locatedWindow AlphaIrreducible17Expanded.m1797.bad alpha1betaModes.m1797.bad row1797_addresses 1042 23 = true := by decide +kernel

theorem row1797_window25 : Scalars.locatedWindow AlphaIrreducible17Expanded.m1797.bad alpha1betaModes.m1797.bad row1797_addresses 1065 12 = true := by decide +kernel

theorem row1797 : Scalars.Receipt GateBits.models[1]! 1797 alpha1betaModes.m1797.bad :=
  Scalars.receipt (m := GateBits.models[1]!) (r := AlphaIrreducible17Modes.m1797) (expanded := AlphaIrreducible17Expanded.m1797.bad)
    (ids := AlphaPrefixes.p32) (addresses := row1797_addresses)
    (by decide +kernel) (by decide +kernel) AlphaScalarPrefixes.p32 AlphaIrreducible17Book.complete1797
    (by decide +kernel) (Scalars.located_of_windows (by have h := (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join row1797_window0 row1797_window1) row1797_window2) row1797_window3) row1797_window4) row1797_window5) row1797_window6) row1797_window7) row1797_window8) row1797_window9) row1797_window10) row1797_window11) row1797_window12) row1797_window13) row1797_window14) row1797_window15) row1797_window16) row1797_window17) row1797_window18) row1797_window19) row1797_window20) row1797_window21) row1797_window22) row1797_window23) row1797_window24) row1797_window25); rw [row1797_length]; exact h))

end Seven.GateSheet.AlphaScalarReceipts30
