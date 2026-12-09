module

public import Draft.Core.GateRowsData.BetaIrreducible0Book
public import Draft.Core.GateRowsData.BetaIrreducible0Expanded
public import Draft.Core.GateRowsData.BetaIrreducible16Book
public import Draft.Core.GateRowsData.BetaIrreducible16Expanded
public import Draft.Core.GateRowsData.BetaIrreducible25Book
public import Draft.Core.GateRowsData.BetaIrreducible25Expanded
public import Draft.Core.GateRowsData.BetaIrreducible27Book
public import Draft.Core.GateRowsData.BetaIrreducible27Expanded
public import Draft.Core.GateRowsData.BetaIrreducible28Book
public import Draft.Core.GateRowsData.BetaIrreducible28Expanded
public import Draft.Core.GateRowsData.BetaIrreducible2Book
public import Draft.Core.GateRowsData.BetaIrreducible2Expanded
public import Draft.Core.GateRowsData.BetaIrreducible30Book
public import Draft.Core.GateRowsData.BetaIrreducible30Expanded
public import Draft.Core.GateRowsData.BetaIrreducible35Book
public import Draft.Core.GateRowsData.BetaIrreducible35Expanded
public import Draft.Core.GateRowsData.BetaIrreducible37Book
public import Draft.Core.GateRowsData.BetaIrreducible37Expanded
public import Draft.Core.GateRowsData.BetaIrreducible6Book
public import Draft.Core.GateRowsData.BetaIrreducible6Expanded
public import Draft.Core.GateRowsData.BetaScalarPrefixes
public import Draft.Core.GateRowsData.beta1betaModesPart0
public import Draft.Core.GateRowsData.beta1betaModesPart2
public import Draft.Core.GateRowsData.beta1betaModesPart3
public import Draft.Core.GateRowsData.beta1betaModesPart4
public import Draft.Core.GateScalarReceipt
public import Draft.Core.GateScalarWindows

@[expose] public section

/-! # Numerical least-prefix receipts for the beta model -/

namespace Seven.GateSheet.BetaScalarReceipts31

open GateBits Scalars

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem row2028 : Scalars.Receipt GateBits.models[3]! 2028 beta1betaModes.m2028.bad :=
  Scalars.receipt (m := GateBits.models[3]!) (r := BetaIrreducible6Modes.m2028) (expanded := BetaIrreducible6Expanded.m2028.bad)
    (ids := BetaPrefixes.p33) (addresses := ([]).toArray)
    (by decide +kernel) (by decide +kernel) BetaScalarPrefixes.p33 BetaIrreducible6Book.complete2028
    (by decide +kernel) (by decide +kernel)

def row2034_addresses : Array Nat := (wordBlock 11 60 0xb015c2b0550a814c290340660c81883005e0b81682c0560a81482804e098128240460881082003e0780e81c0360680c81802e0580a8140260480881001e0380680c0160280480800e0180280400600800800 ++
      wordBlock 11 60 0x2123d0798f21e23c0778ee1da3b0758ea1d23a0738e61ca390718e21c23806f8de1ba3706d8da1b23606b8d61aa1cc390710e01bc3706d0d81ac350690d019c330650c818c310610c017c2f05d0b816c2d059 ++
      wordBlock 11 60 0x28a510a19422825009f93e27a4f09d93a2724e09b93626a4d0999322624c09792e25a4b09592a2524a09392624a490919222424808f91e23a4708d91a2324608b91622a450899122224408790e21a4308590a ++
      wordBlock 11 60 0x47c8f51e23b4748e509a1242284107a0e41a83105a0a41282103a0640a81101a02402800ff9fe3fa7f0fd9fa3f27e0fb9f63ea7d0f99f23e27c0f79ee3da7b0f59ea3d27a0f39e63ca790f194a292520a3946 ++
      wordBlock 11 60 0x632c618bb1662a9d53a2734e49c53826f4dc9b53626b4d49a5342674cc995322634c49853025f4bc9752e25b4b49652c2574ac9552a2534a49452824f49c9352624b4949252424748c915222434849052023f ++
      wordBlock 11 60 0x6aad51a9b526a2d41a7b4e69ad31a5b4a692d21a3b4668ad11a1b42682d019fb3e67acf19db3a672ce19bb3666acd199b32662cc197b2e65acb195b2a652ca193b2664ac9191b22642c818fb1e63ac718db1a ++
      wordBlock 11 60 0x280200480600e0440800f01c0300680a0160040000500800c013c077eef9debbc776ee9dcbb876eed9dabb4766ec9d8b6e6dadb1b5b6a6d2da1b3b666cad91b1b626c2d81afb5e6bad71adb5a6b2d61abb56 ++
      wordBlock 11 60 0x196334648ca19031c618c218a310630bd17c2e85c8b816e3005f8c11782ec5b0b51682cc2684c09e1382404908a118238510a0128258430841102083f0800f41f03b0780e41d03606a0dc1c01302405c0b015 ++
      wordBlock 11 60 0x35e6c0d71ad3566b0d51a936e6d8dc1b53666c8da1b1346690d09a220e41884105206408821012003fc7f0fd1f83ec7d0f91f03dc7b0f51b63706c8da1ae3606a8d61c037c6f0dd1a43446a0d31a033c670cc ++
      wordBlock 11 60 0x428854f59ec3d47a4f69ee3cc794f19e43ce7a0f11e13ba778ed9dc3b075ceb1d53c077ced1d93a874ce91d139e734e81ce396724e61ca3786ecdd1b935069cd31a5384710e19c137c700df9bd39071ce31c5 ++
      wordBlock 11 60 0x5d6b9d742de5bab717baf85e2bc177aee5dab95732e45c6b856fae25c0b656c2db5b48e11ba3646a8cd1a2324628bd1822e45a8a91622b4508a513a264488950da1c42e8590c2194468891022143c87d0ea1a ++
      wordBlock 11 60 0x63cc7d9031d644c8d9232162cc5d8c315634c6d8e319658cad95329650c9d93325626c498a31061ec4581301606c117dafc61cc358630a616c258330860ec157fb005fcbf57d2f95ecbd57a2f35e4ba974aec ++
      wordBlock 11 60 0x742e89d6bae75eec1d43a7754ea5cfba072ce55c9b94734e65cbb98716e31c6b8e708e19c2b83710e29c4b87738e6dcf39d720e3dc93916eadd9b9b746f2de9bbb786e2dc9b7b706fadf9be37b702e09c037f ++
      wordBlock 11 60 0x1021e03d0790f61f04007f0fc1f43a8740ee1d80a8140260480b81601a0300580a010024030070200440700f0060080080000a0120fc2084308a0ec1e83906e0cc1a83105e0a41382d055d5bac748e8dd33a5 ++
      wordBlock 11 60 0x1ae3586a8df1c03746f0db1b83646d0af1602b8568a814e2ac560aa1522c4590a614a2744e0a013e278518a41362684c89812e2584a8a21422484889412622c4608a1122404788810c21c4708d10a21041882 ++
      wordBlock 11 60 0x31a630c59722e25c0b796a2d259cb41662ca58cb216e2da5b0b5988314624c398430c614c1981300608bf97d2f85f8bd9612c457cb015d2b8578ad9592b0568ab9512a4540a794d29c530a59562aa550a98d8 ++
      wordBlock 11 60 0x51aa2544284506a1d43282502a013fa7a4f29f13da7e4fa9e142a774ec7a4f51ed3dc7b0f59e33c87a0f39e53cc668cc99f340674cf19832e658ca994326670cd992322640c79792f05e8bb9752e85d8b998e ++
      wordBlock 11 60 0x584b05602be57eb4d692d15a0af55e2ab554aa553aa856ead95cab8576ae9532a5548ad15aaa2542a8d5029f566ac5592b055cab557aac53ca754e29b530a5d4b294526a554ca9a522a4945a8a51ea414728c ++
      wordBlock 11 60 0x786f05e23c678ef15e43d17a4f4dea3ce7a0f3de6bca798f2de4b1c636c698cb1862ec598ab2664eca192b2a656cb194b1e63ec818eb22646c9190ace59eb35652cc596b556a2d75acb2164ac458eb1961ac5 ++
      wordBlock 11 60 0x81700e0340580901e0540981104207c12822fe9fcc02803001ffbf87eeff5ff3fb7f8fd5fb3f37e8fc9f8be67d0f95f3be27c8f85f1bef7e0fb5f73df7bcf81eebdb7b4f71ecbeb7d8fa5f53d87aef59eabc2 ++
      wordBlock 11 3 0x103a06c0c).toArray

theorem row2034_length : List.length BetaIrreducible2Expanded.m2034.bad = 1203 := by decide +kernel

theorem row2034_window0 : Scalars.locatedWindow BetaIrreducible2Expanded.m2034.bad beta1betaModes.m2034.bad row2034_addresses 0 100 = true := by decide +kernel

theorem row2034_window1 : Scalars.locatedWindow BetaIrreducible2Expanded.m2034.bad beta1betaModes.m2034.bad row2034_addresses 100 100 = true := by decide +kernel

theorem row2034_window2 : Scalars.locatedWindow BetaIrreducible2Expanded.m2034.bad beta1betaModes.m2034.bad row2034_addresses 200 87 = true := by decide +kernel

theorem row2034_window3 : Scalars.locatedWindow BetaIrreducible2Expanded.m2034.bad beta1betaModes.m2034.bad row2034_addresses 287 70 = true := by decide +kernel

theorem row2034_window4 : Scalars.locatedWindow BetaIrreducible2Expanded.m2034.bad beta1betaModes.m2034.bad row2034_addresses 357 59 = true := by decide +kernel

theorem row2034_window5 : Scalars.locatedWindow BetaIrreducible2Expanded.m2034.bad beta1betaModes.m2034.bad row2034_addresses 416 53 = true := by decide +kernel

theorem row2034_window6 : Scalars.locatedWindow BetaIrreducible2Expanded.m2034.bad beta1betaModes.m2034.bad row2034_addresses 469 48 = true := by decide +kernel

theorem row2034_window7 : Scalars.locatedWindow BetaIrreducible2Expanded.m2034.bad beta1betaModes.m2034.bad row2034_addresses 517 44 = true := by decide +kernel

theorem row2034_window8 : Scalars.locatedWindow BetaIrreducible2Expanded.m2034.bad beta1betaModes.m2034.bad row2034_addresses 561 41 = true := by decide +kernel

theorem row2034_window9 : Scalars.locatedWindow BetaIrreducible2Expanded.m2034.bad beta1betaModes.m2034.bad row2034_addresses 602 39 = true := by decide +kernel

theorem row2034_window10 : Scalars.locatedWindow BetaIrreducible2Expanded.m2034.bad beta1betaModes.m2034.bad row2034_addresses 641 36 = true := by decide +kernel

theorem row2034_window11 : Scalars.locatedWindow BetaIrreducible2Expanded.m2034.bad beta1betaModes.m2034.bad row2034_addresses 677 35 = true := by decide +kernel

theorem row2034_window12 : Scalars.locatedWindow BetaIrreducible2Expanded.m2034.bad beta1betaModes.m2034.bad row2034_addresses 712 33 = true := by decide +kernel

theorem row2034_window13 : Scalars.locatedWindow BetaIrreducible2Expanded.m2034.bad beta1betaModes.m2034.bad row2034_addresses 745 32 = true := by decide +kernel

theorem row2034_window14 : Scalars.locatedWindow BetaIrreducible2Expanded.m2034.bad beta1betaModes.m2034.bad row2034_addresses 777 30 = true := by decide +kernel

theorem row2034_window15 : Scalars.locatedWindow BetaIrreducible2Expanded.m2034.bad beta1betaModes.m2034.bad row2034_addresses 807 29 = true := by decide +kernel

theorem row2034_window16 : Scalars.locatedWindow BetaIrreducible2Expanded.m2034.bad beta1betaModes.m2034.bad row2034_addresses 836 28 = true := by decide +kernel

theorem row2034_window17 : Scalars.locatedWindow BetaIrreducible2Expanded.m2034.bad beta1betaModes.m2034.bad row2034_addresses 864 28 = true := by decide +kernel

theorem row2034_window18 : Scalars.locatedWindow BetaIrreducible2Expanded.m2034.bad beta1betaModes.m2034.bad row2034_addresses 892 27 = true := by decide +kernel

theorem row2034_window19 : Scalars.locatedWindow BetaIrreducible2Expanded.m2034.bad beta1betaModes.m2034.bad row2034_addresses 919 26 = true := by decide +kernel

theorem row2034_window20 : Scalars.locatedWindow BetaIrreducible2Expanded.m2034.bad beta1betaModes.m2034.bad row2034_addresses 945 25 = true := by decide +kernel

theorem row2034_window21 : Scalars.locatedWindow BetaIrreducible2Expanded.m2034.bad beta1betaModes.m2034.bad row2034_addresses 970 25 = true := by decide +kernel

theorem row2034_window22 : Scalars.locatedWindow BetaIrreducible2Expanded.m2034.bad beta1betaModes.m2034.bad row2034_addresses 995 24 = true := by decide +kernel

theorem row2034_window23 : Scalars.locatedWindow BetaIrreducible2Expanded.m2034.bad beta1betaModes.m2034.bad row2034_addresses 1019 23 = true := by decide +kernel

theorem row2034_window24 : Scalars.locatedWindow BetaIrreducible2Expanded.m2034.bad beta1betaModes.m2034.bad row2034_addresses 1042 23 = true := by decide +kernel

theorem row2034_window25 : Scalars.locatedWindow BetaIrreducible2Expanded.m2034.bad beta1betaModes.m2034.bad row2034_addresses 1065 22 = true := by decide +kernel

theorem row2034_window26 : Scalars.locatedWindow BetaIrreducible2Expanded.m2034.bad beta1betaModes.m2034.bad row2034_addresses 1087 22 = true := by decide +kernel

theorem row2034_window27 : Scalars.locatedWindow BetaIrreducible2Expanded.m2034.bad beta1betaModes.m2034.bad row2034_addresses 1109 22 = true := by decide +kernel

theorem row2034_window28 : Scalars.locatedWindow BetaIrreducible2Expanded.m2034.bad beta1betaModes.m2034.bad row2034_addresses 1131 21 = true := by decide +kernel

theorem row2034_window29 : Scalars.locatedWindow BetaIrreducible2Expanded.m2034.bad beta1betaModes.m2034.bad row2034_addresses 1152 21 = true := by decide +kernel

theorem row2034_window30 : Scalars.locatedWindow BetaIrreducible2Expanded.m2034.bad beta1betaModes.m2034.bad row2034_addresses 1173 20 = true := by decide +kernel

theorem row2034_window31 : Scalars.locatedWindow BetaIrreducible2Expanded.m2034.bad beta1betaModes.m2034.bad row2034_addresses 1193 10 = true := by decide +kernel

theorem row2034 : Scalars.Receipt GateBits.models[3]! 2034 beta1betaModes.m2034.bad :=
  Scalars.receipt (m := GateBits.models[3]!) (r := BetaIrreducible2Modes.m2034) (expanded := BetaIrreducible2Expanded.m2034.bad)
    (ids := BetaPrefixes.p33) (addresses := row2034_addresses)
    (by decide +kernel) (by decide +kernel) BetaScalarPrefixes.p33 BetaIrreducible2Book.complete2034
    (by decide +kernel) (Scalars.located_of_windows (by have h := (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join row2034_window0 row2034_window1) row2034_window2) row2034_window3) row2034_window4) row2034_window5) row2034_window6) row2034_window7) row2034_window8) row2034_window9) row2034_window10) row2034_window11) row2034_window12) row2034_window13) row2034_window14) row2034_window15) row2034_window16) row2034_window17) row2034_window18) row2034_window19) row2034_window20) row2034_window21) row2034_window22) row2034_window23) row2034_window24) row2034_window25) row2034_window26) row2034_window27) row2034_window28) row2034_window29) row2034_window30) row2034_window31); rw [row2034_length]; exact h))

def row2052_addresses : Array Nat := (wordBlock 10 60 0xec3a0e4380dc360d4340cc320c4300bc2e0b42c0ac2a0a42809c260942408c220842007c1e0741c06c1a0641805c160541404c120441003c0e0340c02c0a0240801c060140400c0200400 ++
      wordBlock 10 60 0x42d0a4250841d064150440d02374dc36cda364d835cd6354d430cc2304c02fcbe2f4bc2ecba2e4b82dcb62d4b41ac6a1a46819c661946418c621846017c5e1745c16c5a1645815c5615454 ++
      wordBlock 10 60 0x6ddb656d5a5655855d565555454d525455053d4e5354c52d4a5254851d465154450d42505404fd3e4f53c4ed3a48d224852047d1e4751c46d1a4651845d164551444d124451043d0e4350c ++
      wordBlock 10 60 0x280b0200901c0604c1205c16054140380f0300d04410004000140400c027c1ef7b9ed7b1d6755d474dd2745d073dce735cc72dca725c871dc6715c470dc2705c06fdbe6f5bc6edba6e5b8 ++
      wordBlock 10 60 0x2ccb22c4b02acaa29ca628ca2284a027c9e2bcae2b4ac2a4a8294a42709d14c521445012c4a1344c110451084313c4e11c46124480f43c104400fc3e0741c07c1e0641806c1a08c2208420 ++
      wordBlock 10 60 0x4e5384dd364c9334b12d499274d5344c1314b92f4a92b4a52849125421094350c4290b4110540d0241907405003e4f83fcfe3ecfa3f4fc344d034cd2334cc320c931cc633cce32cca310c5 ++
      wordBlock 10 60 0x79de377de0775de771db789e175dd8765da6f9bf6e9bb6d9b7705c06f5bc6e1b96c9b36d1b56c1b16b9af685a068da267d9e6719d6a9ab6a5a86b1ad699a7691a565997655946659866d9a ++
      wordBlock 10 60 0x1ec7a1b46c1bc6e1dc761d4741e47806c1a064180842008c220741c07c1e03c0e0340c0441001c060280b02009058170501504c1200c02004000140483e0e8360c82dea7ade87a5e5791e6 ++
      wordBlock 10 60 0x3c4f03bcee3dcf63d4f43acea3b4ec394e43a0e938ce239ce6384e0378df2649826c9a23c8e25c96224882348c22c8a24c922549421c86244902108520c82204801cc721c4701fc7e1f47c ++
      wordBlock 10 60 0x6258862d8a5fd7e601816118560d825f57c5ed7a5c9735e1795dd765d5745c1715b96f595645b16d58d625a96b57d5e58560599675a1695755c42d0a421094310d4090341907415043ccf2 ++
      wordBlock 10 48 0x8220982a0681e048160280dfd7f1ff7f9fb802017e9f97e1f77d9f57c5f27d1f36edba701c16e5b86f9bf6d9b76f1bd6398f645906358c6499361d86).toArray

theorem row2052_length : List.length BetaIrreducible0Expanded.m2052.bad = 648 := by decide +kernel

theorem row2052_window0 : Scalars.locatedWindow BetaIrreducible0Expanded.m2052.bad beta1betaModes.m2052.bad row2052_addresses 0 100 = true := by decide +kernel

theorem row2052_window1 : Scalars.locatedWindow BetaIrreducible0Expanded.m2052.bad beta1betaModes.m2052.bad row2052_addresses 100 100 = true := by decide +kernel

theorem row2052_window2 : Scalars.locatedWindow BetaIrreducible0Expanded.m2052.bad beta1betaModes.m2052.bad row2052_addresses 200 87 = true := by decide +kernel

theorem row2052_window3 : Scalars.locatedWindow BetaIrreducible0Expanded.m2052.bad beta1betaModes.m2052.bad row2052_addresses 287 70 = true := by decide +kernel

theorem row2052_window4 : Scalars.locatedWindow BetaIrreducible0Expanded.m2052.bad beta1betaModes.m2052.bad row2052_addresses 357 59 = true := by decide +kernel

theorem row2052_window5 : Scalars.locatedWindow BetaIrreducible0Expanded.m2052.bad beta1betaModes.m2052.bad row2052_addresses 416 53 = true := by decide +kernel

theorem row2052_window6 : Scalars.locatedWindow BetaIrreducible0Expanded.m2052.bad beta1betaModes.m2052.bad row2052_addresses 469 48 = true := by decide +kernel

theorem row2052_window7 : Scalars.locatedWindow BetaIrreducible0Expanded.m2052.bad beta1betaModes.m2052.bad row2052_addresses 517 44 = true := by decide +kernel

theorem row2052_window8 : Scalars.locatedWindow BetaIrreducible0Expanded.m2052.bad beta1betaModes.m2052.bad row2052_addresses 561 41 = true := by decide +kernel

theorem row2052_window9 : Scalars.locatedWindow BetaIrreducible0Expanded.m2052.bad beta1betaModes.m2052.bad row2052_addresses 602 39 = true := by decide +kernel

theorem row2052_window10 : Scalars.locatedWindow BetaIrreducible0Expanded.m2052.bad beta1betaModes.m2052.bad row2052_addresses 641 7 = true := by decide +kernel

theorem row2052 : Scalars.Receipt GateBits.models[3]! 2052 beta1betaModes.m2052.bad :=
  Scalars.receipt (m := GateBits.models[3]!) (r := BetaIrreducible0Modes.m2052) (expanded := BetaIrreducible0Expanded.m2052.bad)
    (ids := BetaPrefixes.p33) (addresses := row2052_addresses)
    (by decide +kernel) (by decide +kernel) BetaScalarPrefixes.p33 BetaIrreducible0Book.complete2052
    (by decide +kernel) (Scalars.located_of_windows (by have h := (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join row2052_window0 row2052_window1) row2052_window2) row2052_window3) row2052_window4) row2052_window5) row2052_window6) row2052_window7) row2052_window8) row2052_window9) row2052_window10); rw [row2052_length]; exact h))

theorem row2276 : Scalars.Receipt GateBits.models[3]! 2276 beta1betaModes.m2276.bad :=
  Scalars.receipt (m := GateBits.models[3]!) (r := BetaIrreducible37Modes.m2276) (expanded := BetaIrreducible37Expanded.m2276.bad)
    (ids := BetaPrefixes.p33) (addresses := ([]).toArray)
    (by decide +kernel) (by decide +kernel) BetaScalarPrefixes.p33 BetaIrreducible37Book.complete2276
    (by decide +kernel) (by decide +kernel)

theorem row2281 : Scalars.Receipt GateBits.models[3]! 2281 beta1betaModes.m2281.bad :=
  Scalars.receipt (m := GateBits.models[3]!) (r := BetaIrreducible27Modes.m2281) (expanded := BetaIrreducible27Expanded.m2281.bad)
    (ids := BetaPrefixes.p33) (addresses := (wordBlock 2 3 0x24).toArray)
    (by decide +kernel) (by decide +kernel) BetaScalarPrefixes.p33 BetaIrreducible27Book.complete2281
    (by decide +kernel) (by decide +kernel)

theorem row2284 : Scalars.Receipt GateBits.models[3]! 2284 beta1betaModes.m2284.bad :=
  Scalars.receipt (m := GateBits.models[3]!) (r := BetaIrreducible30Modes.m2284) (expanded := BetaIrreducible30Expanded.m2284.bad)
    (ids := BetaPrefixes.p331) (addresses := (wordBlock 6 48 0xa207dd79c6d865a5c8103142a669648e188e3d03470c51019d65544d244c2ca2461440c0).toArray)
    (by decide +kernel) (by decide +kernel) BetaScalarPrefixes.p331 BetaIrreducible30Book.complete2284
    (by decide +kernel) (by decide +kernel)

theorem row2288 : Scalars.Receipt GateBits.models[3]! 2288 beta1betaModes.m2288.bad :=
  Scalars.receipt (m := GateBits.models[3]!) (r := BetaIrreducible35Modes.m2288) (expanded := BetaIrreducible35Expanded.m2288.bad)
    (ids := BetaPrefixes.p33) (addresses := (wordBlock 5 18 0x1cd62d498c1e32910730820).toArray)
    (by decide +kernel) (by decide +kernel) BetaScalarPrefixes.p33 BetaIrreducible35Book.complete2288
    (by decide +kernel) (by decide +kernel)

theorem row2290 : Scalars.Receipt GateBits.models[3]! 2290 beta1betaModes.m2290.bad :=
  Scalars.receipt (m := GateBits.models[3]!) (r := BetaIrreducible28Modes.m2290) (expanded := BetaIrreducible28Expanded.m2290.bad)
    (ids := BetaPrefixes.p331) (addresses := (wordBlock 6 60 0xdb5c729648a37de76181c6da619fbcf7aef9e29a279924503533ce30a2f0beeb6caea5d65542481c61440c2040 ++
      wordBlock 6 3 0x37d33).toArray)
    (by decide +kernel) (by decide +kernel) BetaScalarPrefixes.p331 BetaIrreducible28Book.complete2290
    (by decide +kernel) (by decide +kernel)

theorem row2292 : Scalars.Receipt GateBits.models[3]! 2292 beta1betaModes.m2292.bad :=
  Scalars.receipt (m := GateBits.models[3]!) (r := BetaIrreducible16Modes.m2292) (expanded := BetaIrreducible16Expanded.m2292.bad)
    (ids := BetaPrefixes.p33) (addresses := (wordBlock 5 30 0x297b4a758c1eeef379c68a7311ac5a92818820).toArray)
    (by decide +kernel) (by decide +kernel) BetaScalarPrefixes.p33 BetaIrreducible16Book.complete2292
    (by decide +kernel) (by decide +kernel)

theorem row2299 : Scalars.Receipt GateBits.models[3]! 2299 beta1betaModes.m2299.bad :=
  Scalars.receipt (m := GateBits.models[3]!) (r := BetaIrreducible25Modes.m2299) (expanded := BetaIrreducible25Expanded.m2299.bad)
    (ids := BetaPrefixes.p33) (addresses := ([]).toArray)
    (by decide +kernel) (by decide +kernel) BetaScalarPrefixes.p33 BetaIrreducible25Book.complete2299
    (by decide +kernel) (by decide +kernel)

end Seven.GateSheet.BetaScalarReceipts31
