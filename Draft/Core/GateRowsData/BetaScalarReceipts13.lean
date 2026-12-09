module

public import Draft.Core.GateRowsData.ScalarOrbit3x1108Join
public import Draft.Core.GateRowsData.BetaIrreducible19Book
public import Draft.Core.GateRowsData.BetaIrreducible19Expanded
public import Draft.Core.GateRowsData.BetaIrreducible8Book
public import Draft.Core.GateRowsData.BetaIrreducible8Expanded
public import Draft.Core.GateRowsData.BetaScalarPrefixes
public import Draft.Core.GateRowsData.beta1betaModesPart1
public import Draft.Core.GateRowsData.beta1betaModesPart2
public import Draft.Core.GateScalarReceipt
public import Draft.Core.GateScalarWindows

@[expose] public section

/-! # Numerical least-prefix receipts for the beta model -/

namespace Seven.GateSheet.BetaScalarReceipts13

open GateBits Scalars

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem row1108 : Scalars.Receipt GateBits.models[3]! 1108 beta1betaModes.m1108.bad :=
  ScalarOrbit3x1108.receipt (ids := BetaPrefixes.p331)
    BetaScalarPrefixes.p331 BetaIrreducible19Book.complete1108

def row1110_addresses : Array Nat := (wordBlock 11 60 0xca190318620c21802f85e0ba1702d85a0b21602b8560aa150298520a21402784e09a1302584a0921201d0390700dc1b0350660c81883005e0b81681b0340640680c0160280480800e0180280400600800800 ++
      wordBlock 11 60 0x1a033c670cd19832c650c919031c630c518830c610c11802fc5f0bd1782ec5d0b91702dc5b0b51682cc590b11602bc570ad1582ac550a915029c530760ea1d0398720e21c03786e0da1b03586a0d21a033866 ++
      wordBlock 11 60 0x3ba770ed9da3b2760eb9d63aa750e99d23a2740e79ce39a730e59ca392720df9be37a6f0790f11e03bc770ed1d83ac750e91d039c730e51c838c710e11c037c6f0dd1b836c6d0d91b035c6b0d51a834c690d1 ++
      wordBlock 11 60 0x562ac157aae552aa153aa64648c51822f45c8b51622b4548a51422744c895122234448851021f43c8750e21b4348650c21742c8550a2134248450820f41c8350620b4147a0f39e63ca790f19e23c2780ef9de ++
      wordBlock 11 60 0x61ec3986b0c616c2984b0860ec1982b04606c0980b005febf97eafc5f6be97caf85eebd97aaf45e6bc978af05debb976aec5d6ba974ae85ceb9972ae45c6b8970ae05beb3966acc596b2964ac858ab1159ab2 ++
      wordBlock 11 60 0x726e49c8b9071ee39c6b8c716e29c4b8870ee19c2b84706e09c0b806fedf9beb7c6f6de9bcb786eedd9bab746e6dc9b8b706dec9992b24646c8990b2063ec798eb1c636c698cb1862ec598ab14626c4988b10 ++
      wordBlock 11 60 0x92724a48c9091f23a46c8c91722a44c8890f21a42c8490720a40c808ff1fa3ec7c8f71ea3cc788ef1da3ac748e71ca38c6c8d31a22fc588af15a2ac548a6e89d0ba073ee79ceb9c736e69ccb9872ee59cab94 ++
      wordBlock 11 60 0x8c114220420680c01782e05a0c81882a0580ac0b01402404c0801802e0540880f01c004000029af35a6acd49a734a68cd099f33a66ccc99732a64cc898f31a62cc498730a60cc097f2fa5ecbc9772ea5cc94 ++
      wordBlock 11 60 0x2ee5c8b89782f25d8b99752e85c0b78a5148288518a113c2804f89b13425c4c0961202544a0931242444e09d1322384688c11e21c4288310c2104107b0f82284488b1101fc3f07d1022003d0780ee1e423843 ++
      wordBlock 11 60 0x3766e8d99b43646c4d81af36a6b8d69ab3546a4d41a534868cd11a734c67cd09a033866cce99131862cc418731c634c518930c5fcbf17c2f6600be97a334658ca99832e664ca193324640c798530860cc1181 ++
      wordBlock 11 60 0x516a1d4428450aa3d48289514a1940a804fea0d4127e4fa82104a05404811019ff3fc81d032014007d0f99ef3e27c0f91fd3f67f0fc1f73f47e4fb1f53dc7b4f61eb3d27a8e19c0384704dc9b736c6e0d619e ++
      wordBlock 11 60 0x692d219f33d676d05a033f678ce99cb2e656ca994b2d658b756f2dc5b6b696cad858eb19612be586b05602bf55aab155aaa53ca694ca9b52ea514b295548a8d502a5544a854fa9c53aa6148a93524a394628d ++
      wordBlock 11 60 0x8690be1242383eda5b536c6d6d9db13646c6d75b0b606bed79ae36d6dcda1b33656aad51a93536b2d69ac3576acd45a834f6b6d19a2b44686d099bb36668cc99c335666cc59832f64eca1a634769cd35a5b4a ++
      wordBlock 11 60 0x93725e4b4708d51ae33c5e8bb1722dc5a8b31262544f8a113a26c4c89710a20c528a311e2344588910e2444087b0fa1fc3c8770e61d4318610b215c2884d0ba16c2a85309e12c228430821bc368670ca1c435 ++
      wordBlock 11 60 0xa5d4e29cd37a6d4d69a530a594b693527a4948e90525a454869552ba534a28fd1ea3b4728dcaf95d2a6544a79672d25bcb896d2d6594b19612b2554ad95729a52c9d9392664c49594728a4fc9e9492865049a ++
      wordBlock 11 60 0x23e428849082163e483905208418818f81ee404801021fe3f87e8fa1f83ec7a0f61ea3cc1e8400820fc1f03c0760b8168320620c0178270520a01002604a0900f8220460781081d03800001001a634ca99d2f ++
      wordBlock 11 60 0x296518a514928a4cc991352624d09812f27e510a193d2784f8a11412804b89693b2744e49c1372504b0959292544989292424e48c9111e23a4708d91a23045c8c9212404588a9142244448810f21c44c8610d ++
      wordBlock 11 60 0x48a91121a414808fd1ba364748e51aa3847c8f51e23b4688cce39c5388718ae15e2ba56cb715a2da5b0aa1532b0564ab9562aa548a896b2d45a4b41652c858cb11672cc580af96129e538a813629a530a4147 ++
      wordBlock 11 60 0x56cad55bab44e29e93e27b4e09b936a6f4ee9d93aa794e89e139a6c4d69c9352694d09813125f4c299d3325e4ba9953225c4b698d2ba564b49612ca554a8935262534a29412924b49492124a4f49c91d23242 ++
      wordBlock 11 60 0x79af49e8bcb7aeebdd73b2762ec1e3bc6794f15e4bc4790f0de13c1758eb5de3bb780efddd3b977cef5d5baa74eea5d33a5750e91d1bb876eed9dabb4766b5d6b2d15aab5169ad25a0b3d5daba57aae55c2bc ++
      wordBlock 11 60 0x83105e0b415833016033f17e1001ffc047fd00e013fd7f9005fdbef7dcfb5fd3f97ecfd5fa3f87eefb1f9bf27d6f91f2be37c4fa9efbe17c0f79eebdc7b6f69ecbe87d2f61f3be67acf55e9bd479ef41e73cc ++
      wordBlock 11 60 0x9ed3de7acf49f13e6754eb9d93c6784f39e53a274cdb9b939a73cda9cb392704df9c7386714d99b13766f46f8db1ba334638c5196324618c103e0840e81b05209c1182507a0ec1c83701e0540b8130220641a ++
      wordBlock 11 36 0xa314668d510a234528ad17a2d44e87d12a1d4367f4ffa1942e83d0aa1342282d06a0940e80d00a053f67e4fa9f73b677cee).toArray

theorem row1110_length : List.length BetaIrreducible8Expanded.m1110.bad = 1356 := by decide +kernel

theorem row1110_window0 : Scalars.locatedWindow BetaIrreducible8Expanded.m1110.bad beta1betaModes.m1110.bad row1110_addresses 0 100 = true := by decide +kernel

theorem row1110_window1 : Scalars.locatedWindow BetaIrreducible8Expanded.m1110.bad beta1betaModes.m1110.bad row1110_addresses 100 100 = true := by decide +kernel

theorem row1110_window2 : Scalars.locatedWindow BetaIrreducible8Expanded.m1110.bad beta1betaModes.m1110.bad row1110_addresses 200 87 = true := by decide +kernel

theorem row1110_window3 : Scalars.locatedWindow BetaIrreducible8Expanded.m1110.bad beta1betaModes.m1110.bad row1110_addresses 287 70 = true := by decide +kernel

theorem row1110_window4 : Scalars.locatedWindow BetaIrreducible8Expanded.m1110.bad beta1betaModes.m1110.bad row1110_addresses 357 59 = true := by decide +kernel

theorem row1110_window5 : Scalars.locatedWindow BetaIrreducible8Expanded.m1110.bad beta1betaModes.m1110.bad row1110_addresses 416 53 = true := by decide +kernel

theorem row1110_window6 : Scalars.locatedWindow BetaIrreducible8Expanded.m1110.bad beta1betaModes.m1110.bad row1110_addresses 469 48 = true := by decide +kernel

theorem row1110_window7 : Scalars.locatedWindow BetaIrreducible8Expanded.m1110.bad beta1betaModes.m1110.bad row1110_addresses 517 44 = true := by decide +kernel

theorem row1110_window8 : Scalars.locatedWindow BetaIrreducible8Expanded.m1110.bad beta1betaModes.m1110.bad row1110_addresses 561 41 = true := by decide +kernel

theorem row1110_window9 : Scalars.locatedWindow BetaIrreducible8Expanded.m1110.bad beta1betaModes.m1110.bad row1110_addresses 602 39 = true := by decide +kernel

theorem row1110_window10 : Scalars.locatedWindow BetaIrreducible8Expanded.m1110.bad beta1betaModes.m1110.bad row1110_addresses 641 36 = true := by decide +kernel

theorem row1110_window11 : Scalars.locatedWindow BetaIrreducible8Expanded.m1110.bad beta1betaModes.m1110.bad row1110_addresses 677 35 = true := by decide +kernel

theorem row1110_window12 : Scalars.locatedWindow BetaIrreducible8Expanded.m1110.bad beta1betaModes.m1110.bad row1110_addresses 712 33 = true := by decide +kernel

theorem row1110_window13 : Scalars.locatedWindow BetaIrreducible8Expanded.m1110.bad beta1betaModes.m1110.bad row1110_addresses 745 32 = true := by decide +kernel

theorem row1110_window14 : Scalars.locatedWindow BetaIrreducible8Expanded.m1110.bad beta1betaModes.m1110.bad row1110_addresses 777 30 = true := by decide +kernel

theorem row1110_window15 : Scalars.locatedWindow BetaIrreducible8Expanded.m1110.bad beta1betaModes.m1110.bad row1110_addresses 807 29 = true := by decide +kernel

theorem row1110_window16 : Scalars.locatedWindow BetaIrreducible8Expanded.m1110.bad beta1betaModes.m1110.bad row1110_addresses 836 28 = true := by decide +kernel

theorem row1110_window17 : Scalars.locatedWindow BetaIrreducible8Expanded.m1110.bad beta1betaModes.m1110.bad row1110_addresses 864 28 = true := by decide +kernel

theorem row1110_window18 : Scalars.locatedWindow BetaIrreducible8Expanded.m1110.bad beta1betaModes.m1110.bad row1110_addresses 892 27 = true := by decide +kernel

theorem row1110_window19 : Scalars.locatedWindow BetaIrreducible8Expanded.m1110.bad beta1betaModes.m1110.bad row1110_addresses 919 26 = true := by decide +kernel

theorem row1110_window20 : Scalars.locatedWindow BetaIrreducible8Expanded.m1110.bad beta1betaModes.m1110.bad row1110_addresses 945 25 = true := by decide +kernel

theorem row1110_window21 : Scalars.locatedWindow BetaIrreducible8Expanded.m1110.bad beta1betaModes.m1110.bad row1110_addresses 970 25 = true := by decide +kernel

theorem row1110_window22 : Scalars.locatedWindow BetaIrreducible8Expanded.m1110.bad beta1betaModes.m1110.bad row1110_addresses 995 24 = true := by decide +kernel

theorem row1110_window23 : Scalars.locatedWindow BetaIrreducible8Expanded.m1110.bad beta1betaModes.m1110.bad row1110_addresses 1019 23 = true := by decide +kernel

theorem row1110_window24 : Scalars.locatedWindow BetaIrreducible8Expanded.m1110.bad beta1betaModes.m1110.bad row1110_addresses 1042 23 = true := by decide +kernel

theorem row1110_window25 : Scalars.locatedWindow BetaIrreducible8Expanded.m1110.bad beta1betaModes.m1110.bad row1110_addresses 1065 22 = true := by decide +kernel

theorem row1110_window26 : Scalars.locatedWindow BetaIrreducible8Expanded.m1110.bad beta1betaModes.m1110.bad row1110_addresses 1087 22 = true := by decide +kernel

theorem row1110_window27 : Scalars.locatedWindow BetaIrreducible8Expanded.m1110.bad beta1betaModes.m1110.bad row1110_addresses 1109 22 = true := by decide +kernel

theorem row1110_window28 : Scalars.locatedWindow BetaIrreducible8Expanded.m1110.bad beta1betaModes.m1110.bad row1110_addresses 1131 21 = true := by decide +kernel

theorem row1110_window29 : Scalars.locatedWindow BetaIrreducible8Expanded.m1110.bad beta1betaModes.m1110.bad row1110_addresses 1152 21 = true := by decide +kernel

theorem row1110_window30 : Scalars.locatedWindow BetaIrreducible8Expanded.m1110.bad beta1betaModes.m1110.bad row1110_addresses 1173 20 = true := by decide +kernel

theorem row1110_window31 : Scalars.locatedWindow BetaIrreducible8Expanded.m1110.bad beta1betaModes.m1110.bad row1110_addresses 1193 20 = true := by decide +kernel

theorem row1110_window32 : Scalars.locatedWindow BetaIrreducible8Expanded.m1110.bad beta1betaModes.m1110.bad row1110_addresses 1213 20 = true := by decide +kernel

theorem row1110_window33 : Scalars.locatedWindow BetaIrreducible8Expanded.m1110.bad beta1betaModes.m1110.bad row1110_addresses 1233 19 = true := by decide +kernel

theorem row1110_window34 : Scalars.locatedWindow BetaIrreducible8Expanded.m1110.bad beta1betaModes.m1110.bad row1110_addresses 1252 19 = true := by decide +kernel

theorem row1110_window35 : Scalars.locatedWindow BetaIrreducible8Expanded.m1110.bad beta1betaModes.m1110.bad row1110_addresses 1271 19 = true := by decide +kernel

theorem row1110_window36 : Scalars.locatedWindow BetaIrreducible8Expanded.m1110.bad beta1betaModes.m1110.bad row1110_addresses 1290 19 = true := by decide +kernel

theorem row1110_window37 : Scalars.locatedWindow BetaIrreducible8Expanded.m1110.bad beta1betaModes.m1110.bad row1110_addresses 1309 18 = true := by decide +kernel

theorem row1110_window38 : Scalars.locatedWindow BetaIrreducible8Expanded.m1110.bad beta1betaModes.m1110.bad row1110_addresses 1327 18 = true := by decide +kernel

theorem row1110_window39 : Scalars.locatedWindow BetaIrreducible8Expanded.m1110.bad beta1betaModes.m1110.bad row1110_addresses 1345 11 = true := by decide +kernel

theorem row1110 : Scalars.Receipt GateBits.models[3]! 1110 beta1betaModes.m1110.bad :=
  Scalars.receipt (m := GateBits.models[3]!) (r := BetaIrreducible8Modes.m1110) (expanded := BetaIrreducible8Expanded.m1110.bad)
    (ids := BetaPrefixes.p331) (addresses := row1110_addresses)
    (by decide +kernel) (by decide +kernel) BetaScalarPrefixes.p331 BetaIrreducible8Book.complete1110
    (by decide +kernel) (Scalars.located_of_windows (by have h := (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join row1110_window0 row1110_window1) row1110_window2) row1110_window3) row1110_window4) row1110_window5) row1110_window6) row1110_window7) row1110_window8) row1110_window9) row1110_window10) row1110_window11) row1110_window12) row1110_window13) row1110_window14) row1110_window15) row1110_window16) row1110_window17) row1110_window18) row1110_window19) row1110_window20) row1110_window21) row1110_window22) row1110_window23) row1110_window24) row1110_window25) row1110_window26) row1110_window27) row1110_window28) row1110_window29) row1110_window30) row1110_window31) row1110_window32) row1110_window33) row1110_window34) row1110_window35) row1110_window36) row1110_window37) row1110_window38) row1110_window39); rw [row1110_length]; exact h))

end Seven.GateSheet.BetaScalarReceipts13
