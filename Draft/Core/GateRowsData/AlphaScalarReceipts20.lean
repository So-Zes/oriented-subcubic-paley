module

public import Draft.Core.GateRowsData.ScalarOrbit1x1101Join
public import Draft.Core.GateRowsData.AlphaIrreducible12Book
public import Draft.Core.GateRowsData.AlphaIrreducible12Expanded
public import Draft.Core.GateRowsData.AlphaScalarPrefixes
public import Draft.Core.GateRowsData.alpha1betaModesPart1
public import Draft.Core.GateRowsData.alpha1betaModesPart4
public import Draft.Core.GateRowsData.alpha1betaModesPart6
public import Draft.Core.GateScalarReceipt
public import Draft.Core.GateScalarWindows

@[expose] public section

/-! # Numerical least-prefix receipts for the alpha model -/

namespace Seven.GateSheet.AlphaScalarReceipts20

open GateBits Scalars

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem row1101 : Scalars.Receipt GateBits.models[1]! 1101 alpha1betaModes.m1101.bad :=
  ScalarOrbit1x1101.receipt (ids := AlphaPrefixes.p312)
    AlphaScalarPrefixes.p312 AlphaIrreducible12Book.complete1101

def row1109_addresses : Array Nat := (wordBlock 9 60 0x2b958aa5429948a250279389a4c259289248239188a442190882401f8f87a3c1d8e872381b8d86a34198c86230178b85a2c158a82c150a04c2408038180a04018080200 ++
      wordBlock 9 60 0x8642e15098441e0d058240e0501803fdfcfd7e3edf4f97c3ddecf57a3cde4f1783bddced763add4e97439dccd86bb59aad469b49a2d067b399acc46a31168a44a210e86 ++
      wordBlock 9 60 0x42a11048141a00fa7f3f1f0d0663218cc4612e970b65a3017cbc592c094502913898220f080381a0b0503013219047e3d1d8e46e35198c45e2d158a44e25118843e1d0d ++
      wordBlock 9 60 0xcce632f92c863f1d8dc5e02e571b85bedd6cb6dadc4dd6f395c8e370b81beda6cb6db8cb64b2194c4633158e7a3c9e0ee72389c0de6d3d9d8ea74399b8d86b351a4ce65 ++
      wordBlock 9 60 0x482396eb61008848231087c381e0d87434180c85efb7ebe5eef377bd5e2ff76badd2e7a6d2e8741a3d16331589c461b0b87c1e130581d267b3b9ccde5b2b94c9e473f9a ++
      wordBlock 9 60 0x974b6592893c9a4b249148d7ec3613057cbd5e30146a250a8152a853a993ea54f275389b5226932984bad52cb459ac164b157ab558ae55a55549248a5126bb5d2e5708f ++
      wordBlock 9 60 0xb3592c765b15aac360afd7ab95da9d4aa350ab53e9d4ca6d2e9547a4d228d559fcfa7b3ca2d1287429dd0675399c4de81369acd267549956eb35aac55e613197cae5529 ++
      wordBlock 9 3 0x5a6cf68).toArray

theorem row1109_length : List.length AlphaIrreducible12Expanded.m1109.bad = 423 := by decide +kernel

theorem row1109_window0 : Scalars.locatedWindow AlphaIrreducible12Expanded.m1109.bad alpha1betaModes.m1109.bad row1109_addresses 0 100 = true := by decide +kernel

theorem row1109_window1 : Scalars.locatedWindow AlphaIrreducible12Expanded.m1109.bad alpha1betaModes.m1109.bad row1109_addresses 100 100 = true := by decide +kernel

theorem row1109_window2 : Scalars.locatedWindow AlphaIrreducible12Expanded.m1109.bad alpha1betaModes.m1109.bad row1109_addresses 200 87 = true := by decide +kernel

theorem row1109_window3 : Scalars.locatedWindow AlphaIrreducible12Expanded.m1109.bad alpha1betaModes.m1109.bad row1109_addresses 287 70 = true := by decide +kernel

theorem row1109_window4 : Scalars.locatedWindow AlphaIrreducible12Expanded.m1109.bad alpha1betaModes.m1109.bad row1109_addresses 357 59 = true := by decide +kernel

theorem row1109_window5 : Scalars.locatedWindow AlphaIrreducible12Expanded.m1109.bad alpha1betaModes.m1109.bad row1109_addresses 416 7 = true := by decide +kernel

theorem row1109 : Scalars.Receipt GateBits.models[1]! 1109 alpha1betaModes.m1109.bad :=
  Scalars.receipt (m := GateBits.models[1]!) (r := AlphaIrreducible12Modes.m1109) (expanded := AlphaIrreducible12Expanded.m1109.bad)
    (ids := AlphaPrefixes.p32) (addresses := row1109_addresses)
    (by decide +kernel) (by decide +kernel) AlphaScalarPrefixes.p32 AlphaIrreducible12Book.complete1109
    (by decide +kernel) (Scalars.located_of_windows (by have h := (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join row1109_window0 row1109_window1) row1109_window2) row1109_window3) row1109_window4) row1109_window5); rw [row1109_length]; exact h))

def row1111_addresses : Array Nat := (wordBlock 11 60 0xd019c330650c818c310610c017c2f05d0b816c2d0590b015c1782e05a0b01582a0520a01382604a090118220420800f81e03a0700d81a0320600b81602a050098120220400780e01a0300580a01201000800 ++
      wordBlock 11 60 0x2c2580af8a114027c4f09d13826c4d09913025c4b09512824c4909112023c4708d11822c4508911021c4308510820c410811001fc3f07d0f81ec3d0790f01dc3b0750e81cc390710e01bc3706d0d81ac35069 ++
      wordBlock 11 60 0x3f27e0fb9f63ea7d0f99f23e27c0f79ee3da7b0db9b636a6d0d99b23626c0d79ae31a630c598a312620c398630a610c1982302600bf97e2fa5f0bd97a2f25e0bb9762ea5d0b99722e25c0b796e2ce598b1962 ++
      wordBlock 11 60 0x556aa954aa854ea9952aa4546a8950aa053ea794ea4848e91922a4448690920a4047e8f91ea3c4768e91ca3846e8d91aa344668c918a3041a83105a0a41282103a0640a81101a02402800ff9fe3fa7f0fd9fa ++
      wordBlock 11 60 0x656bc978af05debb976aec5d6ba974ae85ceb9972ae45c6b8970ae05beb796eadc5b6b696cad85aeb596aad45a6b4968ad059eb3966acc596b2964ac858eb1962ac4586b0960ac057eaf95eabc576ac958aac ++
      wordBlock 11 60 0x81302203c0680b01201c027ecfd5f6bec7d6fa9f4be87ced59aab546a6d49a8b5069ed39a6b4c696d29a4b4868ed19a2b44686d09a0b4067ecf99eb3c676ce99cb3866ecd99ab34666cc998b3065ecb996b2c ++
      wordBlock 11 60 0x8d91ae354698d119e334658c918e314618c117e2f45d8b916e2d4598b115e2b4558a914e294518a10a213c2684b09211c228430820fc1e83b0720dc1a8330620bc1682b05209c1282304207c0e81b03205c0a ++
      wordBlock 11 60 0xac154298510a01302504809a12c2484709e1381b0350720e01b8320620c00400200723e4748d91922e4548991121e4348590920e414819011fe3f47d8f91ee3d4798f11de3b4758e91ce394718e11be3746d ++
      wordBlock 11 60 0x2b4564ac1572ac554a995429c534a6144286508a094027e4b09692324247c921222404788d91922e4708d11822c4a8941262564a49392523a4548a05208c114218420881041f84007c0ec1e83c0740d019854 ++
      wordBlock 11 60 0x33a688d019e338668cc196336664cb995326644c7994324640c71ab3545b4b61652c8580af9612a2548a795029452ca494728c520a293025e4b89e13b2744e49f13d2704dc9b1352684cc991312b856caf15d ++
      wordBlock 11 60 0x516a2143a8650a8a110a2043e8650c21d43886d0d22e45e8b51622b4528a91322544888d1122743c85d0b21542884d0821242283d071e83d279cf31e43c4794f19eb3d46b4d61a834c690d49a734a68cd099f ++
      wordBlock 11 60 0x608c258430760cc0d81300602bfd7f2fb5f4be57c2fd5f8bd97aaf35e8bdd5d2b955cac157aad54ca95512a153aa79542a7548a8d4faa0536a714d298532a5d4a29352ca5549291520a3d4728a512a1146a8c ++
      wordBlock 11 60 0x7a2f59ea3d27a0f35e73cc790f19e23c978ef15e1bcf794f2de0bbf778f09e03bd77ceed89313622c418ab1461ec398630d616c299532964ec9591b2864cc919132163ec818f31b63ac718d318632c5d8b305 ++
      wordBlock 11 60 0x88910a20c438810fa1fc4f89d136264458730e21e43d8770ea1bc368590ae16c358610d219c328630be1742a853006003f07e8fcdf93f17defb9f2be47c6f81efbe17bcf99f13da7b6f5decbd87baf71eabd3 ++
      wordBlock 11 60 0xa6b4ce9552ca574a694527a4b49a88d0fa1b44a8850ea1942a84506a1742683d05a3f4768dd20a3d4728d518a2d4528cd17a2b44e82522a433f67f4f99f54027fd03a054067e4fb9f13de2544989112e23c46 ++
      wordBlock 11 60 0x19a340660cf19636c650c916431c640c6188314610c11863005f8be1782f4588b01762e85c0b915e2b8540ab14e2a8530a914a2b4560b51682dc5b0b314828c5100700a01a99531a614be9752da474929b534 ++
      wordBlock 11 60 0x2204388790d1e83d87a8ed1d83ac750f31e43c4780ef1dc3a4740e71cc4188290c2164288490820e40c82101204394720e32003fc7e8fe1f83ec6d0d91be3886f0e11ba3806e0d51b03506b8d31ac348670d1 ++
      wordBlock 11 60 0x4a294127a4e3be774ef1dc3b4764ed9d83c2780eb9d63a4754e89d43a074ce79cb39c728e69c9398720e21c7386718e11c53826f4e01bc37e6ecdf1ba3726e0b596a2d25a0af9612c03e87c8f81ee44889911 ++
      wordBlock 11 60 0x54aa754f2a35489dd3c27b4f89e93ca825069d93aa815009fd3f27d4de9b936a744e69c93626b4e29c12fa6a4d29a12f25d4b896d2d2594ca99d332634c8985312554a89612ba534ac9812624b49a92924a52 ++
      wordBlock 11 60 0x70ce0dc2382702df5c037c6fededbf37a6d6da9b63696d0d9db2b666dad91b1b626e6dc9bcb786eedd9bab746e0dc5b736f6bed79aeb5c6c2d81abb586b4d6dacab856ead55a2b6566a8950aa854ea814faa6 ++
      wordBlock 11 60 0x7f0ff5fe3fb7f4fe5fbbb9770edddb3b476aecddd3b275cebdd63ab75aec1d8ba274ae85d23a0746e7dd4ba8754e6dcf39a73ae65ce39872ee99d3b9272ce45cab90728e4dc7b89714e1dc438e71ae31c5b85 ++
      wordBlock 11 60 0x9ad3666acc69893165ecbe9772f2604bf98730a60cba9732e25bcb19612be574ad9592da55ca99552a2534a796b2d259cb294b29250ca394527e5049792d2564a49392527a4ec9c93726a4cc98923241ffbfe ++
      wordBlock 11 45 0x4f69eb3ca78cf49e739a73cf09c939671cee9df3b6764e99d73a2754d19a934269ccf9a533a654cd993332644cb98f37e714de9c3376704dc9b136e6bcda).toArray

theorem row1111_length : List.length AlphaIrreducible12Expanded.m1111.bad = 1365 := by decide +kernel

theorem row1111_window0 : Scalars.locatedWindow AlphaIrreducible12Expanded.m1111.bad alpha1betaModes.m1111.bad row1111_addresses 0 100 = true := by decide +kernel

theorem row1111_window1 : Scalars.locatedWindow AlphaIrreducible12Expanded.m1111.bad alpha1betaModes.m1111.bad row1111_addresses 100 100 = true := by decide +kernel

theorem row1111_window2 : Scalars.locatedWindow AlphaIrreducible12Expanded.m1111.bad alpha1betaModes.m1111.bad row1111_addresses 200 87 = true := by decide +kernel

theorem row1111_window3 : Scalars.locatedWindow AlphaIrreducible12Expanded.m1111.bad alpha1betaModes.m1111.bad row1111_addresses 287 70 = true := by decide +kernel

theorem row1111_window4 : Scalars.locatedWindow AlphaIrreducible12Expanded.m1111.bad alpha1betaModes.m1111.bad row1111_addresses 357 59 = true := by decide +kernel

theorem row1111_window5 : Scalars.locatedWindow AlphaIrreducible12Expanded.m1111.bad alpha1betaModes.m1111.bad row1111_addresses 416 53 = true := by decide +kernel

theorem row1111_window6 : Scalars.locatedWindow AlphaIrreducible12Expanded.m1111.bad alpha1betaModes.m1111.bad row1111_addresses 469 48 = true := by decide +kernel

theorem row1111_window7 : Scalars.locatedWindow AlphaIrreducible12Expanded.m1111.bad alpha1betaModes.m1111.bad row1111_addresses 517 44 = true := by decide +kernel

theorem row1111_window8 : Scalars.locatedWindow AlphaIrreducible12Expanded.m1111.bad alpha1betaModes.m1111.bad row1111_addresses 561 41 = true := by decide +kernel

theorem row1111_window9 : Scalars.locatedWindow AlphaIrreducible12Expanded.m1111.bad alpha1betaModes.m1111.bad row1111_addresses 602 39 = true := by decide +kernel

theorem row1111_window10 : Scalars.locatedWindow AlphaIrreducible12Expanded.m1111.bad alpha1betaModes.m1111.bad row1111_addresses 641 36 = true := by decide +kernel

theorem row1111_window11 : Scalars.locatedWindow AlphaIrreducible12Expanded.m1111.bad alpha1betaModes.m1111.bad row1111_addresses 677 35 = true := by decide +kernel

theorem row1111_window12 : Scalars.locatedWindow AlphaIrreducible12Expanded.m1111.bad alpha1betaModes.m1111.bad row1111_addresses 712 33 = true := by decide +kernel

theorem row1111_window13 : Scalars.locatedWindow AlphaIrreducible12Expanded.m1111.bad alpha1betaModes.m1111.bad row1111_addresses 745 32 = true := by decide +kernel

theorem row1111_window14 : Scalars.locatedWindow AlphaIrreducible12Expanded.m1111.bad alpha1betaModes.m1111.bad row1111_addresses 777 30 = true := by decide +kernel

theorem row1111_window15 : Scalars.locatedWindow AlphaIrreducible12Expanded.m1111.bad alpha1betaModes.m1111.bad row1111_addresses 807 29 = true := by decide +kernel

theorem row1111_window16 : Scalars.locatedWindow AlphaIrreducible12Expanded.m1111.bad alpha1betaModes.m1111.bad row1111_addresses 836 28 = true := by decide +kernel

theorem row1111_window17 : Scalars.locatedWindow AlphaIrreducible12Expanded.m1111.bad alpha1betaModes.m1111.bad row1111_addresses 864 28 = true := by decide +kernel

theorem row1111_window18 : Scalars.locatedWindow AlphaIrreducible12Expanded.m1111.bad alpha1betaModes.m1111.bad row1111_addresses 892 27 = true := by decide +kernel

theorem row1111_window19 : Scalars.locatedWindow AlphaIrreducible12Expanded.m1111.bad alpha1betaModes.m1111.bad row1111_addresses 919 26 = true := by decide +kernel

theorem row1111_window20 : Scalars.locatedWindow AlphaIrreducible12Expanded.m1111.bad alpha1betaModes.m1111.bad row1111_addresses 945 25 = true := by decide +kernel

theorem row1111_window21 : Scalars.locatedWindow AlphaIrreducible12Expanded.m1111.bad alpha1betaModes.m1111.bad row1111_addresses 970 25 = true := by decide +kernel

theorem row1111_window22 : Scalars.locatedWindow AlphaIrreducible12Expanded.m1111.bad alpha1betaModes.m1111.bad row1111_addresses 995 24 = true := by decide +kernel

theorem row1111_window23 : Scalars.locatedWindow AlphaIrreducible12Expanded.m1111.bad alpha1betaModes.m1111.bad row1111_addresses 1019 23 = true := by decide +kernel

theorem row1111_window24 : Scalars.locatedWindow AlphaIrreducible12Expanded.m1111.bad alpha1betaModes.m1111.bad row1111_addresses 1042 23 = true := by decide +kernel

theorem row1111_window25 : Scalars.locatedWindow AlphaIrreducible12Expanded.m1111.bad alpha1betaModes.m1111.bad row1111_addresses 1065 22 = true := by decide +kernel

theorem row1111_window26 : Scalars.locatedWindow AlphaIrreducible12Expanded.m1111.bad alpha1betaModes.m1111.bad row1111_addresses 1087 22 = true := by decide +kernel

theorem row1111_window27 : Scalars.locatedWindow AlphaIrreducible12Expanded.m1111.bad alpha1betaModes.m1111.bad row1111_addresses 1109 22 = true := by decide +kernel

theorem row1111_window28 : Scalars.locatedWindow AlphaIrreducible12Expanded.m1111.bad alpha1betaModes.m1111.bad row1111_addresses 1131 21 = true := by decide +kernel

theorem row1111_window29 : Scalars.locatedWindow AlphaIrreducible12Expanded.m1111.bad alpha1betaModes.m1111.bad row1111_addresses 1152 21 = true := by decide +kernel

theorem row1111_window30 : Scalars.locatedWindow AlphaIrreducible12Expanded.m1111.bad alpha1betaModes.m1111.bad row1111_addresses 1173 20 = true := by decide +kernel

theorem row1111_window31 : Scalars.locatedWindow AlphaIrreducible12Expanded.m1111.bad alpha1betaModes.m1111.bad row1111_addresses 1193 20 = true := by decide +kernel

theorem row1111_window32 : Scalars.locatedWindow AlphaIrreducible12Expanded.m1111.bad alpha1betaModes.m1111.bad row1111_addresses 1213 20 = true := by decide +kernel

theorem row1111_window33 : Scalars.locatedWindow AlphaIrreducible12Expanded.m1111.bad alpha1betaModes.m1111.bad row1111_addresses 1233 19 = true := by decide +kernel

theorem row1111_window34 : Scalars.locatedWindow AlphaIrreducible12Expanded.m1111.bad alpha1betaModes.m1111.bad row1111_addresses 1252 19 = true := by decide +kernel

theorem row1111_window35 : Scalars.locatedWindow AlphaIrreducible12Expanded.m1111.bad alpha1betaModes.m1111.bad row1111_addresses 1271 19 = true := by decide +kernel

theorem row1111_window36 : Scalars.locatedWindow AlphaIrreducible12Expanded.m1111.bad alpha1betaModes.m1111.bad row1111_addresses 1290 19 = true := by decide +kernel

theorem row1111_window37 : Scalars.locatedWindow AlphaIrreducible12Expanded.m1111.bad alpha1betaModes.m1111.bad row1111_addresses 1309 18 = true := by decide +kernel

theorem row1111_window38 : Scalars.locatedWindow AlphaIrreducible12Expanded.m1111.bad alpha1betaModes.m1111.bad row1111_addresses 1327 18 = true := by decide +kernel

theorem row1111_window39 : Scalars.locatedWindow AlphaIrreducible12Expanded.m1111.bad alpha1betaModes.m1111.bad row1111_addresses 1345 18 = true := by decide +kernel

theorem row1111_window40 : Scalars.locatedWindow AlphaIrreducible12Expanded.m1111.bad alpha1betaModes.m1111.bad row1111_addresses 1363 2 = true := by decide +kernel

theorem row1111 : Scalars.Receipt GateBits.models[1]! 1111 alpha1betaModes.m1111.bad :=
  Scalars.receipt (m := GateBits.models[1]!) (r := AlphaIrreducible12Modes.m1111) (expanded := AlphaIrreducible12Expanded.m1111.bad)
    (ids := AlphaPrefixes.p311) (addresses := row1111_addresses)
    (by decide +kernel) (by decide +kernel) AlphaScalarPrefixes.p311 AlphaIrreducible12Book.complete1111
    (by decide +kernel) (Scalars.located_of_windows (by have h := (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join row1111_window0 row1111_window1) row1111_window2) row1111_window3) row1111_window4) row1111_window5) row1111_window6) row1111_window7) row1111_window8) row1111_window9) row1111_window10) row1111_window11) row1111_window12) row1111_window13) row1111_window14) row1111_window15) row1111_window16) row1111_window17) row1111_window18) row1111_window19) row1111_window20) row1111_window21) row1111_window22) row1111_window23) row1111_window24) row1111_window25) row1111_window26) row1111_window27) row1111_window28) row1111_window29) row1111_window30) row1111_window31) row1111_window32) row1111_window33) row1111_window34) row1111_window35) row1111_window36) row1111_window37) row1111_window38) row1111_window39) row1111_window40); rw [row1111_length]; exact h))

end Seven.GateSheet.AlphaScalarReceipts20
