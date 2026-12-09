module

public import Draft.Core.GateRowsData.BetaIrreducible11Book
public import Draft.Core.GateRowsData.BetaIrreducible11Expanded
public import Draft.Core.GateRowsData.BetaIrreducible15Book
public import Draft.Core.GateRowsData.BetaIrreducible15Expanded
public import Draft.Core.GateRowsData.BetaIrreducible1Book
public import Draft.Core.GateRowsData.BetaIrreducible1Expanded
public import Draft.Core.GateRowsData.BetaIrreducible23Book
public import Draft.Core.GateRowsData.BetaIrreducible23Expanded
public import Draft.Core.GateRowsData.BetaIrreducible25Book
public import Draft.Core.GateRowsData.BetaIrreducible25Expanded
public import Draft.Core.GateRowsData.BetaIrreducible27Book
public import Draft.Core.GateRowsData.BetaIrreducible27Expanded
public import Draft.Core.GateRowsData.BetaIrreducible29Book
public import Draft.Core.GateRowsData.BetaIrreducible29Expanded
public import Draft.Core.GateRowsData.BetaIrreducible32Book
public import Draft.Core.GateRowsData.BetaIrreducible32Expanded
public import Draft.Core.GateRowsData.BetaIrreducible34Book
public import Draft.Core.GateRowsData.BetaIrreducible34Expanded
public import Draft.Core.GateRowsData.BetaIrreducible36Book
public import Draft.Core.GateRowsData.BetaIrreducible36Expanded
public import Draft.Core.GateRowsData.BetaScalarPrefixes
public import Draft.Core.GateRowsData.beta1betaModesPart0
public import Draft.Core.GateRowsData.beta1betaModesPart1
public import Draft.Core.GateRowsData.beta1betaModesPart2
public import Draft.Core.GateRowsData.beta1betaModesPart3
public import Draft.Core.GateRowsData.beta1betaModesPart4
public import Draft.Core.GateScalarReceipt
public import Draft.Core.GateScalarWindows

@[expose] public section

/-! # Numerical least-prefix receipts for the beta model -/

namespace Seven.GateSheet.BetaScalarReceipts25

open GateBits Scalars

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def row1350_addresses : Array Nat := (wordBlock 10 60 0xec3a0e4380dc360d4340cc320c4300bc2e0b42c0ac2a0a42809c260942408c220842007c1e0741c06c1a0641805c160541404c120441003c0e0340c02c0a0240801c060140400c0200400 ++
      wordBlock 10 60 0x374dc36cd434cd2344d033cce334cc32cca324812007f1f87d1f07b1e8791e0771d8751d0731c8711c06f1b86d1b06b1445013c4e1344c12c4a1244811c461144410c42104400fc3e0f43c ++
      wordBlock 10 60 0x56959561575595555153549514b52c4ad2a4a52849d264952448d224852047d1e4751c46d1a4651845d164551444d124451043d0e4350c42d0a4250841d06414e6394e438ce2384e037cde ++
      wordBlock 10 60 0x8761c86e1a8461083e0e8360c82e0a8260881e068160480e02806007fdfe5f97d5f17b5e9795e1775d9755d1735c9715c16f5b96d5b16b5a9695a1675996559163589615815f5795d5715b ++
      wordBlock 10 60 0x9825090230ac2a084220801f05c180581506819050130481103c0e0400601c09020360d4300c4380dc340cc320b82c0bc2d0741e0701b02c0a0340c00400010050080388e228862087e1e ++
      wordBlock 10 60 0x364d835cca324cd338cb330c5310c3308c0304b52d0c8318c72fcbe2f0ba2e0bd2ecb92dcb62c8b31a0671a86919063164581505514c521745e1705b16857158651986017c61188290a027 ++
      wordBlock 10 60 0x751d0749d152d4c5094151d485194551143529494fd404f93b4e9394e15053d4d5393d4f1364d1324dd354cd314c12f4b907421054190a424fa3e4fc3ed0440d02405003fcfe3f4d6354da ++
      wordBlock 10 60 0x85a178521584a1381e068160482608806007f9ff80a037c9f37c1f17ddf57d9f47bdee7a1e7755d67f5fc7edfa7e5f87a5ed7b1ea7ade3791df781d9761da75de6795e2785dd771de76dd3 ++
      wordBlock 10 60 0x3c11038100c4300e0370d8350d0330c82e0bc2d0b00c0340b028270982a0ac290a025090230881f0842001c06024080701b0741e0080300001014048ee3a8e6388fa3f8f23d8da3786618 ++
      wordBlock 10 60 0x328ce334aa2a4a6294a829cb12c0af2b8ad290a327ca2278a1274a02709b2b0ab2489125093268992248821c85218842408e23c8d2308b2288220c962549825c160541a0641404c1205c18 ++
      wordBlock 10 60 0x66d9a6458f6418e6559464993665986358c62d89629a16819f6799d671856218461d83619826057f601064150942907420ef3c0ee3b4f63d4f43ccf83dcf23c4e73a0ec3acea3a4cb330c9 ++
      wordBlock 10 60 0x816048260881e067f9ff80e02802016bdae6ddb66d1b36d5b26c5b0739cf6b5ac735cc725c872dca69daa6ada86a5bf6f9c7719bb6f5bc6e9c4715b86e5c170dc2701a5699a2691a365997 ++
      wordBlock 10 18 0x8d6348ce328c6308ba2f8b62c8ae2a8a62889e2689624).toArray

theorem row1350_length : List.length BetaIrreducible1Expanded.m1350.bad = 738 := by decide +kernel

theorem row1350_window0 : Scalars.locatedWindow BetaIrreducible1Expanded.m1350.bad beta1betaModes.m1350.bad row1350_addresses 0 100 = true := by decide +kernel

theorem row1350_window1 : Scalars.locatedWindow BetaIrreducible1Expanded.m1350.bad beta1betaModes.m1350.bad row1350_addresses 100 100 = true := by decide +kernel

theorem row1350_window2 : Scalars.locatedWindow BetaIrreducible1Expanded.m1350.bad beta1betaModes.m1350.bad row1350_addresses 200 87 = true := by decide +kernel

theorem row1350_window3 : Scalars.locatedWindow BetaIrreducible1Expanded.m1350.bad beta1betaModes.m1350.bad row1350_addresses 287 70 = true := by decide +kernel

theorem row1350_window4 : Scalars.locatedWindow BetaIrreducible1Expanded.m1350.bad beta1betaModes.m1350.bad row1350_addresses 357 59 = true := by decide +kernel

theorem row1350_window5 : Scalars.locatedWindow BetaIrreducible1Expanded.m1350.bad beta1betaModes.m1350.bad row1350_addresses 416 53 = true := by decide +kernel

theorem row1350_window6 : Scalars.locatedWindow BetaIrreducible1Expanded.m1350.bad beta1betaModes.m1350.bad row1350_addresses 469 48 = true := by decide +kernel

theorem row1350_window7 : Scalars.locatedWindow BetaIrreducible1Expanded.m1350.bad beta1betaModes.m1350.bad row1350_addresses 517 44 = true := by decide +kernel

theorem row1350_window8 : Scalars.locatedWindow BetaIrreducible1Expanded.m1350.bad beta1betaModes.m1350.bad row1350_addresses 561 41 = true := by decide +kernel

theorem row1350_window9 : Scalars.locatedWindow BetaIrreducible1Expanded.m1350.bad beta1betaModes.m1350.bad row1350_addresses 602 39 = true := by decide +kernel

theorem row1350_window10 : Scalars.locatedWindow BetaIrreducible1Expanded.m1350.bad beta1betaModes.m1350.bad row1350_addresses 641 36 = true := by decide +kernel

theorem row1350_window11 : Scalars.locatedWindow BetaIrreducible1Expanded.m1350.bad beta1betaModes.m1350.bad row1350_addresses 677 35 = true := by decide +kernel

theorem row1350_window12 : Scalars.locatedWindow BetaIrreducible1Expanded.m1350.bad beta1betaModes.m1350.bad row1350_addresses 712 26 = true := by decide +kernel

theorem row1350 : Scalars.Receipt GateBits.models[3]! 1350 beta1betaModes.m1350.bad :=
  Scalars.receipt (m := GateBits.models[3]!) (r := BetaIrreducible1Modes.m1350) (expanded := BetaIrreducible1Expanded.m1350.bad)
    (ids := BetaPrefixes.p33) (addresses := row1350_addresses)
    (by decide +kernel) (by decide +kernel) BetaScalarPrefixes.p33 BetaIrreducible1Book.complete1350
    (by decide +kernel) (Scalars.located_of_windows (by have h := (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join row1350_window0 row1350_window1) row1350_window2) row1350_window3) row1350_window4) row1350_window5) row1350_window6) row1350_window7) row1350_window8) row1350_window9) row1350_window10) row1350_window11) row1350_window12); rw [row1350_length]; exact h))

theorem row1544 : Scalars.Receipt GateBits.models[3]! 1544 beta1betaModes.m1544.bad :=
  Scalars.receipt (m := GateBits.models[3]!) (r := BetaIrreducible36Modes.m1544) (expanded := BetaIrreducible36Expanded.m1544.bad)
    (ids := BetaPrefixes.p33) (addresses := (wordBlock 7 60 0xa124c77f1a2c4870a0c07cedebc2c54b8f22409142604005080c148488d121407cf1d386cd19303868c16284880e182840608080 ++
      wordBlock 7 27 0x129b3566d193a72e1bb15eb982d58ad4a854992a70608080).toArray)
    (by decide +kernel) (by decide +kernel) BetaScalarPrefixes.p33 BetaIrreducible36Book.complete1544
    (by decide +kernel) (by decide +kernel)

theorem row1546 : Scalars.Receipt GateBits.models[3]! 1546 beta1betaModes.m1546.bad :=
  Scalars.receipt (m := GateBits.models[3]!) (r := BetaIrreducible29Modes.m1546) (expanded := BetaIrreducible29Expanded.m1546.bad)
    (ids := BetaPrefixes.p33) (addresses := (wordBlock 5 33 0x107b5cc1948010674944e41942012d49418a418820).toArray)
    (by decide +kernel) (by decide +kernel) BetaScalarPrefixes.p33 BetaIrreducible29Book.complete1546
    (by decide +kernel) (by decide +kernel)

theorem row1550 : Scalars.Receipt GateBits.models[3]! 1550 beta1betaModes.m1550.bad :=
  Scalars.receipt (m := GateBits.models[3]!) (r := BetaIrreducible34Modes.m1550) (expanded := BetaIrreducible34Expanded.m1550.bad)
    (ids := BetaPrefixes.p33) (addresses := (wordBlock 5 24 0xb35cc5a928bc60fa4e41a9cc520c40).toArray)
    (by decide +kernel) (by decide +kernel) BetaScalarPrefixes.p33 BetaIrreducible34Book.complete1550
    (by decide +kernel) (by decide +kernel)

def row1552_addresses : Array Nat := (wordBlock 9 60 0x2e970b65a2c960ae562a950a652289409e4e26930964a249208e46229108642160ac54291409c4c25120803e1e0a8502610078381a0c058281208038180a04018080200 ++
      wordBlock 9 60 0x97cba5b2c95caa532893c9a4b2491c6a33188ac5211078341609025228d44a15027d3c9d4e26d34994c25d2c954a24d24914823d1c8d4622d148944190c66230980be5e ++
      wordBlock 9 60 0x3499482401e0ec74391f8f87a2111888361d0e0482209040280e050200c0400060381a0b03007218fc7632c561b057ebd5d9fcfa7b3c9dcea73389bcda6b3499cca6330 ++
      wordBlock 9 60 0x7fbe1fcfd7e3e5f6fa7bbd9e6f57a3c9e2f074ba1cee6773b5d6ea77bb1ca834121102803f9f8fa7a3c9e0ea773b21d0c853e1ece873391c4e06e359b4d866339bcd468 ++
      wordBlock 9 60 0x580414090401c0006cbe5b2b8dc5e2b1388c3e1ab95bad566a953a9546a14fa7562af56aad369143a1532974aa4d1e8b44a3506812290c822f1689c4a231087c0e0300 ++
      wordBlock 9 60 0x6430982c3602f17ebe5eb1d76b95c2dd74c662b116cb559ad164b1582a15cad57a9d4cac55aa554a51c0dc62301b0d46833190b85a2f0c86034170b0100605010301c0d ++
      wordBlock 9 60 0xbbddaeb74b9dcae370b3d9acb6fb75b6d96bb55a2d364b1c763f1e8e46e1d0d8642e15096eb71bce46d365b6d86bb59c6e27037dc2d56a34d98cb65325a4d167b399ad0 ++
      wordBlock 9 18 0x32993c96470581c06170983bedf2f77abfdfaf378).toArray

theorem row1552_length : List.length BetaIrreducible27Expanded.m1552.bad = 438 := by decide +kernel

theorem row1552_window0 : Scalars.locatedWindow BetaIrreducible27Expanded.m1552.bad beta1betaModes.m1552.bad row1552_addresses 0 100 = true := by decide +kernel

theorem row1552_window1 : Scalars.locatedWindow BetaIrreducible27Expanded.m1552.bad beta1betaModes.m1552.bad row1552_addresses 100 100 = true := by decide +kernel

theorem row1552_window2 : Scalars.locatedWindow BetaIrreducible27Expanded.m1552.bad beta1betaModes.m1552.bad row1552_addresses 200 87 = true := by decide +kernel

theorem row1552_window3 : Scalars.locatedWindow BetaIrreducible27Expanded.m1552.bad beta1betaModes.m1552.bad row1552_addresses 287 70 = true := by decide +kernel

theorem row1552_window4 : Scalars.locatedWindow BetaIrreducible27Expanded.m1552.bad beta1betaModes.m1552.bad row1552_addresses 357 59 = true := by decide +kernel

theorem row1552_window5 : Scalars.locatedWindow BetaIrreducible27Expanded.m1552.bad beta1betaModes.m1552.bad row1552_addresses 416 22 = true := by decide +kernel

theorem row1552 : Scalars.Receipt GateBits.models[3]! 1552 beta1betaModes.m1552.bad :=
  Scalars.receipt (m := GateBits.models[3]!) (r := BetaIrreducible27Modes.m1552) (expanded := BetaIrreducible27Expanded.m1552.bad)
    (ids := BetaPrefixes.p331) (addresses := row1552_addresses)
    (by decide +kernel) (by decide +kernel) BetaScalarPrefixes.p331 BetaIrreducible27Book.complete1552
    (by decide +kernel) (Scalars.located_of_windows (by have h := (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join row1552_window0 row1552_window1) row1552_window2) row1552_window3) row1552_window4) row1552_window5); rw [row1552_length]; exact h))

theorem row1554 : Scalars.Receipt GateBits.models[3]! 1554 beta1betaModes.m1554.bad :=
  Scalars.receipt (m := GateBits.models[3]!) (r := BetaIrreducible15Modes.m1554) (expanded := BetaIrreducible15Expanded.m1554.bad)
    (ids := BetaPrefixes.p33) (addresses := (wordBlock 5 33 0x1ab560f639a0107379c5275202016292598a418820).toArray)
    (by decide +kernel) (by decide +kernel) BetaScalarPrefixes.p33 BetaIrreducible15Book.complete1554
    (by decide +kernel) (by decide +kernel)

theorem row1558 : Scalars.Receipt GateBits.models[3]! 1558 beta1betaModes.m1558.bad :=
  Scalars.receipt (m := GateBits.models[3]!) (r := BetaIrreducible23Modes.m1558) (expanded := BetaIrreducible23Expanded.m1558.bad)
    (ids := BetaPrefixes.p33) (addresses := (wordBlock 6 51 0x248e28524d44503ce0c51010029a575e65a6175951c40c50020607dc6cd30b2892061440c2040).toArray)
    (by decide +kernel) (by decide +kernel) BetaScalarPrefixes.p33 BetaIrreducible23Book.complete1558
    (by decide +kernel) (by decide +kernel)

def row1560_addresses : Array Nat := (wordBlock 8 60 0x61605f5e5d5c5b5a5958573837363534333231302f2e2524232221201f1e1d1c1b1a191817161514131211100f0e0d0c0b0a09080706050403020100 ++
      wordBlock 8 60 0x575c5b5554515653524f504e4d4c2c2b2d2a282927261716151413120c0b100f0e0d091b1a19181d1c110a0405030001020608077473676665646362 ++
      wordBlock 8 60 0x4548494342413e403f3d3b3c3a390c0b100f0e0d1d1c1b1a19180a151413121716091101000207080603040583827172706f6e6d6c6b6a69685a5958 ++
      wordBlock 8 24 0x80817f7e7c7b797a7d7877767558575c5b5a5947464b4a44).toArray

theorem row1560_length : List.length BetaIrreducible11Expanded.m1560.bad = 204 := by decide +kernel

theorem row1560_window0 : Scalars.locatedWindow BetaIrreducible11Expanded.m1560.bad beta1betaModes.m1560.bad row1560_addresses 0 100 = true := by decide +kernel

theorem row1560_window1 : Scalars.locatedWindow BetaIrreducible11Expanded.m1560.bad beta1betaModes.m1560.bad row1560_addresses 100 100 = true := by decide +kernel

theorem row1560_window2 : Scalars.locatedWindow BetaIrreducible11Expanded.m1560.bad beta1betaModes.m1560.bad row1560_addresses 200 4 = true := by decide +kernel

theorem row1560 : Scalars.Receipt GateBits.models[3]! 1560 beta1betaModes.m1560.bad :=
  Scalars.receipt (m := GateBits.models[3]!) (r := BetaIrreducible11Modes.m1560) (expanded := BetaIrreducible11Expanded.m1560.bad)
    (ids := BetaPrefixes.p33) (addresses := row1560_addresses)
    (by decide +kernel) (by decide +kernel) BetaScalarPrefixes.p33 BetaIrreducible11Book.complete1560
    (by decide +kernel) (Scalars.located_of_windows (by have h := (Scalars.locatedWindow_join (Scalars.locatedWindow_join row1560_window0 row1560_window1) row1560_window2); rw [row1560_length]; exact h))

theorem row1568 : Scalars.Receipt GateBits.models[3]! 1568 beta1betaModes.m1568.bad :=
  Scalars.receipt (m := GateBits.models[3]!) (r := BetaIrreducible32Modes.m1568) (expanded := BetaIrreducible32Expanded.m1568.bad)
    (ids := BetaPrefixes.p33) (addresses := (wordBlock 6 39 0x1d79c6cf38d30b28008181f6174d251140404009a6565492071850c2040).toArray)
    (by decide +kernel) (by decide +kernel) BetaScalarPrefixes.p33 BetaIrreducible32Book.complete1568
    (by decide +kernel) (by decide +kernel)

def row1570_addresses : Array Nat := (wordBlock 8 60 0x100029493929188878685848382817e7b706f6e6d6a696463363534333231302f2e2d2c2b2a2928271a191817161514131211100f0a090403020100 ++
      wordBlock 8 60 0xb0605000201a3a2a4a1908f8e8d8c8b8a89807c797a78776c6b6768625e61605f5d5b5c5a59575655545853242625232221201e1f1d1c1b0e0d0807 ++
      wordBlock 8 51 0xa09f9e9d9c9b9a97969998957f7d7675747372716566504f4e52514d4b4c4a494648454447434042413f3e3d3c3a3b3938370c).toArray

theorem row1570_length : List.length BetaIrreducible25Expanded.m1570.bad = 171 := by decide +kernel

theorem row1570_window0 : Scalars.locatedWindow BetaIrreducible25Expanded.m1570.bad beta1betaModes.m1570.bad row1570_addresses 0 100 = true := by decide +kernel

theorem row1570_window1 : Scalars.locatedWindow BetaIrreducible25Expanded.m1570.bad beta1betaModes.m1570.bad row1570_addresses 100 71 = true := by decide +kernel

theorem row1570 : Scalars.Receipt GateBits.models[3]! 1570 beta1betaModes.m1570.bad :=
  Scalars.receipt (m := GateBits.models[3]!) (r := BetaIrreducible25Modes.m1570) (expanded := BetaIrreducible25Expanded.m1570.bad)
    (ids := BetaPrefixes.p331) (addresses := row1570_addresses)
    (by decide +kernel) (by decide +kernel) BetaScalarPrefixes.p331 BetaIrreducible25Book.complete1570
    (by decide +kernel) (Scalars.located_of_windows (by have h := (Scalars.locatedWindow_join row1570_window0 row1570_window1); rw [row1570_length]; exact h))

end Seven.GateSheet.BetaScalarReceipts25
