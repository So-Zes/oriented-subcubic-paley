module

public import Draft.Core.GateRowsData.ScalarOrbit3x2766Join
public import Draft.Core.GateRowsData.BetaIrreducible13Book
public import Draft.Core.GateRowsData.BetaIrreducible13Expanded
public import Draft.Core.GateRowsData.BetaIrreducible1Book
public import Draft.Core.GateRowsData.BetaIrreducible1Expanded
public import Draft.Core.GateRowsData.BetaIrreducible20Book
public import Draft.Core.GateRowsData.BetaIrreducible20Expanded
public import Draft.Core.GateRowsData.BetaIrreducible24Book
public import Draft.Core.GateRowsData.BetaIrreducible24Expanded
public import Draft.Core.GateRowsData.BetaIrreducible31Book
public import Draft.Core.GateRowsData.BetaIrreducible31Expanded
public import Draft.Core.GateRowsData.BetaIrreducible9Book
public import Draft.Core.GateRowsData.BetaIrreducible9Expanded
public import Draft.Core.GateRowsData.BetaScalarPrefixes
public import Draft.Core.GateRowsData.beta1betaModesPart0
public import Draft.Core.GateRowsData.beta1betaModesPart1
public import Draft.Core.GateRowsData.beta1betaModesPart2
public import Draft.Core.GateRowsData.beta1betaModesPart3
public import Draft.Core.GateScalarReceipt
public import Draft.Core.GateScalarWindows

@[expose] public section

/-! # Numerical least-prefix receipts for the beta model -/

namespace Seven.GateSheet.BetaScalarReceipts48

open GateBits Scalars

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def row2646_addresses : Array Nat := (wordBlock 10 60 0x1a46819c661946418c621846017c5e174411003f0f82a0a42809c260942408c220842007c1e0741c06c1a0641805c160541404c120441003c0e0340c02c0a0240801c060140400c0200400 ++
      wordBlock 10 60 0x2e0b72d8b52d0b32c8b12c0af2b8ad2b0ab2a8a92a0a7298a5290a3288a12809f2788a2248821c862148420c82204801fc7e1f47c1ec7a1e4781dc761d4741cc721c4701bc6e1b46c1ac6a ++
      wordBlock 10 60 0x60d82605805fd7e5f55c56d5a5655855d565555454d525455053d4a5254851d465154450d42505404fd3e4f53c4ed3a4e5384dd364d4c9320c7318c5310c3308c1300bf2f8bd2f0bb2e8b9 ++
      wordBlock 10 60 0x789e1781df779dd771db769d9761d7759d56c5b06bdae6b5ac6adaa6a5a869da6695a468da2685a067d9e6759c66d9a6659865d966559464d926459063d8e6358c62d8a6258861d8661584 ++
      wordBlock 10 60 0x1a06017c5e174621845c16c5a164350d8370d0320cc310f43c0ec3a0e0390bc2e0b42c0ac300240802c0a0380f0300d00400018070140400c02044100541405c16048137a1e7799e5791e3 ++
      wordBlock 10 60 0x439324c5344cd264952448d1645d184551444d1242d0d431094289b268972589425493244922709d2609923c902348c2388b1cc721d06d1b06b1986518c641d4771d8701c46f1b8691a867 ++
      wordBlock 10 60 0x605745cd725c5705bd7c5ed7a5e5785dd765d54c52d4d5394450d3d4f9384dd354d945519414fd425013a4f13b4e5304bd274a12d4b92a4b12b4a51a465214891f4811e4751c46d1043d11 ++
      wordBlock 10 60 0x8b22d8ae2a8a62888620749d1741cf70dc26f1bd6edba6e5b8751d3731ce735cb729c9721c5711c7719c1701bf6f9b56d1b76d9b36c98c62d86615805fd7d5f98e6358961d8a6218261183 ++
      wordBlock 10 60 0x17c5815c55158481244a14c54148511384d1304b1404f11047118431084500c02014040000101c0604813040110541405c160300d02c0a0240803c0e8ce328c23188e2289e26896248be2e ++
      wordBlock 10 60 0x394e238cf83e4fa3d0f53d8f7384df380de374d4354d836cdc368d9348d335cd6344d0328cf338cc334cb1b06b1b4751dc761a46a1a0671d0731c86519863190711c06e1bc5e1746218460 ++
      wordBlock 10 60 0x5a5665956458d625856e5b55e5756057d3d4f9465153a4f1394ed43511374d9384d5425053f500ee3bcec3b4ea3acf33c8f03c5014090841cff401064150440ce939ce8398fe3f4fc3ece4 ++
      wordBlock 10 60 0x8360c80e028060082e0a7f5ff7f9fc7edfa826087d9f57cdf47e5f87ddf07bdf27c60781a05811ec7adee7b5ea7a5866158e635826118160d8c62d7f5f9805f58a625876216c5ad6859d6a ++
      wordBlock 10 18 0x8661b8621a84e128561485e168461083a0f87e1e8761c).toArray

theorem row2646_length : List.length BetaIrreducible1Expanded.m2646.bad = 738 := by decide +kernel

theorem row2646_window0 : Scalars.locatedWindow BetaIrreducible1Expanded.m2646.bad beta1betaModes.m2646.bad row2646_addresses 0 100 = true := by decide +kernel

theorem row2646_window1 : Scalars.locatedWindow BetaIrreducible1Expanded.m2646.bad beta1betaModes.m2646.bad row2646_addresses 100 100 = true := by decide +kernel

theorem row2646_window2 : Scalars.locatedWindow BetaIrreducible1Expanded.m2646.bad beta1betaModes.m2646.bad row2646_addresses 200 87 = true := by decide +kernel

theorem row2646_window3 : Scalars.locatedWindow BetaIrreducible1Expanded.m2646.bad beta1betaModes.m2646.bad row2646_addresses 287 70 = true := by decide +kernel

theorem row2646_window4 : Scalars.locatedWindow BetaIrreducible1Expanded.m2646.bad beta1betaModes.m2646.bad row2646_addresses 357 59 = true := by decide +kernel

theorem row2646_window5 : Scalars.locatedWindow BetaIrreducible1Expanded.m2646.bad beta1betaModes.m2646.bad row2646_addresses 416 53 = true := by decide +kernel

theorem row2646_window6 : Scalars.locatedWindow BetaIrreducible1Expanded.m2646.bad beta1betaModes.m2646.bad row2646_addresses 469 48 = true := by decide +kernel

theorem row2646_window7 : Scalars.locatedWindow BetaIrreducible1Expanded.m2646.bad beta1betaModes.m2646.bad row2646_addresses 517 44 = true := by decide +kernel

theorem row2646_window8 : Scalars.locatedWindow BetaIrreducible1Expanded.m2646.bad beta1betaModes.m2646.bad row2646_addresses 561 41 = true := by decide +kernel

theorem row2646_window9 : Scalars.locatedWindow BetaIrreducible1Expanded.m2646.bad beta1betaModes.m2646.bad row2646_addresses 602 39 = true := by decide +kernel

theorem row2646_window10 : Scalars.locatedWindow BetaIrreducible1Expanded.m2646.bad beta1betaModes.m2646.bad row2646_addresses 641 36 = true := by decide +kernel

theorem row2646_window11 : Scalars.locatedWindow BetaIrreducible1Expanded.m2646.bad beta1betaModes.m2646.bad row2646_addresses 677 35 = true := by decide +kernel

theorem row2646_window12 : Scalars.locatedWindow BetaIrreducible1Expanded.m2646.bad beta1betaModes.m2646.bad row2646_addresses 712 26 = true := by decide +kernel

theorem row2646 : Scalars.Receipt GateBits.models[3]! 2646 beta1betaModes.m2646.bad :=
  Scalars.receipt (m := GateBits.models[3]!) (r := BetaIrreducible1Modes.m2646) (expanded := BetaIrreducible1Expanded.m2646.bad)
    (ids := BetaPrefixes.p33) (addresses := row2646_addresses)
    (by decide +kernel) (by decide +kernel) BetaScalarPrefixes.p33 BetaIrreducible1Book.complete2646
    (by decide +kernel) (Scalars.located_of_windows (by have h := (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join row2646_window0 row2646_window1) row2646_window2) row2646_window3) row2646_window4) row2646_window5) row2646_window6) row2646_window7) row2646_window8) row2646_window9) row2646_window10) row2646_window11) row2646_window12); rw [row2646_length]; exact h))

def row2756_addresses : Array Nat := (wordBlock 8 60 0x87868584838281807f7e7d7c7b7a7978777675747372393837363534333231302f2e2d2c2b2a2928131211100f0e0d0c0b0a09080706050403020100 ++
      wordBlock 8 60 0x6a656364626f6e676661601e1f1b1a151427262120252422231c1d18191617bcbbbab9b8b7b6b5b4b3b2b1b0afae9594939291908f8e8d8c8b8a8988 ++
      wordBlock 8 60 0x4342f0edecebeae8e7e9e6f2f1efeee5e4aaaba1a0a4a3a5a29f9e9a9bacada8a9a6a79d9c97969899737274757c7d7b7a76777879717069686b6d6c ++
      wordBlock 8 60 0xcccbc4c3c1c2cac9bdbec0bf78797776727374757a7b7d7c57565f5e5c5d5b5a54535552515059584f4e3f3e4d4c3d3c4b4a4746454449483b3a4041 ++
      wordBlock 8 27 0xdfe3e2dad9dcdedddbe1e0d8d7d6d5c8c7cfd0d2d4d3d1cdcec6c5).toArray

theorem row2756_length : List.length BetaIrreducible31Expanded.m2756.bad = 267 := by decide +kernel

theorem row2756_window0 : Scalars.locatedWindow BetaIrreducible31Expanded.m2756.bad beta1betaModes.m2756.bad row2756_addresses 0 100 = true := by decide +kernel

theorem row2756_window1 : Scalars.locatedWindow BetaIrreducible31Expanded.m2756.bad beta1betaModes.m2756.bad row2756_addresses 100 100 = true := by decide +kernel

theorem row2756_window2 : Scalars.locatedWindow BetaIrreducible31Expanded.m2756.bad beta1betaModes.m2756.bad row2756_addresses 200 67 = true := by decide +kernel

theorem row2756 : Scalars.Receipt GateBits.models[3]! 2756 beta1betaModes.m2756.bad :=
  Scalars.receipt (m := GateBits.models[3]!) (r := BetaIrreducible31Modes.m2756) (expanded := BetaIrreducible31Expanded.m2756.bad)
    (ids := BetaPrefixes.p33) (addresses := row2756_addresses)
    (by decide +kernel) (by decide +kernel) BetaScalarPrefixes.p33 BetaIrreducible31Book.complete2756
    (by decide +kernel) (Scalars.located_of_windows (by have h := (Scalars.locatedWindow_join (Scalars.locatedWindow_join row2756_window0 row2756_window1) row2756_window2); rw [row2756_length]; exact h))

def row2758_addresses : Array Nat := (wordBlock 9 60 0x45a2902803f9f8ce6632990c66230980b2582b958aa54249208e462190882401f8f87a3c1d8e872381b8d86a34198c862300d8683218058281208038180a04018080200 ++
      wordBlock 9 60 0x168b02a140b8582210098481e0e06831cee672b91c6e270b81bede6eb71b6da6cb61aed66ab5192c863b198ac461b0982c05dae94ea64ba592a9449a49229047a391a8c ++
      wordBlock 9 60 0x5cae14aa451a893a9c4fa79369a4ca6142a043a1912883e9f0f67a3c9e0ee762d968be5e2e970a250299488a441d8e87a3c1b8d86a34188c07e3e209007238198c85e2e ++
      wordBlock 9 60 0x2090066321e8f0763a188c07238158a85228128904e261088046220f8783a1c89c4a231084426150b834522b198c45e2d0f87436190766b3996ca6934da0d167b317cbf ++
      wordBlock 9 60 0x793ede2f0763addeee753a5d0ed5e2f56eb658ac15eae5aad166b256ab156aa54aa1068242a10ea74399c8e270379b8d268369b0d66a279389a4c259286a341b8d87e3e ++
      wordBlock 9 18 0x1f0f77d3e6070282415ed0080bfdfcfd7e3d5e8f3).toArray

theorem row2758_length : List.length BetaIrreducible24Expanded.m2758.bad = 318 := by decide +kernel

theorem row2758_window0 : Scalars.locatedWindow BetaIrreducible24Expanded.m2758.bad beta1betaModes.m2758.bad row2758_addresses 0 100 = true := by decide +kernel

theorem row2758_window1 : Scalars.locatedWindow BetaIrreducible24Expanded.m2758.bad beta1betaModes.m2758.bad row2758_addresses 100 100 = true := by decide +kernel

theorem row2758_window2 : Scalars.locatedWindow BetaIrreducible24Expanded.m2758.bad beta1betaModes.m2758.bad row2758_addresses 200 87 = true := by decide +kernel

theorem row2758_window3 : Scalars.locatedWindow BetaIrreducible24Expanded.m2758.bad beta1betaModes.m2758.bad row2758_addresses 287 31 = true := by decide +kernel

theorem row2758 : Scalars.Receipt GateBits.models[3]! 2758 beta1betaModes.m2758.bad :=
  Scalars.receipt (m := GateBits.models[3]!) (r := BetaIrreducible24Modes.m2758) (expanded := BetaIrreducible24Expanded.m2758.bad)
    (ids := BetaPrefixes.p331) (addresses := row2758_addresses)
    (by decide +kernel) (by decide +kernel) BetaScalarPrefixes.p331 BetaIrreducible24Book.complete2758
    (by decide +kernel) (Scalars.located_of_windows (by have h := (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join row2758_window0 row2758_window1) row2758_window2) row2758_window3); rw [row2758_length]; exact h))

theorem row2760 : Scalars.Receipt GateBits.models[3]! 2760 beta1betaModes.m2760.bad :=
  Scalars.receipt (m := GateBits.models[3]!) (r := BetaIrreducible13Modes.m2760) (expanded := BetaIrreducible13Expanded.m2760.bad)
    (ids := BetaPrefixes.p33) (addresses := (wordBlock 6 60 0x81961a4934113ce0c2d74cf2c628659a391d798699597515248144aeaa689e69648e285c6da65834c2ca1c6040 ++
      wordBlock 6 12 0xc2fbadb239218a695f).toArray)
    (by decide +kernel) (by decide +kernel) BetaScalarPrefixes.p33 BetaIrreducible13Book.complete2760
    (by decide +kernel) (by decide +kernel)

def row2764_addresses : Array Nat := (wordBlock 10 60 0x1fc7e1f47c1ec7a1e4781dc761d4741cc721c4701bc6e1b46c1ac6a1a46819c661445013c4e1344c12c4a124480f43c0ec3a0dc360842007c1e0741c04c120441003c0e0340c0140400400 ++
      wordBlock 10 60 0x5354c52d4a5254851d465154450d42504d2344d033cce334cc32cca324c831cc6314c430cc2304c02fcbe2f4bc2ecba2e4b82dcb62d4b42ccb22c4b02bcae2248821c862148420c8220480 ++
      wordBlock 10 60 0x6fdbe6f5bc6edba6e5b86ddb66d5b46cdb26c5b06bdae6b5ac6adaa6a5a869da6695a468da2685a067d9e6759c66d9063d8861d866158460d8059163589615815f5795d571525455053d4e ++
      wordBlock 10 60 0xc028c6308be2e8b62c8ae2a8a62889e268962488e228862087e1e8761c86e1a8661885e168561484e128461083e0e8360c82dd2745d073dce735cc72dca725c871dc6715c470dc2705c0 ++
      wordBlock 10 60 0x2acaa2a0a929ca6294a426c9a28ca2284a027c9e2749c2449024c922348c23c8e22c8a16c5a1645815c561545414c5211c46114440e4380d4340cc320c4300541406c1a05c160641802c0a ++
      wordBlock 10 60 0x5655a555565515351d49521435114250545519404fd3e4f53c4ed3a4e5364d5344cd324e1374c5304bd2e4ad2a4b52c4a52849d264952448d22485204751c47d1e2649825c96254942b4ac ++
      wordBlock 10 60 0x82a0981e087f1fd81a058120380a01801fe7fdfa7edf47d5f17c9f07bdf3769db775dc759d7755e1781de77dd8765d474d9a6658e6358c62d8a625815ed7c5e57a5fd7e5f5775e15b56157 ++
      wordBlock 10 60 0x240801c06adab5ad2b0ac6b3acaafabaacab6a5a92a7a9aa3aaaabaa2a9adea1a8aa0a769ca7e9ea6a9ba6299a5295a4696a5e92a4df97e1f67ddee7b5ec7adea7a1e979de478de5799e2 ++
      wordBlock 10 60 0x3c0ef3b8ed3acec3a8e93a0e7390e3378dd388e1380df398e536cdc368d9360d7358d5350d31946418c621846017c5e1745c10c42104400fc3e0bc2e0b42c0ac2a08c220a42809c2609424 ++
      wordBlock 10 60 0x5b16d5a96b5a169595665214752541509455194450d1b469154511946117459114410f4390d44d124310b42909411034190542107409013f0fb400ff3f8fd3e0f73e8f93d8f53c8f13d0f3 ++
      wordBlock 10 60 0x97a489725d96a5b946509525595e569665893e5294e4d93a459124791a4390a418ea398de389023f8da3b8f23d8fa348d6328cd9865d956599365191649825bd6e5d5765d1725cd705c567 ++
      wordBlock 10 54 0xa3a8fa428ba2a8ca3688a2687a1a81a027f9fa7da1285a0a839f27a9ee799da759e2779ba6d9be709ce749b26b9aa719ca4992a4c92e689a66498e6299e66996609865f).toArray

theorem row2764_length : List.length BetaIrreducible20Expanded.m2764.bad = 714 := by decide +kernel

theorem row2764_window0 : Scalars.locatedWindow BetaIrreducible20Expanded.m2764.bad beta1betaModes.m2764.bad row2764_addresses 0 100 = true := by decide +kernel

theorem row2764_window1 : Scalars.locatedWindow BetaIrreducible20Expanded.m2764.bad beta1betaModes.m2764.bad row2764_addresses 100 100 = true := by decide +kernel

theorem row2764_window2 : Scalars.locatedWindow BetaIrreducible20Expanded.m2764.bad beta1betaModes.m2764.bad row2764_addresses 200 87 = true := by decide +kernel

theorem row2764_window3 : Scalars.locatedWindow BetaIrreducible20Expanded.m2764.bad beta1betaModes.m2764.bad row2764_addresses 287 70 = true := by decide +kernel

theorem row2764_window4 : Scalars.locatedWindow BetaIrreducible20Expanded.m2764.bad beta1betaModes.m2764.bad row2764_addresses 357 59 = true := by decide +kernel

theorem row2764_window5 : Scalars.locatedWindow BetaIrreducible20Expanded.m2764.bad beta1betaModes.m2764.bad row2764_addresses 416 53 = true := by decide +kernel

theorem row2764_window6 : Scalars.locatedWindow BetaIrreducible20Expanded.m2764.bad beta1betaModes.m2764.bad row2764_addresses 469 48 = true := by decide +kernel

theorem row2764_window7 : Scalars.locatedWindow BetaIrreducible20Expanded.m2764.bad beta1betaModes.m2764.bad row2764_addresses 517 44 = true := by decide +kernel

theorem row2764_window8 : Scalars.locatedWindow BetaIrreducible20Expanded.m2764.bad beta1betaModes.m2764.bad row2764_addresses 561 41 = true := by decide +kernel

theorem row2764_window9 : Scalars.locatedWindow BetaIrreducible20Expanded.m2764.bad beta1betaModes.m2764.bad row2764_addresses 602 39 = true := by decide +kernel

theorem row2764_window10 : Scalars.locatedWindow BetaIrreducible20Expanded.m2764.bad beta1betaModes.m2764.bad row2764_addresses 641 36 = true := by decide +kernel

theorem row2764_window11 : Scalars.locatedWindow BetaIrreducible20Expanded.m2764.bad beta1betaModes.m2764.bad row2764_addresses 677 35 = true := by decide +kernel

theorem row2764_window12 : Scalars.locatedWindow BetaIrreducible20Expanded.m2764.bad beta1betaModes.m2764.bad row2764_addresses 712 2 = true := by decide +kernel

theorem row2764 : Scalars.Receipt GateBits.models[3]! 2764 beta1betaModes.m2764.bad :=
  Scalars.receipt (m := GateBits.models[3]!) (r := BetaIrreducible20Modes.m2764) (expanded := BetaIrreducible20Expanded.m2764.bad)
    (ids := BetaPrefixes.p331) (addresses := row2764_addresses)
    (by decide +kernel) (by decide +kernel) BetaScalarPrefixes.p331 BetaIrreducible20Book.complete2764
    (by decide +kernel) (Scalars.located_of_windows (by have h := (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join row2764_window0 row2764_window1) row2764_window2) row2764_window3) row2764_window4) row2764_window5) row2764_window6) row2764_window7) row2764_window8) row2764_window9) row2764_window10) row2764_window11) row2764_window12); rw [row2764_length]; exact h))

theorem row2766 : Scalars.Receipt GateBits.models[3]! 2766 beta1betaModes.m2766.bad :=
  ScalarOrbit3x2766.receipt (ids := BetaPrefixes.p331)
    BetaScalarPrefixes.p331 BetaIrreducible9Book.complete2766

end Seven.GateSheet.BetaScalarReceipts48
