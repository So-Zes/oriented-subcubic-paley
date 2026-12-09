module

public import Draft.Core.GateRowsData.BetaIrreducible13Book
public import Draft.Core.GateRowsData.BetaIrreducible13Expanded
public import Draft.Core.GateRowsData.BetaIrreducible18Book
public import Draft.Core.GateRowsData.BetaIrreducible18Expanded
public import Draft.Core.GateRowsData.BetaIrreducible20Book
public import Draft.Core.GateRowsData.BetaIrreducible20Expanded
public import Draft.Core.GateRowsData.BetaIrreducible24Book
public import Draft.Core.GateRowsData.BetaIrreducible24Expanded
public import Draft.Core.GateRowsData.BetaIrreducible31Book
public import Draft.Core.GateRowsData.BetaIrreducible31Expanded
public import Draft.Core.GateRowsData.BetaIrreducible3Book
public import Draft.Core.GateRowsData.BetaIrreducible3Expanded
public import Draft.Core.GateRowsData.BetaIrreducible7Book
public import Draft.Core.GateRowsData.BetaIrreducible7Expanded
public import Draft.Core.GateRowsData.BetaScalarPrefixes
public import Draft.Core.GateRowsData.beta1betaModesPart0
public import Draft.Core.GateRowsData.beta1betaModesPart1
public import Draft.Core.GateRowsData.beta1betaModesPart2
public import Draft.Core.GateRowsData.beta1betaModesPart3
public import Draft.Core.GateScalarReceipt
public import Draft.Core.GateScalarWindows

@[expose] public section

/-! # Numerical least-prefix receipts for the beta model -/

namespace Seven.GateSheet.BetaScalarReceipts27

open GateBits Scalars

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem row1648 : Scalars.Receipt GateBits.models[3]! 1648 beta1betaModes.m1648.bad :=
  Scalars.receipt (m := GateBits.models[3]!) (r := BetaIrreducible18Modes.m1648) (expanded := BetaIrreducible18Expanded.m1648.bad)
    (ids := BetaPrefixes.p33) (addresses := (wordBlock 6 60 0x400081ef6d72c6fc2391f7a061971d6da5cd30e2ca241002df4ce89e69628607de75c6da6583c81c61440c2040 ++
      wordBlock 6 24 0xeb9e2eb6cae9a9e81f69b65871d595513491).toArray)
    (by decide +kernel) (by decide +kernel) BetaScalarPrefixes.p33 BetaIrreducible18Book.complete1648
    (by decide +kernel) (by decide +kernel)

theorem row1650 : Scalars.Receipt GateBits.models[3]! 1650 beta1betaModes.m1650.bad :=
  Scalars.receipt (m := GateBits.models[3]!) (r := BetaIrreducible7Modes.m1650) (expanded := BetaIrreducible7Expanded.m1650.bad)
    (ids := BetaPrefixes.p33) (addresses := (wordBlock 4 12 0x7465b98a3210).toArray)
    (by decide +kernel) (by decide +kernel) BetaScalarPrefixes.p33 BetaIrreducible7Book.complete1650
    (by decide +kernel) (by decide +kernel)

def row1656_addresses : Array Nat := (wordBlock 8 60 0x1403020001040567666564636261605f5e5d535251504f4e4d4c4b4a494847464528272625242322131211100f0e0d0c0b0a09080706050403020100 ++
      wordBlock 8 60 0x2f332a2e2d2c2b29000105040203858684838280817d7f7e7c5c59585b5a565754554645494a4748434442413f403e21201e1f1c1a1d1b1716181915 ++
      wordBlock 8 39 0x7a7b797877757674737172706d6c6f6e6b6a6968474845464a493d3c3a3b393837353632313430).toArray

theorem row1656_length : List.length BetaIrreducible3Expanded.m1656.bad = 159 := by decide +kernel

theorem row1656_window0 : Scalars.locatedWindow BetaIrreducible3Expanded.m1656.bad beta1betaModes.m1656.bad row1656_addresses 0 100 = true := by decide +kernel

theorem row1656_window1 : Scalars.locatedWindow BetaIrreducible3Expanded.m1656.bad beta1betaModes.m1656.bad row1656_addresses 100 59 = true := by decide +kernel

theorem row1656 : Scalars.Receipt GateBits.models[3]! 1656 beta1betaModes.m1656.bad :=
  Scalars.receipt (m := GateBits.models[3]!) (r := BetaIrreducible3Modes.m1656) (expanded := BetaIrreducible3Expanded.m1656.bad)
    (ids := BetaPrefixes.p33) (addresses := row1656_addresses)
    (by decide +kernel) (by decide +kernel) BetaScalarPrefixes.p33 BetaIrreducible3Book.complete1656
    (by decide +kernel) (Scalars.located_of_windows (by have h := (Scalars.locatedWindow_join row1656_window0 row1656_window1); rw [row1656_length]; exact h))

def row1784_addresses : Array Nat := (wordBlock 7 60 0x1e34381d7ab4d4a74a8d09f3a6c88f1a2c4870a0c07ef9ebc729d3254868c982e58a9426488901e3868c16284880e182840608080 ++
      wordBlock 7 60 0x22848b1820007d3af566cb933e8c78b0cc972654380f5e448505fbe74ddb3570890a03e8ce1b3a7848b182840308182820038890 ++
      wordBlock 7 48 0xd5a75dfbd6ee5db582cd8af56b4088fdf437af214176c5a3364b96ac60bd5a852a8284061810f203888d).toArray

theorem row1784_length : List.length BetaIrreducible31Expanded.m1784.bad = 168 := by decide +kernel

theorem row1784_window0 : Scalars.locatedWindow BetaIrreducible31Expanded.m1784.bad beta1betaModes.m1784.bad row1784_addresses 0 100 = true := by decide +kernel

theorem row1784_window1 : Scalars.locatedWindow BetaIrreducible31Expanded.m1784.bad beta1betaModes.m1784.bad row1784_addresses 100 68 = true := by decide +kernel

theorem row1784 : Scalars.Receipt GateBits.models[3]! 1784 beta1betaModes.m1784.bad :=
  Scalars.receipt (m := GateBits.models[3]!) (r := BetaIrreducible31Modes.m1784) (expanded := BetaIrreducible31Expanded.m1784.bad)
    (ids := BetaPrefixes.p33) (addresses := row1784_addresses)
    (by decide +kernel) (by decide +kernel) BetaScalarPrefixes.p33 BetaIrreducible31Book.complete1784
    (by decide +kernel) (Scalars.located_of_windows (by have h := (Scalars.locatedWindow_join row1784_window0 row1784_window1); rw [row1784_length]; exact h))

def row1786_addresses : Array Nat := (wordBlock 10 60 0x1244811c461144410c42104400fc3e0f43c0ec3a0e4380dc360d4340cc320c4300bc2e0b42c0ac2a0a42809c22084160541404c120441003c0e0340c02c0a0240801c060140400c0200400 ++
      wordBlock 10 60 0x47d1e4751c46d1a4651845d164551444d124250841d064150440d022589525093248912408f2388d2308b22889220872188521083208812007f1f87d1f07b1e8791e0771d8751344c12c4a ++
      wordBlock 10 60 0x701bf6f9bd6f1bb6e9b96e1b76d99464d926459063d8e6358c62d8a6258861d866158460d82605805fd7e5f57c5ed7a5e5785dd765d5745a56859d625856057d5c49d264952448d2248520 ++
      wordBlock 10 60 0x9f67c9ee7a9e6789de769d6749ce729c6709be6e9b66c9ae6a9a66899e5e9765c96de1781df779dd771db769d9761d7759d5751d3749d1741cf739cd731cb729c9721c7719c5711c3709c1 ++
      wordBlock 10 60 0x1b0691a0671986519063188611d06b1a85f1805d1785a1645c16c571605615454144501485313c4e09825068190601b05c0f038090200300801000110400a0340c02c060140401e98a5e7e ++
      wordBlock 10 60 0x51d465414e5354f5314b529485250f439114410b4290d430ff405003f8fd3f0fb3e4fa3e0f53dcf63ccf43c8f13a8eb3a0e7398f03bced3b8ec3a4e0394e4388e3384731c4721c06f1b46e ++
      wordBlock 10 60 0x9023f8fa3d906318c2326d1b36c5b26c1af6d5ae6b5ab6b1aa691a66959f6759e66d9c669956a5a869da3685a06899965d96661735c5725996559163579525455b56558569575595554d54 ++
      wordBlock 10 60 0xa2e8aa3289a4692a1683a1a84a0680a0a7fa1e88a5696a4e9499a659926396a559164491a5995e569625294e51952509224f9364e92e4a9324991e3a8e63c8ee348ce388de368d62f90e42 ++
      wordBlock 10 60 0x2ecba2e4af2b8ad2b0b82acaa2a4a8298a72809f294a42789d28ca22849c26c9825c9a2642408c2007c1e0741c0240804410018050100703c0e00003008010340c02c0aad2b3a3e8da428e ++
      wordBlock 10 60 0x4d5344e9334dd394d9384bd2e4b52c4ad2a4a528370dd36cda35cd6364d5360d434cd2344df378d033ccd338c9320c7330cb318c5310ca300c3308bf2f8c12dcb62d4b42ccb22c4b02f4bc ++
      wordBlock 10 60 0x83a0b8220a82600809fe7fdfd7f2017e9fb7e1f97dde97a1e77d9f17d5f47cdf2799ef7b9f0795e2791e37b5ea7b1eb5c16e5bd6c5b56b5a95d4f53c4ed404fd454f9425114150d324c530 ++
      wordBlock 10 60 0xa6e99a6aacaaeadaaaa9aa2aea9eafac2a3a92a5a9a6097e629861f8ba1c87a1d86e1886a198ae2a8b62c8a6228862889e2489a2588e2081e068160484e1285e168561480e0d832118420f ++
      wordBlock 10 9 0x2b1acaa0a7ea1a7a9da72a2).toArray

theorem row1786_length : List.length BetaIrreducible24Expanded.m1786.bad = 729 := by decide +kernel

theorem row1786_window0 : Scalars.locatedWindow BetaIrreducible24Expanded.m1786.bad beta1betaModes.m1786.bad row1786_addresses 0 100 = true := by decide +kernel

theorem row1786_window1 : Scalars.locatedWindow BetaIrreducible24Expanded.m1786.bad beta1betaModes.m1786.bad row1786_addresses 100 100 = true := by decide +kernel

theorem row1786_window2 : Scalars.locatedWindow BetaIrreducible24Expanded.m1786.bad beta1betaModes.m1786.bad row1786_addresses 200 87 = true := by decide +kernel

theorem row1786_window3 : Scalars.locatedWindow BetaIrreducible24Expanded.m1786.bad beta1betaModes.m1786.bad row1786_addresses 287 70 = true := by decide +kernel

theorem row1786_window4 : Scalars.locatedWindow BetaIrreducible24Expanded.m1786.bad beta1betaModes.m1786.bad row1786_addresses 357 59 = true := by decide +kernel

theorem row1786_window5 : Scalars.locatedWindow BetaIrreducible24Expanded.m1786.bad beta1betaModes.m1786.bad row1786_addresses 416 53 = true := by decide +kernel

theorem row1786_window6 : Scalars.locatedWindow BetaIrreducible24Expanded.m1786.bad beta1betaModes.m1786.bad row1786_addresses 469 48 = true := by decide +kernel

theorem row1786_window7 : Scalars.locatedWindow BetaIrreducible24Expanded.m1786.bad beta1betaModes.m1786.bad row1786_addresses 517 44 = true := by decide +kernel

theorem row1786_window8 : Scalars.locatedWindow BetaIrreducible24Expanded.m1786.bad beta1betaModes.m1786.bad row1786_addresses 561 41 = true := by decide +kernel

theorem row1786_window9 : Scalars.locatedWindow BetaIrreducible24Expanded.m1786.bad beta1betaModes.m1786.bad row1786_addresses 602 39 = true := by decide +kernel

theorem row1786_window10 : Scalars.locatedWindow BetaIrreducible24Expanded.m1786.bad beta1betaModes.m1786.bad row1786_addresses 641 36 = true := by decide +kernel

theorem row1786_window11 : Scalars.locatedWindow BetaIrreducible24Expanded.m1786.bad beta1betaModes.m1786.bad row1786_addresses 677 35 = true := by decide +kernel

theorem row1786_window12 : Scalars.locatedWindow BetaIrreducible24Expanded.m1786.bad beta1betaModes.m1786.bad row1786_addresses 712 17 = true := by decide +kernel

theorem row1786 : Scalars.Receipt GateBits.models[3]! 1786 beta1betaModes.m1786.bad :=
  Scalars.receipt (m := GateBits.models[3]!) (r := BetaIrreducible24Modes.m1786) (expanded := BetaIrreducible24Expanded.m1786.bad)
    (ids := BetaPrefixes.p331) (addresses := row1786_addresses)
    (by decide +kernel) (by decide +kernel) BetaScalarPrefixes.p331 BetaIrreducible24Book.complete1786
    (by decide +kernel) (Scalars.located_of_windows (by have h := (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join row1786_window0 row1786_window1) row1786_window2) row1786_window3) row1786_window4) row1786_window5) row1786_window6) row1786_window7) row1786_window8) row1786_window9) row1786_window10) row1786_window11) row1786_window12); rw [row1786_length]; exact h))

theorem row1788 : Scalars.Receipt GateBits.models[3]! 1788 beta1betaModes.m1788.bad :=
  Scalars.receipt (m := GateBits.models[3]!) (r := BetaIrreducible13Modes.m1788) (expanded := BetaIrreducible13Expanded.m1788.bad)
    (ids := BetaPrefixes.p33) (addresses := (wordBlock 7 60 0xa1018282fdebe7901ab466c93a6408909f46788901e1c182020028476e9cb86ed95aa52a12a42e58a94264850910182840608080 ++
      wordBlock 7 24 0x8d122c3851d82f5cc56ac3464d983a7070d182c080).toArray)
    (by decide +kernel) (by decide +kernel) BetaScalarPrefixes.p33 BetaIrreducible13Book.complete1788
    (by decide +kernel) (by decide +kernel)

def row1792_addresses : Array Nat := (wordBlock 11 60 0xee1d83a8740e61c8388700de1b83686c0d61a8348680ce198328640c61001f83e07a0f01d83a0720e01b83606a0d01983205a0b01582a0520a01381702c0540a00c0160280480800e0180280400600800800 ++
      wordBlock 11 60 0x1cc394720e31c4384700df1bc3746e0db1b43646c0d71ac3546a0d31a4344680cf19c334660cb1943244a8941262484889011e2384688c1162284488810e21842884106208408800fe1f83e87c0f61e83c878 ++
      wordBlock 11 60 0x40e8109011f23c4748e11b2344648c11722c4548a1132244448810f21c4348610b2144248410720c41482103204404800ff1fc3f47e0fb1f43e47c0f71ec3d47a0f31e43c4780ef1dc3b4760eb1d43a4740e7 ++
      wordBlock 11 60 0x540a7d4f29d538a6d4d299522a4147a8e51aa3145a8650a91d2324548890d212414808fd1f23d4788ed1d2394708dd1b2354688790ea1c4368690ca1842e8590aa1442684908a1041e83906a0c41682904a08 ++
      wordBlock 11 60 0x5fabf17dafa5f2be17baf65eabd179af25e2bc177aee5dabb175aea5d2ba173ae65cab9171ae25c2b816fade5bab716dada5b2b616bad65aab5169ad25a2b4167ace59ab3165aca592b2163aa5548a8d512a1 ++
      wordBlock 11 60 0x73ee79ceb9c736e69ccb9872ee59cab94726cb195b2a652ca193b2664ac9191b22642c818fb1e63ac718db1a632c618bb1662ac5189b12622c4187b0e61ac3185b0a612c2183b0660ac1181b02602c017fafe ++
      wordBlock 11 60 0x98730a60cc097f2fa5ecbc9692ba56cac9572a9e6bcc796f29e4bc878ef19e2bc4786f09e0bc077eef9debbc776ee9dcbb876eed9dabb4766ec9d8bb075eeb9d6bac756ea9d4ba874ee99d2ba4746e89d0ba0 ++
      wordBlock 11 60 0xac15c2a02f0620c0170270520a01202604a08c0980f0220400900d01c0000080500800801cfd9f93ee7d4f99f13de7b4f59e93ce794f19bb3726dcda9b33626bcd69ab35269cd29a334267cce99b33265cc6 ++
      wordBlock 11 60 0x188308608c017e2f05d8ba16c2d4598b41722dc5c0b21622b4578ae1562c0560c818e2f45f0a91502a8538a6148294518a21422804c89813c27c4e89c1362684b8960c41742f05f0c21802c85b0b41602a85c ++
      wordBlock 11 60 0x3a880d011f13dc7c0f79ed3d67b0f51e13c077cf11db3b2770ef1dd3b4760e71cc39a72ce11c3382700df9b83726dcdb1b035e724e51c7390718e21c537c6f4dd9ba3786d4d99b43646c4d71ad35830c630c5 ++
      wordBlock 11 60 0x4ea9d1392714648ad19a304628bd1622d45c89111a2544487d1522944e8a11322044282103a0940a7ecfc2004027f8ff9fd3f87e4fd1f63e47ccfb9f53e879cf49e83cc794f21e33ac75cea9cf3a474ce89d0 ++
      wordBlock 11 60 0x662d45a834d698d39a7b44686d09a0b3b674cf19cb3866ccdd9832f65ccb5632c5588b0961ac1580afd5f2bd578aed5d29752ca554a298526a4945289508a0d4127f502a013f27d4f89e939a7b4f09e53ba76 ++
      wordBlock 11 60 0x6dcdb5b8b6a6d2da1b3b606ccd91b1b656c4d85afb5e724e41c8b8f71ce35be37b6f2de9bc3756e8dddbb36c6d6d6dae35a6b0d65abb566aad75aa3536a4d2da4347694d25a3345680cfd9f33d66acd199333 ++
      wordBlock 11 60 0x9372564a4939252464b48f91d23246c8b91524244c8890f21a4248390b20a40c7e8fb1f23fc7b8ed1d639c728e31be3d4798f11de3a470714e1dc2b86718e2dc4b88702e01bf37d704e0dc237f6e4dcdb836f ++
      wordBlock 11 60 0xa4b4869051fa3d48e914eb9d53c277cee9db3b272ce49c538e70ce09bf3a2734e99cf37a654c59892fe60cc097b2f25f4bb9672ca58cb095f2a253ca594d292514a394327e504809532624bc9a93327a4ec9c ++
      wordBlock 11 60 0x2584bc9713024e494931242464a89492b250488908530a21482784e0a01202384909a1182604b09411421842088104140270520841002203e0640e81c03c0600d01b0060080000100801693524a554a694527 ++
      wordBlock 11 60 0x2de5c0ae15d2dc5acb616d2d25a0b515b2b2560ab95a2ce594b21632cc554aa15629a53ca614e296528a49482a6548a3944286504a114028c5149f13f2784ec9e9392704e8a895026c4dc9a13326a4c89892d ++
      wordBlock 11 60 0x322640c798e32c654c598a312634c418c3546a4d59a634a6a0d398730c600bf98330a610c1181346690bf17c2f65f4bd1772f25e0d11a134067ccc99e33866cce9983345d8ba1732ea584b115e2c057cb9171 ++
      wordBlock 11 60 0x55eab5552a9550ab155aa754ca2143a704de9b935a6d4d89a5352684ce97d332624c6985302654c89792ea574ac9712a2554b69692c2594a494529a5049893d2524b4929212724d40e8250420632e650c9992 ++
      wordBlock 11 60 0x7f4fedfcbf77f0ff5ff3f67f8fd1fabf37c2f81efbde7baf6dee3f27e2fbdf83da7aef65ec3d67dcfb5f5bec7d4fa5eabd37a8f49f3be67d0f8df2be27c8f45e83ce79eae55c2b756aad959ab2568ac5572b0 ++
      wordBlock 11 60 0x86b0f21dc398750d21c42184907e104238450760f4178390560b41a83306e0c4338650be1842e85b0c609c1482503205c0a82304207c0e81b02204c2c8570aa14c2785101603c0480d00e00c02800ffe13425 ++
      wordBlock 11 60 0x97d2f65d4b696f2e25acb98b91762d45b8b315e2c4568ab15229c6e89912e26c528a314227c4e88f12a24c4588d122344678d91b63546b8d319a32c648c7182314618bf17a20c4488710a2043786d0fe1f43d ++
      wordBlock 11 39 0x14768bd1ca3746a8cd18a2b4528b511a2744a85d0aa1f4428750da1940a81d00a033fe7f509a0f41a84505a09326644c79812fe60cbc).toArray

theorem row1792_length : List.length BetaIrreducible20Expanded.m1792.bad = 1359 := by decide +kernel

theorem row1792_window0 : Scalars.locatedWindow BetaIrreducible20Expanded.m1792.bad beta1betaModes.m1792.bad row1792_addresses 0 100 = true := by decide +kernel

theorem row1792_window1 : Scalars.locatedWindow BetaIrreducible20Expanded.m1792.bad beta1betaModes.m1792.bad row1792_addresses 100 100 = true := by decide +kernel

theorem row1792_window2 : Scalars.locatedWindow BetaIrreducible20Expanded.m1792.bad beta1betaModes.m1792.bad row1792_addresses 200 87 = true := by decide +kernel

theorem row1792_window3 : Scalars.locatedWindow BetaIrreducible20Expanded.m1792.bad beta1betaModes.m1792.bad row1792_addresses 287 70 = true := by decide +kernel

theorem row1792_window4 : Scalars.locatedWindow BetaIrreducible20Expanded.m1792.bad beta1betaModes.m1792.bad row1792_addresses 357 59 = true := by decide +kernel

theorem row1792_window5 : Scalars.locatedWindow BetaIrreducible20Expanded.m1792.bad beta1betaModes.m1792.bad row1792_addresses 416 53 = true := by decide +kernel

theorem row1792_window6 : Scalars.locatedWindow BetaIrreducible20Expanded.m1792.bad beta1betaModes.m1792.bad row1792_addresses 469 48 = true := by decide +kernel

theorem row1792_window7 : Scalars.locatedWindow BetaIrreducible20Expanded.m1792.bad beta1betaModes.m1792.bad row1792_addresses 517 44 = true := by decide +kernel

theorem row1792_window8 : Scalars.locatedWindow BetaIrreducible20Expanded.m1792.bad beta1betaModes.m1792.bad row1792_addresses 561 41 = true := by decide +kernel

theorem row1792_window9 : Scalars.locatedWindow BetaIrreducible20Expanded.m1792.bad beta1betaModes.m1792.bad row1792_addresses 602 39 = true := by decide +kernel

theorem row1792_window10 : Scalars.locatedWindow BetaIrreducible20Expanded.m1792.bad beta1betaModes.m1792.bad row1792_addresses 641 36 = true := by decide +kernel

theorem row1792_window11 : Scalars.locatedWindow BetaIrreducible20Expanded.m1792.bad beta1betaModes.m1792.bad row1792_addresses 677 35 = true := by decide +kernel

theorem row1792_window12 : Scalars.locatedWindow BetaIrreducible20Expanded.m1792.bad beta1betaModes.m1792.bad row1792_addresses 712 33 = true := by decide +kernel

theorem row1792_window13 : Scalars.locatedWindow BetaIrreducible20Expanded.m1792.bad beta1betaModes.m1792.bad row1792_addresses 745 32 = true := by decide +kernel

theorem row1792_window14 : Scalars.locatedWindow BetaIrreducible20Expanded.m1792.bad beta1betaModes.m1792.bad row1792_addresses 777 30 = true := by decide +kernel

theorem row1792_window15 : Scalars.locatedWindow BetaIrreducible20Expanded.m1792.bad beta1betaModes.m1792.bad row1792_addresses 807 29 = true := by decide +kernel

theorem row1792_window16 : Scalars.locatedWindow BetaIrreducible20Expanded.m1792.bad beta1betaModes.m1792.bad row1792_addresses 836 28 = true := by decide +kernel

theorem row1792_window17 : Scalars.locatedWindow BetaIrreducible20Expanded.m1792.bad beta1betaModes.m1792.bad row1792_addresses 864 28 = true := by decide +kernel

theorem row1792_window18 : Scalars.locatedWindow BetaIrreducible20Expanded.m1792.bad beta1betaModes.m1792.bad row1792_addresses 892 27 = true := by decide +kernel

theorem row1792_window19 : Scalars.locatedWindow BetaIrreducible20Expanded.m1792.bad beta1betaModes.m1792.bad row1792_addresses 919 26 = true := by decide +kernel

theorem row1792_window20 : Scalars.locatedWindow BetaIrreducible20Expanded.m1792.bad beta1betaModes.m1792.bad row1792_addresses 945 25 = true := by decide +kernel

theorem row1792_window21 : Scalars.locatedWindow BetaIrreducible20Expanded.m1792.bad beta1betaModes.m1792.bad row1792_addresses 970 25 = true := by decide +kernel

theorem row1792_window22 : Scalars.locatedWindow BetaIrreducible20Expanded.m1792.bad beta1betaModes.m1792.bad row1792_addresses 995 24 = true := by decide +kernel

theorem row1792_window23 : Scalars.locatedWindow BetaIrreducible20Expanded.m1792.bad beta1betaModes.m1792.bad row1792_addresses 1019 23 = true := by decide +kernel

theorem row1792_window24 : Scalars.locatedWindow BetaIrreducible20Expanded.m1792.bad beta1betaModes.m1792.bad row1792_addresses 1042 23 = true := by decide +kernel

theorem row1792_window25 : Scalars.locatedWindow BetaIrreducible20Expanded.m1792.bad beta1betaModes.m1792.bad row1792_addresses 1065 22 = true := by decide +kernel

theorem row1792_window26 : Scalars.locatedWindow BetaIrreducible20Expanded.m1792.bad beta1betaModes.m1792.bad row1792_addresses 1087 22 = true := by decide +kernel

theorem row1792_window27 : Scalars.locatedWindow BetaIrreducible20Expanded.m1792.bad beta1betaModes.m1792.bad row1792_addresses 1109 22 = true := by decide +kernel

theorem row1792_window28 : Scalars.locatedWindow BetaIrreducible20Expanded.m1792.bad beta1betaModes.m1792.bad row1792_addresses 1131 21 = true := by decide +kernel

theorem row1792_window29 : Scalars.locatedWindow BetaIrreducible20Expanded.m1792.bad beta1betaModes.m1792.bad row1792_addresses 1152 21 = true := by decide +kernel

theorem row1792_window30 : Scalars.locatedWindow BetaIrreducible20Expanded.m1792.bad beta1betaModes.m1792.bad row1792_addresses 1173 20 = true := by decide +kernel

theorem row1792_window31 : Scalars.locatedWindow BetaIrreducible20Expanded.m1792.bad beta1betaModes.m1792.bad row1792_addresses 1193 20 = true := by decide +kernel

theorem row1792_window32 : Scalars.locatedWindow BetaIrreducible20Expanded.m1792.bad beta1betaModes.m1792.bad row1792_addresses 1213 20 = true := by decide +kernel

theorem row1792_window33 : Scalars.locatedWindow BetaIrreducible20Expanded.m1792.bad beta1betaModes.m1792.bad row1792_addresses 1233 19 = true := by decide +kernel

theorem row1792_window34 : Scalars.locatedWindow BetaIrreducible20Expanded.m1792.bad beta1betaModes.m1792.bad row1792_addresses 1252 19 = true := by decide +kernel

theorem row1792_window35 : Scalars.locatedWindow BetaIrreducible20Expanded.m1792.bad beta1betaModes.m1792.bad row1792_addresses 1271 19 = true := by decide +kernel

theorem row1792_window36 : Scalars.locatedWindow BetaIrreducible20Expanded.m1792.bad beta1betaModes.m1792.bad row1792_addresses 1290 19 = true := by decide +kernel

theorem row1792_window37 : Scalars.locatedWindow BetaIrreducible20Expanded.m1792.bad beta1betaModes.m1792.bad row1792_addresses 1309 18 = true := by decide +kernel

theorem row1792_window38 : Scalars.locatedWindow BetaIrreducible20Expanded.m1792.bad beta1betaModes.m1792.bad row1792_addresses 1327 18 = true := by decide +kernel

theorem row1792_window39 : Scalars.locatedWindow BetaIrreducible20Expanded.m1792.bad beta1betaModes.m1792.bad row1792_addresses 1345 14 = true := by decide +kernel

theorem row1792 : Scalars.Receipt GateBits.models[3]! 1792 beta1betaModes.m1792.bad :=
  Scalars.receipt (m := GateBits.models[3]!) (r := BetaIrreducible20Modes.m1792) (expanded := BetaIrreducible20Expanded.m1792.bad)
    (ids := BetaPrefixes.p331) (addresses := row1792_addresses)
    (by decide +kernel) (by decide +kernel) BetaScalarPrefixes.p331 BetaIrreducible20Book.complete1792
    (by decide +kernel) (Scalars.located_of_windows (by have h := (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join row1792_window0 row1792_window1) row1792_window2) row1792_window3) row1792_window4) row1792_window5) row1792_window6) row1792_window7) row1792_window8) row1792_window9) row1792_window10) row1792_window11) row1792_window12) row1792_window13) row1792_window14) row1792_window15) row1792_window16) row1792_window17) row1792_window18) row1792_window19) row1792_window20) row1792_window21) row1792_window22) row1792_window23) row1792_window24) row1792_window25) row1792_window26) row1792_window27) row1792_window28) row1792_window29) row1792_window30) row1792_window31) row1792_window32) row1792_window33) row1792_window34) row1792_window35) row1792_window36) row1792_window37) row1792_window38) row1792_window39); rw [row1792_length]; exact h))

end Seven.GateSheet.BetaScalarReceipts27
