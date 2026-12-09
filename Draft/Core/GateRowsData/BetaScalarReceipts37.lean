module

public import Draft.Core.GateRowsData.BetaIrreducible15Book
public import Draft.Core.GateRowsData.BetaIrreducible15Expanded
public import Draft.Core.GateRowsData.BetaIrreducible23Book
public import Draft.Core.GateRowsData.BetaIrreducible23Expanded
public import Draft.Core.GateRowsData.BetaScalarPrefixes
public import Draft.Core.GateRowsData.beta1betaModesPart1
public import Draft.Core.GateRowsData.beta1betaModesPart2
public import Draft.Core.GateScalarReceipt
public import Draft.Core.GateScalarWindows

@[expose] public section

/-! # Numerical least-prefix receipts for the beta model -/

namespace Seven.GateSheet.BetaScalarReceipts37

open GateBits Scalars

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def row2526_addresses : Array Nat := (wordBlock 10 60 0x2bcae1745c16c5a1645815c561545414c521445013c4e1344c12c4a1244811c461144410c421042a0a42809c260942408c220842007c1e0741c06c1a0641805c160540a0240801c0400c00 ++
      wordBlock 10 60 0x4e9394e11043d0e4350c42d0a4250841d064150440d02405003fcfe3f4fc3ecfa3e4f83dcf63d4f43ccf23c4f03bcee3b4ec3acea320c7318c5310c3308c1300bf2f8bd2f0bb2e8b92dcb2 ++
      wordBlock 10 60 0x5d9755d1735c9715c16f5b96d5b16b5a9695a1675996559163589615815f5795d5715b56959561575595555153549515414f5394d5314b52949521475194551143509415013f4f93d4f13b ++
      wordBlock 10 60 0xb16c4b0ec2b06baae6b8a1e86a1684a0e82a06809fe7e9f67c98e629866097e5e9765c96e5a9665895e569565494e529465093e4e9364c8ce328c6308be2e8b62c8ae2488e228862087d77 ++
      wordBlock 10 60 0xc6b19c6317c5b15c5313c4b11c430fc3b0dc330bc2b09c2307c1b05c1303c0b01c02ffbfafdbf2fbbeaf9be2f7bdaf5bd2f3b66d8b5ed6b56d4b4ed2b46d0b3eceb36ccb2ecab26c8b1ec6 ++
      wordBlock 10 60 0xcc300bc320c43e1003f0f43c0b42b0b82c04811050130140600b41d033fcfb3dcf33bceb39ce337cdb35cd333ccb31cc32fcbb2dcb32bcab29ca327c9b25c9323c8b21c831fc7b1dc731b ++
      wordBlock 10 60 0x44d12444e638cdd37cde39ce93a0e5390e2384e036cdc368b82d8b02c4ac298a4278a7294a228ca12809f274ad2a8ab2a4a826c9c2589525093244922689825c990e8380d83b0e4370d035 ++
      wordBlock 10 60 0x7f5fb7e9fc7ddf47d5f27cde979de8791e3781ed7adec7a9e6795e2785df4b12d4ad2a4b9294a1234891d47d1e4dd364c1354d1334c9314bd2749924495204851746d1a465184511547116 ++
      wordBlock 10 60 0x9b66b9926599a4a91e489164b9264690e448aa298a22789a258621686e1a86617856148320b82a0981e068160480e0d82202805f07bdf17ba1e8761c8460f84a138420e7fdfe7e5f87da00 ++
      wordBlock 10 60 0xeb2f0bbeeebc6edba6e6baae8b9ee2b86e3b82deb7edcb76f2bb2ebb96e4b6edaaf6bbaf2b3abeaeab6acadeb6ad6b4acab1ac2699aa6899e7b9ea799e2769d2719ca709de759ce6f9ba6c ++
      wordBlock 10 60 0xf4fd0f3fcdf33caeefb9ed3b3ecbb1ec3bdef3baee3b7edbb5ebff8fdff6fd7e5f93e3f8be0f7fdef6fddf73d8f5fe7f9be1f6bd9f57d6f23c7f1bc4f0fc2f07c9f17c0effbeeafaaebbad ++
      wordBlock 10 60 0x1f88420c771d8751d07c1f47b1e8791e0671a8661a4651a063190621c4701cc721b86f1b46c1ac611786017c1003c0e0340b03001fc7f0fbbedfabe9fd3f2fcfeffafecfa3d2f47cef2fd4 ++
      wordBlock 10 60 0x659956699c66d9461d866158464d926017f5f97d5f18260d815ed7a5e578348d9344d033cd835cd6334ce350d3354cc32cca324b52ccb4208892408823c872348e2308b22886214812007f ++
      wordBlock 10 60 0x749d36d9b76d5b4745d073db06cdb26c5af6b9ca725ce735c8731c7719c5711cb709c3705c0695a468dad6b1a26ada86a5aa685a069da667d916418f6398d6318b6799d629896219966197 ++
      wordBlock 10 60 0xaa2a7a669aa6297a769ca7e9ea4e96a4a91a4295a3e94a368ea328ba6e8aa26888fa4190a3d9023c8fe3a8ee378da398e2358d1bf6f5bc6edba6f9b96e1d875dd6755de775dc769db765d4 ++
      wordBlock 10 60 0xd8b6ada760d8793e4b91e6b99e6397e5b90e5794e3f5fd6f5ed775cd4750d3f52d3b58d5f5ad5b59d2f4ad374cd2748d1b47d5745d1354d4f43d0ac0afabfaaea6a96a4a8eaaa8aa1a82a9 ++
      wordBlock 10 57 0x387e1b8ee3785e138be2b8ce0f88e2782e93a3ea7a2ea3a7e87a0e9ba5e7f7ae0779de377ddb75e037fdd37edf77cdef73e739ee779bda367d9b65dcb71dbb6ddc36fd9363db36b).toArray

theorem row2526_length : List.length BetaIrreducible15Expanded.m2526.bad = 1017 := by decide +kernel

theorem row2526_window0 : Scalars.locatedWindow BetaIrreducible15Expanded.m2526.bad beta1betaModes.m2526.bad row2526_addresses 0 100 = true := by decide +kernel

theorem row2526_window1 : Scalars.locatedWindow BetaIrreducible15Expanded.m2526.bad beta1betaModes.m2526.bad row2526_addresses 100 100 = true := by decide +kernel

theorem row2526_window2 : Scalars.locatedWindow BetaIrreducible15Expanded.m2526.bad beta1betaModes.m2526.bad row2526_addresses 200 87 = true := by decide +kernel

theorem row2526_window3 : Scalars.locatedWindow BetaIrreducible15Expanded.m2526.bad beta1betaModes.m2526.bad row2526_addresses 287 70 = true := by decide +kernel

theorem row2526_window4 : Scalars.locatedWindow BetaIrreducible15Expanded.m2526.bad beta1betaModes.m2526.bad row2526_addresses 357 59 = true := by decide +kernel

theorem row2526_window5 : Scalars.locatedWindow BetaIrreducible15Expanded.m2526.bad beta1betaModes.m2526.bad row2526_addresses 416 53 = true := by decide +kernel

theorem row2526_window6 : Scalars.locatedWindow BetaIrreducible15Expanded.m2526.bad beta1betaModes.m2526.bad row2526_addresses 469 48 = true := by decide +kernel

theorem row2526_window7 : Scalars.locatedWindow BetaIrreducible15Expanded.m2526.bad beta1betaModes.m2526.bad row2526_addresses 517 44 = true := by decide +kernel

theorem row2526_window8 : Scalars.locatedWindow BetaIrreducible15Expanded.m2526.bad beta1betaModes.m2526.bad row2526_addresses 561 41 = true := by decide +kernel

theorem row2526_window9 : Scalars.locatedWindow BetaIrreducible15Expanded.m2526.bad beta1betaModes.m2526.bad row2526_addresses 602 39 = true := by decide +kernel

theorem row2526_window10 : Scalars.locatedWindow BetaIrreducible15Expanded.m2526.bad beta1betaModes.m2526.bad row2526_addresses 641 36 = true := by decide +kernel

theorem row2526_window11 : Scalars.locatedWindow BetaIrreducible15Expanded.m2526.bad beta1betaModes.m2526.bad row2526_addresses 677 35 = true := by decide +kernel

theorem row2526_window12 : Scalars.locatedWindow BetaIrreducible15Expanded.m2526.bad beta1betaModes.m2526.bad row2526_addresses 712 33 = true := by decide +kernel

theorem row2526_window13 : Scalars.locatedWindow BetaIrreducible15Expanded.m2526.bad beta1betaModes.m2526.bad row2526_addresses 745 32 = true := by decide +kernel

theorem row2526_window14 : Scalars.locatedWindow BetaIrreducible15Expanded.m2526.bad beta1betaModes.m2526.bad row2526_addresses 777 30 = true := by decide +kernel

theorem row2526_window15 : Scalars.locatedWindow BetaIrreducible15Expanded.m2526.bad beta1betaModes.m2526.bad row2526_addresses 807 29 = true := by decide +kernel

theorem row2526_window16 : Scalars.locatedWindow BetaIrreducible15Expanded.m2526.bad beta1betaModes.m2526.bad row2526_addresses 836 28 = true := by decide +kernel

theorem row2526_window17 : Scalars.locatedWindow BetaIrreducible15Expanded.m2526.bad beta1betaModes.m2526.bad row2526_addresses 864 28 = true := by decide +kernel

theorem row2526_window18 : Scalars.locatedWindow BetaIrreducible15Expanded.m2526.bad beta1betaModes.m2526.bad row2526_addresses 892 27 = true := by decide +kernel

theorem row2526_window19 : Scalars.locatedWindow BetaIrreducible15Expanded.m2526.bad beta1betaModes.m2526.bad row2526_addresses 919 26 = true := by decide +kernel

theorem row2526_window20 : Scalars.locatedWindow BetaIrreducible15Expanded.m2526.bad beta1betaModes.m2526.bad row2526_addresses 945 25 = true := by decide +kernel

theorem row2526_window21 : Scalars.locatedWindow BetaIrreducible15Expanded.m2526.bad beta1betaModes.m2526.bad row2526_addresses 970 25 = true := by decide +kernel

theorem row2526_window22 : Scalars.locatedWindow BetaIrreducible15Expanded.m2526.bad beta1betaModes.m2526.bad row2526_addresses 995 22 = true := by decide +kernel

theorem row2526 : Scalars.Receipt GateBits.models[3]! 2526 beta1betaModes.m2526.bad :=
  Scalars.receipt (m := GateBits.models[3]!) (r := BetaIrreducible15Modes.m2526) (expanded := BetaIrreducible15Expanded.m2526.bad)
    (ids := BetaPrefixes.p332) (addresses := row2526_addresses)
    (by decide +kernel) (by decide +kernel) BetaScalarPrefixes.p332 BetaIrreducible15Book.complete2526
    (by decide +kernel) (Scalars.located_of_windows (by have h := (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join row2526_window0 row2526_window1) row2526_window2) row2526_window3) row2526_window4) row2526_window5) row2526_window6) row2526_window7) row2526_window8) row2526_window9) row2526_window10) row2526_window11) row2526_window12) row2526_window13) row2526_window14) row2526_window15) row2526_window16) row2526_window17) row2526_window18) row2526_window19) row2526_window20) row2526_window21) row2526_window22); rw [row2526_length]; exact h))

def row2530_addresses : Array Nat := (wordBlock 10 60 0x284a02749c2549424490148511404f1384d1304b12849120471184511043108411002809c260942408c220842007c1e0741c06c1a0641805c160541404c1202c0a0240801c060140400c00 ++
      wordBlock 10 60 0x4751c46ce2384e037cde374dc36cda364d835cd6354d434cd2344d033cce334cc32cca324c831cc6314c430cc2304c02fcbe2f4bc2ecba2e4b82dcb62d4b42ccb22c4b02bcae2b4ac2aca2 ++
      wordBlock 10 60 0x7c9e2785e077dde775dc76dda765d875dd6755d4739ca725c871dc6715c470dc26edba6ddb64ed3a4e5384dd364d5344cd324c5304bd2e4b52c4ad2a4a52849d264952448d224852047d1e ++
      wordBlock 10 60 0xa0e82a06809fe7e9f67c9ee7a9e6789de769d6749ce729c6709be6e9b65d9725b96a529465093e4e9364c9164490e429064081a058120380a01801ff7f9fd7f1fb7e9f97e1f77d9f57d1f3 ++
      wordBlock 10 60 0xb92e3b8ae1b82dfb7addb72dbb6ad9b62d7b5ad5b52d3b4ad1b42cfb3acdb32cbb2ac9b22c7b1ac5b12c3b0ac1b02bfafabdaf2bbaeab9ae2b7a4690a3e8ea368ca2e8aa2688a1e86a1684 ++
      wordBlock 10 60 0x26c9a24c922188720c8223c8e2308d2248b2288821484204801fc7e1f43d0e83b0fc3e0f0370e0360e4300c8310cc350d02f0b82b0a82c0a42d0340e03005018030100801c02ba2e7b9ae5 ++
      wordBlock 10 60 0x42d0e434ff3f9003f4fb3f0fa3e4f84651a461174591345514441124450f4210941d06411054290140d023c0f13bcee3b4eb3b0ea3a0f53d0f23ccf73d8e9394e4398e738caa2a4a82789f ++
      wordBlock 10 60 0x7bdea7ade87a5ed7b9ec78de4799e574dcb735cc709c3719c7715c4705c06e5b86d5ae6c1af6adaa6a5a66a1a7695b46cdb26c5ad6b1a3691a26859f6819d66d9c65d966559e6659a6610c ++
      wordBlock 10 60 0xaaaaba8aa1a829ea769ca6e9aa7e97a5a95a5293a6292a666c9aa699ae5794e5495656966589264b92a41902428d6318ca308da378fa3f8f23d8ee3a8e6388d2338be2e8b62c8ade77c5f0 ++
      wordBlock 10 60 0xda76ada367d9b64d9757d6f5cd6b58d6756d576cdaf6edb75ed7754d4b53d3f51d434dd3b4cd2748d1f41d0342d2b4bd1b43d1345ac2a5a9aa8a9ea9a92a3ad2b3acab1ad6b6abeaeab6ac ++
      wordBlock 10 60 0x1ec7c1c4701e0771e47a1d4741d86f1cc721b86d1b06b1a85b1a06919c6616863188651906017c611745c178591545815c56150530441003c0400c070200501801dc770dbf62d8763d835f ++
      wordBlock 10 60 0x5c9735815f5795c56d5d5bd705b16e5b5695ad6a59d665a16555957555545655a5615254553519475154452143509505054c5354a52d4f539494fd404f93d4f0a529ca628ca42649825897 ++
      wordBlock 10 60 0x84a1083e0e82a0982207749d1741cf711c570dc2719c76fdbe6f5bc63d93649946398d6318a6258b6218561d8661191641806057e5fd836097a5ed795f5785dd7c5d5765d16458d6258571 ++
      wordBlock 10 60 0xbc2f8bdef6bd6f4bceeebb6ecbaeeabbee9bca6899a6599e629866097a5f9926391e4891a4090a4187a298aa1d88e2488a218821f89e28896268721b86a1985a1885e0d8560c82e1385211 ++
      wordBlock 10 60 0xcfb3ccf72ecb72ccaf29cab27ca324c8f26c9733ccb1ec8722c771fc8315c5313c731bc6b11c4312c3f0ec6316c5f19c0b09c2b0dc330bc0700c2307c1b05c1303bf6ffbfafcbeafbbe6f1 ++
      wordBlock 10 12 0xcc331cbf39ce33acdb37cd734cef3f).toArray

theorem row2530_length : List.length BetaIrreducible23Expanded.m2530.bad = 912 := by decide +kernel

theorem row2530_window0 : Scalars.locatedWindow BetaIrreducible23Expanded.m2530.bad beta1betaModes.m2530.bad row2530_addresses 0 100 = true := by decide +kernel

theorem row2530_window1 : Scalars.locatedWindow BetaIrreducible23Expanded.m2530.bad beta1betaModes.m2530.bad row2530_addresses 100 100 = true := by decide +kernel

theorem row2530_window2 : Scalars.locatedWindow BetaIrreducible23Expanded.m2530.bad beta1betaModes.m2530.bad row2530_addresses 200 87 = true := by decide +kernel

theorem row2530_window3 : Scalars.locatedWindow BetaIrreducible23Expanded.m2530.bad beta1betaModes.m2530.bad row2530_addresses 287 70 = true := by decide +kernel

theorem row2530_window4 : Scalars.locatedWindow BetaIrreducible23Expanded.m2530.bad beta1betaModes.m2530.bad row2530_addresses 357 59 = true := by decide +kernel

theorem row2530_window5 : Scalars.locatedWindow BetaIrreducible23Expanded.m2530.bad beta1betaModes.m2530.bad row2530_addresses 416 53 = true := by decide +kernel

theorem row2530_window6 : Scalars.locatedWindow BetaIrreducible23Expanded.m2530.bad beta1betaModes.m2530.bad row2530_addresses 469 48 = true := by decide +kernel

theorem row2530_window7 : Scalars.locatedWindow BetaIrreducible23Expanded.m2530.bad beta1betaModes.m2530.bad row2530_addresses 517 44 = true := by decide +kernel

theorem row2530_window8 : Scalars.locatedWindow BetaIrreducible23Expanded.m2530.bad beta1betaModes.m2530.bad row2530_addresses 561 41 = true := by decide +kernel

theorem row2530_window9 : Scalars.locatedWindow BetaIrreducible23Expanded.m2530.bad beta1betaModes.m2530.bad row2530_addresses 602 39 = true := by decide +kernel

theorem row2530_window10 : Scalars.locatedWindow BetaIrreducible23Expanded.m2530.bad beta1betaModes.m2530.bad row2530_addresses 641 36 = true := by decide +kernel

theorem row2530_window11 : Scalars.locatedWindow BetaIrreducible23Expanded.m2530.bad beta1betaModes.m2530.bad row2530_addresses 677 35 = true := by decide +kernel

theorem row2530_window12 : Scalars.locatedWindow BetaIrreducible23Expanded.m2530.bad beta1betaModes.m2530.bad row2530_addresses 712 33 = true := by decide +kernel

theorem row2530_window13 : Scalars.locatedWindow BetaIrreducible23Expanded.m2530.bad beta1betaModes.m2530.bad row2530_addresses 745 32 = true := by decide +kernel

theorem row2530_window14 : Scalars.locatedWindow BetaIrreducible23Expanded.m2530.bad beta1betaModes.m2530.bad row2530_addresses 777 30 = true := by decide +kernel

theorem row2530_window15 : Scalars.locatedWindow BetaIrreducible23Expanded.m2530.bad beta1betaModes.m2530.bad row2530_addresses 807 29 = true := by decide +kernel

theorem row2530_window16 : Scalars.locatedWindow BetaIrreducible23Expanded.m2530.bad beta1betaModes.m2530.bad row2530_addresses 836 28 = true := by decide +kernel

theorem row2530_window17 : Scalars.locatedWindow BetaIrreducible23Expanded.m2530.bad beta1betaModes.m2530.bad row2530_addresses 864 28 = true := by decide +kernel

theorem row2530_window18 : Scalars.locatedWindow BetaIrreducible23Expanded.m2530.bad beta1betaModes.m2530.bad row2530_addresses 892 20 = true := by decide +kernel

theorem row2530 : Scalars.Receipt GateBits.models[3]! 2530 beta1betaModes.m2530.bad :=
  Scalars.receipt (m := GateBits.models[3]!) (r := BetaIrreducible23Modes.m2530) (expanded := BetaIrreducible23Expanded.m2530.bad)
    (ids := BetaPrefixes.p331) (addresses := row2530_addresses)
    (by decide +kernel) (by decide +kernel) BetaScalarPrefixes.p331 BetaIrreducible23Book.complete2530
    (by decide +kernel) (Scalars.located_of_windows (by have h := (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join row2530_window0 row2530_window1) row2530_window2) row2530_window3) row2530_window4) row2530_window5) row2530_window6) row2530_window7) row2530_window8) row2530_window9) row2530_window10) row2530_window11) row2530_window12) row2530_window13) row2530_window14) row2530_window15) row2530_window16) row2530_window17) row2530_window18); rw [row2530_length]; exact h))

end Seven.GateSheet.BetaScalarReceipts37
