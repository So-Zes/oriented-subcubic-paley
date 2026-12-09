module

public import Draft.Core.GateRowsData.AlphaIrreducible5Book
public import Draft.Core.GateRowsData.AlphaIrreducible5Expanded
public import Draft.Core.GateRowsData.AlphaScalarPrefixes
public import Draft.Core.GateRowsData.alpha1betaModesPart0
public import Draft.Core.GateRowsData.alpha1betaModesPart1
public import Draft.Core.GateRowsData.alpha1betaModesPart3
public import Draft.Core.GateRowsData.alpha1betaModesPart4
public import Draft.Core.GateRowsData.alpha1betaModesPart5
public import Draft.Core.GateRowsData.alpha1betaModesPart6
public import Draft.Core.GateScalarReceipt
public import Draft.Core.GateScalarWindows

@[expose] public section

/-! # Numerical least-prefix receipts for the alpha model -/

namespace Seven.GateSheet.AlphaScalarReceipts5

open GateBits Scalars

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def row605_addresses : Array Nat := (wordBlock 8 60 0x51504f4e4d4c4b4a494847464544434241403f3e3d3c3b3a393837363534333231302f2e191817161514131211100f0e0d0c0b0a0908070603020100 ++
      wordBlock 8 60 0xb3b2b1b4b0afaeabaaa9a8a6a7a5adaca4a09f9e9d9c9b9a2c2b292827201f2322211e1d1c2d2a2625241b1a05000201cac9c8c65958575655545352 ++
      wordBlock 8 60 0x828088877f73727471706f6e66656d6c6b61606463625e5f5d6a5c6769685b5a04010002d1cfd0c7c1c0bfbab9b8b7a3a2a1c5c4c2c3bebdbbbcb6b5 ++
      wordBlock 8 36 0xcecdcccb7e7d7c999897967b7a799594939278777675908f918d8e8c8b8a898685838481).toArray

theorem row605_length : List.length AlphaIrreducible5Expanded.m605.bad = 216 := by decide +kernel

theorem row605_window0 : Scalars.locatedWindow AlphaIrreducible5Expanded.m605.bad alpha1betaModes.m605.bad row605_addresses 0 100 = true := by decide +kernel

theorem row605_window1 : Scalars.locatedWindow AlphaIrreducible5Expanded.m605.bad alpha1betaModes.m605.bad row605_addresses 100 100 = true := by decide +kernel

theorem row605_window2 : Scalars.locatedWindow AlphaIrreducible5Expanded.m605.bad alpha1betaModes.m605.bad row605_addresses 200 16 = true := by decide +kernel

theorem row605 : Scalars.Receipt GateBits.models[1]! 605 alpha1betaModes.m605.bad :=
  Scalars.receipt (m := GateBits.models[1]!) (r := AlphaIrreducible5Modes.m605) (expanded := AlphaIrreducible5Expanded.m605.bad)
    (ids := AlphaPrefixes.p32) (addresses := row605_addresses)
    (by decide +kernel) (by decide +kernel) AlphaScalarPrefixes.p32 AlphaIrreducible5Book.complete605
    (by decide +kernel) (Scalars.located_of_windows (by have h := (Scalars.locatedWindow_join (Scalars.locatedWindow_join row605_window0 row605_window1) row605_window2); rw [row605_length]; exact h))

def row607_addresses : Array Nat := (wordBlock 10 60 0x2248821c862148420c82204801fc7e1f47c1ec7a1e4781846017c5e1745c16c5a14c521445013c4e1344c12c1e0741c06c1a0641805c160541404c120441003c0e0340c0140400c0200400 ++
      wordBlock 10 60 0x3d4f43ccf23c4f03bcee3b4ec3acea3a4e839ce6394e438ce2384e037cde374dc36cda364d829ca6294a428ca2284a027c9e2749c26c9a2649825c962549424c922449023c8e2348c22c8a ++
      wordBlock 10 60 0x806007fdfe7f5fc7edfa7e5f849d264952448d224852047d1e4751c46d1a4651845d164551444d124451043d0e4350c42d0a4250841d064150440d02405003fcfe3f4fc3ecfa3e4f83dcf6 ++
      wordBlock 10 60 0x8fe3e8f63c8ee3a8e6388de368d6348ce328c6308be2e8b62c8ae2a8a62889e268962488e228862087e1e8761c86e1a8661885e168561484e128461083e0e8360c82e0a8260881e0681604 ++
      wordBlock 10 60 0xd5f56d5754d4f52d2748d1f46d1744d0f42aaeaaaa6a8a9ea6a96a4a8ea2a86a0a7e9ea769ca6e9aa6698a5e96a5694a4e92a4690a3e8ea368ca2e8aa2688a1e86a1684a0e82a068090640 ++
      wordBlock 10 60 0x1505512c4d1304811c4612849110421004510c410fc3d0ec390f83c0e8380280b0240801807efbbdef3baedf70dbf6edb76cdaf6ada768d9f66d9764d8f62d8760d7f5ed775cd6f5ad6758 ++
      wordBlock 10 60 0x35cd6354d434cd2344d033cce330cb334ca324c7320c6314c430cc12fcbd308c02f8bc2e8b82d8bb2e4b72d0b22c0b52ccb12bcad2aca92b8ac2a8a81d8751d0771cc721c4701645815c56 ++
      wordBlock 10 60 0x7c5ee7a9e97b5eb7b1e871dc6769db765d7755d3761d6751d2741ce731d173dcd72dca725c8715c2711c3705bf701be6f5bc6b5ab6a9a96e9b86d9bb6e5b76d5b36c5af6d1b26c1ae6b1a8 ++
      wordBlock 10 60 0x9825f97a5a966589765c96e5594e52946569525093e4690e4293a4d9324b92a49922479164480dfa7e5f8801ff7f9fd7f1fb79de6791e578de2785e077dde775dc7ddf67d5f47cdef7c9f0 ++
      wordBlock 10 60 0xcb72ccaf2aca728cc727d0740cdf1dc6b26c9724c8b23c8720c7b1fc731bc6319c5f169f27b9e6789de769f67a9d6749c26f9ba739ca719b26b9b66a9a6689fe7e95e6799a659926398a61 ++
      wordBlock 10 60 0xf17c4f0fbbee3b6ed7b4ecfb2eb3adeababea7a6e93a2e9fa8e97a3e879fe779be839ee739ae6399ec7b0ebfaed4750d3f4ed374cd2b4bcfb3fcef3dcf33ace738cdb33cd734ccb30cbb2f ++
      wordBlock 10 60 0x4dd3a4d9394c9354c5344c1334bd2b4b92a4b5294b1281b06f1b86d1ac6a1a0691986719464188631304b134340cc370d8350bc320b8310b4300b0280ac270a8260a42509023088210801f ++
      wordBlock 10 60 0x5bd755b96d5d1735c9715c16c5716b56d5a59d6a59969595685916058d5f5895e5855d56558559575555454d525455053d4d5394c52d495294851d465154450d3f5093e5053d5013c4e13b ++
      wordBlock 10 60 0x809fd7f1fb7e9f97e2007fdfe65193649916418f6398d631a7699a5691a3685a26819e67d9c6759b661996699665d9562187611856198060d7f6097e6057d5e57c5e17b5dd7a5d98b62989 ++
      wordBlock 10 60 0xb86e0b7edeb76dab66d8b5ed5b52d6b4ed2ba2e7ba6e6b96e4b8ee2b06cbb2ad1b42cfb32ceb36c9b22c7b16c4b1ac3b0abcb02bfafabdaeebaae6b0abeaeadeb6ae2b5ad2b3acab1ab6ac ++
      wordBlock 10 60 0xde77ae4b91e3f90ddf78ddb75dd373dcb71c0f04c0b01c02ffbfafdc5313c4b15c4710c3f0ec370cc2f0ac2708c1efcc1b05beef0bbef7beaf9bdaf8bd6f4bcaf3bbaf1bb2edbaaebb72db ++
      wordBlock 10 30 0xf0bc1f03bfee797e5b95e5393e378ee2f8ce2b85e2784e1f88e0f86e0b7ee077de037cdff7b).toArray

theorem row607_length : List.length AlphaIrreducible5Expanded.m607.bad = 990 := by decide +kernel

theorem row607_window0 : Scalars.locatedWindow AlphaIrreducible5Expanded.m607.bad alpha1betaModes.m607.bad row607_addresses 0 100 = true := by decide +kernel

theorem row607_window1 : Scalars.locatedWindow AlphaIrreducible5Expanded.m607.bad alpha1betaModes.m607.bad row607_addresses 100 100 = true := by decide +kernel

theorem row607_window2 : Scalars.locatedWindow AlphaIrreducible5Expanded.m607.bad alpha1betaModes.m607.bad row607_addresses 200 87 = true := by decide +kernel

theorem row607_window3 : Scalars.locatedWindow AlphaIrreducible5Expanded.m607.bad alpha1betaModes.m607.bad row607_addresses 287 70 = true := by decide +kernel

theorem row607_window4 : Scalars.locatedWindow AlphaIrreducible5Expanded.m607.bad alpha1betaModes.m607.bad row607_addresses 357 59 = true := by decide +kernel

theorem row607_window5 : Scalars.locatedWindow AlphaIrreducible5Expanded.m607.bad alpha1betaModes.m607.bad row607_addresses 416 53 = true := by decide +kernel

theorem row607_window6 : Scalars.locatedWindow AlphaIrreducible5Expanded.m607.bad alpha1betaModes.m607.bad row607_addresses 469 48 = true := by decide +kernel

theorem row607_window7 : Scalars.locatedWindow AlphaIrreducible5Expanded.m607.bad alpha1betaModes.m607.bad row607_addresses 517 44 = true := by decide +kernel

theorem row607_window8 : Scalars.locatedWindow AlphaIrreducible5Expanded.m607.bad alpha1betaModes.m607.bad row607_addresses 561 41 = true := by decide +kernel

theorem row607_window9 : Scalars.locatedWindow AlphaIrreducible5Expanded.m607.bad alpha1betaModes.m607.bad row607_addresses 602 39 = true := by decide +kernel

theorem row607_window10 : Scalars.locatedWindow AlphaIrreducible5Expanded.m607.bad alpha1betaModes.m607.bad row607_addresses 641 36 = true := by decide +kernel

theorem row607_window11 : Scalars.locatedWindow AlphaIrreducible5Expanded.m607.bad alpha1betaModes.m607.bad row607_addresses 677 35 = true := by decide +kernel

theorem row607_window12 : Scalars.locatedWindow AlphaIrreducible5Expanded.m607.bad alpha1betaModes.m607.bad row607_addresses 712 33 = true := by decide +kernel

theorem row607_window13 : Scalars.locatedWindow AlphaIrreducible5Expanded.m607.bad alpha1betaModes.m607.bad row607_addresses 745 32 = true := by decide +kernel

theorem row607_window14 : Scalars.locatedWindow AlphaIrreducible5Expanded.m607.bad alpha1betaModes.m607.bad row607_addresses 777 30 = true := by decide +kernel

theorem row607_window15 : Scalars.locatedWindow AlphaIrreducible5Expanded.m607.bad alpha1betaModes.m607.bad row607_addresses 807 29 = true := by decide +kernel

theorem row607_window16 : Scalars.locatedWindow AlphaIrreducible5Expanded.m607.bad alpha1betaModes.m607.bad row607_addresses 836 28 = true := by decide +kernel

theorem row607_window17 : Scalars.locatedWindow AlphaIrreducible5Expanded.m607.bad alpha1betaModes.m607.bad row607_addresses 864 28 = true := by decide +kernel

theorem row607_window18 : Scalars.locatedWindow AlphaIrreducible5Expanded.m607.bad alpha1betaModes.m607.bad row607_addresses 892 27 = true := by decide +kernel

theorem row607_window19 : Scalars.locatedWindow AlphaIrreducible5Expanded.m607.bad alpha1betaModes.m607.bad row607_addresses 919 26 = true := by decide +kernel

theorem row607_window20 : Scalars.locatedWindow AlphaIrreducible5Expanded.m607.bad alpha1betaModes.m607.bad row607_addresses 945 25 = true := by decide +kernel

theorem row607_window21 : Scalars.locatedWindow AlphaIrreducible5Expanded.m607.bad alpha1betaModes.m607.bad row607_addresses 970 20 = true := by decide +kernel

theorem row607 : Scalars.Receipt GateBits.models[1]! 607 alpha1betaModes.m607.bad :=
  Scalars.receipt (m := GateBits.models[1]!) (r := AlphaIrreducible5Modes.m607) (expanded := AlphaIrreducible5Expanded.m607.bad)
    (ids := AlphaPrefixes.p311) (addresses := row607_addresses)
    (by decide +kernel) (by decide +kernel) AlphaScalarPrefixes.p311 AlphaIrreducible5Book.complete607
    (by decide +kernel) (Scalars.located_of_windows (by have h := (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join row607_window0 row607_window1) row607_window2) row607_window3) row607_window4) row607_window5) row607_window6) row607_window7) row607_window8) row607_window9) row607_window10) row607_window11) row607_window12) row607_window13) row607_window14) row607_window15) row607_window16) row607_window17) row607_window18) row607_window19) row607_window20) row607_window21); rw [row607_length]; exact h))

def row609_addresses : Array Nat := (wordBlock 8 60 0x1312019f9e9d9c9897969341403f3e3d3c3b3a393837363534333231302f2e2d2c2b2a29282726252423222111100f0e0d0c0b0a0908070605040300 ++
      wordBlock 8 60 0x484746454202aaa9a8a79b9a999591908f7e7d7c7b928e898d8b8c8a8786858488838281807f7a7976777473727875201f1e1d1c1b1a171918161514 ++
      wordBlock 8 51 0xa5a6a4a3a2a1a09466656463626160715f5a5e5d5c5b6e6d6c6b706a6f696867595857565453525155504f4e4d4c44434b4a49).toArray

theorem row609_length : List.length AlphaIrreducible5Expanded.m609.bad = 171 := by decide +kernel

theorem row609_window0 : Scalars.locatedWindow AlphaIrreducible5Expanded.m609.bad alpha1betaModes.m609.bad row609_addresses 0 100 = true := by decide +kernel

theorem row609_window1 : Scalars.locatedWindow AlphaIrreducible5Expanded.m609.bad alpha1betaModes.m609.bad row609_addresses 100 71 = true := by decide +kernel

theorem row609 : Scalars.Receipt GateBits.models[1]! 609 alpha1betaModes.m609.bad :=
  Scalars.receipt (m := GateBits.models[1]!) (r := AlphaIrreducible5Modes.m609) (expanded := AlphaIrreducible5Expanded.m609.bad)
    (ids := AlphaPrefixes.p32) (addresses := row609_addresses)
    (by decide +kernel) (by decide +kernel) AlphaScalarPrefixes.p32 AlphaIrreducible5Book.complete609
    (by decide +kernel) (Scalars.located_of_windows (by have h := (Scalars.locatedWindow_join row609_window0 row609_window1); rw [row609_length]; exact h))

def row613_addresses : Array Nat := (wordBlock 8 60 0x5f5e5d4241403f3e3d3c3b302f2e2d2c2b2a292827262524232221201f1e1d1c1b1a191817161514131211100f0e0d0c0b0a09080706050403020100 ++
      wordBlock 8 60 0x211c1004000201f4f3e8e7e6e5e4999897969594939291908f8e8d8c8b8a898887868584838281807f7e7d7c7b6e6d6c6b6a69686766656463626160 ++
      wordBlock 8 60 0x707a796f615f5d62605e5856575c5b5a59553534383736323a39333116151413121b1a19181711060f0e0d0c0b0a0908070503201f1e1d2625242322 ++
      wordBlock 8 60 0x181716151413121b110310010002f6f5edebeceae9e1e0e2d6d9d8d7d5d4d3d2d1c9c8c7c6cfcecdcccbcae3dddcdfdedbdad0c57877767572717473 ++
      wordBlock 8 60 0x9e9d9ca3a2a5a49ba1a09a5f625e615d604d5354504f52514e47464845444c4b4a43490b0a090807060f0e0d0c0521201f1e1d26252423221c041a19 ++
      wordBlock 8 39 0xf7f8f2f0f1efeeb9b8b7c4bebdbcc3c2c1c0bfb5b4b3b2b1b0afadaeb6bbacabaaa7a9a8baa69f).toArray

theorem row613_length : List.length AlphaIrreducible5Expanded.m613.bad = 339 := by decide +kernel

theorem row613_window0 : Scalars.locatedWindow AlphaIrreducible5Expanded.m613.bad alpha1betaModes.m613.bad row613_addresses 0 100 = true := by decide +kernel

theorem row613_window1 : Scalars.locatedWindow AlphaIrreducible5Expanded.m613.bad alpha1betaModes.m613.bad row613_addresses 100 100 = true := by decide +kernel

theorem row613_window2 : Scalars.locatedWindow AlphaIrreducible5Expanded.m613.bad alpha1betaModes.m613.bad row613_addresses 200 87 = true := by decide +kernel

theorem row613_window3 : Scalars.locatedWindow AlphaIrreducible5Expanded.m613.bad alpha1betaModes.m613.bad row613_addresses 287 52 = true := by decide +kernel

theorem row613 : Scalars.Receipt GateBits.models[1]! 613 alpha1betaModes.m613.bad :=
  Scalars.receipt (m := GateBits.models[1]!) (r := AlphaIrreducible5Modes.m613) (expanded := AlphaIrreducible5Expanded.m613.bad)
    (ids := AlphaPrefixes.p31) (addresses := row613_addresses)
    (by decide +kernel) (by decide +kernel) AlphaScalarPrefixes.p31 AlphaIrreducible5Book.complete613
    (by decide +kernel) (Scalars.located_of_windows (by have h := (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join row613_window0 row613_window1) row613_window2) row613_window3); rw [row613_length]; exact h))

theorem row615 : Scalars.Receipt GateBits.models[1]! 615 alpha1betaModes.m615.bad :=
  Scalars.receipt (m := GateBits.models[1]!) (r := AlphaIrreducible5Modes.m615) (expanded := AlphaIrreducible5Expanded.m615.bad)
    (ids := AlphaPrefixes.p31) (addresses := (wordBlock 7 60 0x5ab17ae3464c162e54a122618284062038004060c07ef9ebc76e9cb86ed19b262c0f1d386c8901e3868c16284880e182840608080 ++
      wordBlock 7 54 0x26ce952e6488f26345890e13160c94a854ad3a64a911a24280f8406203860a04002b362857ad56a53a5467b56cc1931).toArray)
    (by decide +kernel) (by decide +kernel) AlphaScalarPrefixes.p31 AlphaIrreducible5Book.complete615
    (by decide +kernel) (by decide +kernel)

theorem row625 : Scalars.Receipt GateBits.models[1]! 625 alpha1betaModes.m625.bad :=
  Scalars.receipt (m := GateBits.models[1]!) (r := AlphaIrreducible5Modes.m625) (expanded := AlphaIrreducible5Expanded.m625.bad)
    (ids := AlphaPrefixes.p31) (addresses := (wordBlock 4 18 0xa98102b65021743210).toArray)
    (by decide +kernel) (by decide +kernel) AlphaScalarPrefixes.p31 AlphaIrreducible5Book.complete625
    (by decide +kernel) (by decide +kernel)

theorem row631 : Scalars.Receipt GateBits.models[1]! 631 alpha1betaModes.m631.bad :=
  Scalars.receipt (m := GateBits.models[1]!) (r := AlphaIrreducible5Modes.m631) (expanded := AlphaIrreducible5Expanded.m631.bad)
    (ids := AlphaPrefixes.p31) (addresses := (wordBlock 7 60 0x82e9dbe7af1cb86ed9a9d3c64c1a2a5cb14262c48a080c2810009fa84e992a446890a03e70d9a3260b962a346080e182840608080 ++
      wordBlock 7 30 0x203364c18b45eb96ac56a55183464b152e488901e381850800101).toArray)
    (by decide +kernel) (by decide +kernel) AlphaScalarPrefixes.p31 AlphaIrreducible5Book.complete631
    (by decide +kernel) (by decide +kernel)

def row633_addresses : Array Nat := (wordBlock 8 60 0x47464544434241403f3e3d3c342e2d2c2b2a292827262524232221201f1e1d1c1b1a191817161514131211100f0e0d0c0b0a09080706050403020100 ++
      wordBlock 8 60 0x2f2729282524261e1f1d1c1412111308060409070503222023211a18161b1917150f0d0b100e0c0a0100028a85845554535251504f4e4d4c4b4a4948 ++
      wordBlock 8 60 0xc0f0b0e0a1f1c1e1d06090508040703181b171a1619150002018b8786807f83828179787374727d7c7a7e7b77767571706e6d6f3d3c3e3b32333130 ++
      wordBlock 8 51 0x8c89886b6c6a69685c5d67656661646063625b5a595e5f5658573c3e3d3a373938353628272924262512141113222321200d10).toArray

theorem row633_length : List.length AlphaIrreducible5Expanded.m633.bad = 231 := by decide +kernel

theorem row633_window0 : Scalars.locatedWindow AlphaIrreducible5Expanded.m633.bad alpha1betaModes.m633.bad row633_addresses 0 100 = true := by decide +kernel

theorem row633_window1 : Scalars.locatedWindow AlphaIrreducible5Expanded.m633.bad alpha1betaModes.m633.bad row633_addresses 100 100 = true := by decide +kernel

theorem row633_window2 : Scalars.locatedWindow AlphaIrreducible5Expanded.m633.bad alpha1betaModes.m633.bad row633_addresses 200 31 = true := by decide +kernel

theorem row633 : Scalars.Receipt GateBits.models[1]! 633 alpha1betaModes.m633.bad :=
  Scalars.receipt (m := GateBits.models[1]!) (r := AlphaIrreducible5Modes.m633) (expanded := AlphaIrreducible5Expanded.m633.bad)
    (ids := AlphaPrefixes.p31) (addresses := row633_addresses)
    (by decide +kernel) (by decide +kernel) AlphaScalarPrefixes.p31 AlphaIrreducible5Book.complete633
    (by decide +kernel) (Scalars.located_of_windows (by have h := (Scalars.locatedWindow_join (Scalars.locatedWindow_join row633_window0 row633_window1) row633_window2); rw [row633_length]; exact h))

theorem row652 : Scalars.Receipt GateBits.models[1]! 652 alpha1betaModes.m652.bad :=
  Scalars.receipt (m := GateBits.models[1]!) (r := AlphaIrreducible5Modes.m652) (expanded := AlphaIrreducible5Expanded.m652.bad)
    (ids := AlphaPrefixes.p0) (addresses := ([]).toArray)
    (by decide +kernel) (by decide +kernel) AlphaScalarPrefixes.p0 AlphaIrreducible5Book.complete652
    (by decide +kernel) (by decide +kernel)

theorem row658 : Scalars.Receipt GateBits.models[1]! 658 alpha1betaModes.m658.bad :=
  Scalars.receipt (m := GateBits.models[1]!) (r := AlphaIrreducible5Modes.m658) (expanded := AlphaIrreducible5Expanded.m658.bad)
    (ids := AlphaPrefixes.p0) (addresses := (wordBlock 2 9 0x94a4).toArray)
    (by decide +kernel) (by decide +kernel) AlphaScalarPrefixes.p0 AlphaIrreducible5Book.complete658
    (by decide +kernel) (by decide +kernel)

end Seven.GateSheet.AlphaScalarReceipts5
