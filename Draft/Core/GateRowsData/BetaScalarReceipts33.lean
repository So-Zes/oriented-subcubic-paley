module

public import Draft.Core.GateRowsData.BetaIrreducible10Book
public import Draft.Core.GateRowsData.BetaIrreducible10Expanded
public import Draft.Core.GateRowsData.BetaIrreducible12Book
public import Draft.Core.GateRowsData.BetaIrreducible12Expanded
public import Draft.Core.GateRowsData.BetaIrreducible14Book
public import Draft.Core.GateRowsData.BetaIrreducible14Expanded
public import Draft.Core.GateRowsData.BetaIrreducible15Book
public import Draft.Core.GateRowsData.BetaIrreducible15Expanded
public import Draft.Core.GateRowsData.BetaIrreducible22Book
public import Draft.Core.GateRowsData.BetaIrreducible22Expanded
public import Draft.Core.GateRowsData.BetaIrreducible23Book
public import Draft.Core.GateRowsData.BetaIrreducible23Expanded
public import Draft.Core.GateRowsData.BetaIrreducible25Book
public import Draft.Core.GateRowsData.BetaIrreducible25Expanded
public import Draft.Core.GateRowsData.BetaIrreducible27Book
public import Draft.Core.GateRowsData.BetaIrreducible27Expanded
public import Draft.Core.GateRowsData.BetaIrreducible33Book
public import Draft.Core.GateRowsData.BetaIrreducible33Expanded
public import Draft.Core.GateRowsData.BetaIrreducible34Book
public import Draft.Core.GateRowsData.BetaIrreducible34Expanded
public import Draft.Core.GateRowsData.BetaScalarPrefixes
public import Draft.Core.GateRowsData.beta1betaModesPart1
public import Draft.Core.GateRowsData.beta1betaModesPart2
public import Draft.Core.GateRowsData.beta1betaModesPart3
public import Draft.Core.GateRowsData.beta1betaModesPart4
public import Draft.Core.GateScalarReceipt
public import Draft.Core.GateScalarWindows

@[expose] public section

/-! # Numerical least-prefix receipts for the beta model -/

namespace Seven.GateSheet.BetaScalarReceipts33

open GateBits Scalars

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem row2360 : Scalars.Receipt GateBits.models[3]! 2360 beta1betaModes.m2360.bad :=
  Scalars.receipt (m := GateBits.models[3]!) (r := BetaIrreducible34Modes.m2360) (expanded := BetaIrreducible34Expanded.m2360.bad)
    (ids := BetaPrefixes.p33) (addresses := (wordBlock 5 18 0x22d62d2a838c7215e818820).toArray)
    (by decide +kernel) (by decide +kernel) BetaScalarPrefixes.p33 BetaIrreducible34Book.complete2360
    (by decide +kernel) (by decide +kernel)

def row2362_addresses : Array Nat := (wordBlock 8 60 0x402a9a87877767574737271706f6e6d6c6b6a69685a595857565554535251504f4e4847453e3d3c232221201f1e1d1c131211100f0e0d0c06050300 ++
      wordBlock 8 60 0x8090701adaca7a6a5a09f9c9b9a999897a4a3a2a19e9d6665676462605f5e5b5c63615d4c4d464342443b3a39363534383719181b1a171614150b0a ++
      wordBlock 8 54 0xabaa9496958a89939192908f888e8d8c8b8786848385827c81807f7a7b7e797d4a4b4941403f3133322d302c2f2e29282b2a26272425).toArray

theorem row2362_length : List.length BetaIrreducible27Expanded.m2362.bad = 174 := by decide +kernel

theorem row2362_window0 : Scalars.locatedWindow BetaIrreducible27Expanded.m2362.bad beta1betaModes.m2362.bad row2362_addresses 0 100 = true := by decide +kernel

theorem row2362_window1 : Scalars.locatedWindow BetaIrreducible27Expanded.m2362.bad beta1betaModes.m2362.bad row2362_addresses 100 74 = true := by decide +kernel

theorem row2362 : Scalars.Receipt GateBits.models[3]! 2362 beta1betaModes.m2362.bad :=
  Scalars.receipt (m := GateBits.models[3]!) (r := BetaIrreducible27Modes.m2362) (expanded := BetaIrreducible27Expanded.m2362.bad)
    (ids := BetaPrefixes.p331) (addresses := row2362_addresses)
    (by decide +kernel) (by decide +kernel) BetaScalarPrefixes.p331 BetaIrreducible27Book.complete2362
    (by decide +kernel) (Scalars.located_of_windows (by have h := (Scalars.locatedWindow_join row2362_window0 row2362_window1); rw [row2362_length]; exact h))

theorem row2364 : Scalars.Receipt GateBits.models[3]! 2364 beta1betaModes.m2364.bad :=
  Scalars.receipt (m := GateBits.models[3]!) (r := BetaIrreducible15Modes.m2364) (expanded := BetaIrreducible15Expanded.m2364.bad)
    (ids := BetaPrefixes.p33) (addresses := (wordBlock 4 12 0x9854ba327610).toArray)
    (by decide +kernel) (by decide +kernel) BetaScalarPrefixes.p33 BetaIrreducible15Book.complete2364
    (by decide +kernel) (by decide +kernel)

theorem row2368 : Scalars.Receipt GateBits.models[3]! 2368 beta1betaModes.m2368.bad :=
  Scalars.receipt (m := GateBits.models[3]!) (r := BetaIrreducible23Modes.m2368) (expanded := BetaIrreducible23Expanded.m2368.bad)
    (ids := BetaPrefixes.p33) (addresses := (wordBlock 5 39 0x5ab3a492b520e010759c5daa4acc50805183dcc5a92418820).toArray)
    (by decide +kernel) (by decide +kernel) BetaScalarPrefixes.p33 BetaIrreducible23Book.complete2368
    (by decide +kernel) (by decide +kernel)

theorem row2370 : Scalars.Receipt GateBits.models[3]! 2370 beta1betaModes.m2370.bad :=
  Scalars.receipt (m := GateBits.models[3]!) (r := BetaIrreducible12Modes.m2370) (expanded := BetaIrreducible12Expanded.m2370.bad)
    (ids := BetaPrefixes.p33) (addresses := (wordBlock 6 36 0x89e75c6996cd30b2898e07d65544ce1c61448585d24503c80c2040).toArray)
    (by decide +kernel) (by decide +kernel) BetaScalarPrefixes.p33 BetaIrreducible12Book.complete2370
    (by decide +kernel) (by decide +kernel)

theorem row2378 : Scalars.Receipt GateBits.models[3]! 2378 beta1betaModes.m2378.bad :=
  Scalars.receipt (m := GateBits.models[3]!) (r := BetaIrreducible33Modes.m2378) (expanded := BetaIrreducible33Expanded.m2378.bad)
    (ids := BetaPrefixes.p33) (addresses := (wordBlock 3 6 0x2c688).toArray)
    (by decide +kernel) (by decide +kernel) BetaScalarPrefixes.p33 BetaIrreducible33Book.complete2378
    (by decide +kernel) (by decide +kernel)

def row2380_addresses : Array Nat := (wordBlock 8 60 0x8584838281807f7e7d605f5e5d5c5b5a595857565554535251504f4e4d4c4b4a49484746453f3e3c31302f2e2b2a1a0c0b0a09080706050403020100 ++
      wordBlock 8 60 0x787776706f716e6d6c6362617c7b7a79757473726b6968676665646a43443d3a393b382d2c291817191615141311100f0e120d8e8d8c8b8a89888786 ++
      wordBlock 8 60 0x959493a4a3a2a19291908fa09d9c9b9a999f9e41424035373634333228262527242322211f1e1d1c201bcac9c8c7c6c5c2c1c0bebdcecdcccbc4c3bf ++
      wordBlock 8 27 0xb4b3b2b0afb1bcbbbaaeadb9b8b7b6acabb5989796a9a8aaa7a6a5).toArray

theorem row2380_length : List.length BetaIrreducible25Expanded.m2380.bad = 207 := by decide +kernel

theorem row2380_window0 : Scalars.locatedWindow BetaIrreducible25Expanded.m2380.bad beta1betaModes.m2380.bad row2380_addresses 0 100 = true := by decide +kernel

theorem row2380_window1 : Scalars.locatedWindow BetaIrreducible25Expanded.m2380.bad beta1betaModes.m2380.bad row2380_addresses 100 100 = true := by decide +kernel

theorem row2380_window2 : Scalars.locatedWindow BetaIrreducible25Expanded.m2380.bad beta1betaModes.m2380.bad row2380_addresses 200 7 = true := by decide +kernel

theorem row2380 : Scalars.Receipt GateBits.models[3]! 2380 beta1betaModes.m2380.bad :=
  Scalars.receipt (m := GateBits.models[3]!) (r := BetaIrreducible25Modes.m2380) (expanded := BetaIrreducible25Expanded.m2380.bad)
    (ids := BetaPrefixes.p331) (addresses := row2380_addresses)
    (by decide +kernel) (by decide +kernel) BetaScalarPrefixes.p331 BetaIrreducible25Book.complete2380
    (by decide +kernel) (Scalars.located_of_windows (by have h := (Scalars.locatedWindow_join (Scalars.locatedWindow_join row2380_window0 row2380_window1) row2380_window2); rw [row2380_length]; exact h))

theorem row2382 : Scalars.Receipt GateBits.models[3]! 2382 beta1betaModes.m2382.bad :=
  Scalars.receipt (m := GateBits.models[3]!) (r := BetaIrreducible14Modes.m2382) (expanded := BetaIrreducible14Expanded.m2382.bad)
    (ids := BetaPrefixes.p33) (addresses := (wordBlock 3 6 0x13b08).toArray)
    (by decide +kernel) (by decide +kernel) BetaScalarPrefixes.p33 BetaIrreducible14Book.complete2382
    (by decide +kernel) (by decide +kernel)

theorem row2386 : Scalars.Receipt GateBits.models[3]! 2386 beta1betaModes.m2386.bad :=
  Scalars.receipt (m := GateBits.models[3]!) (r := BetaIrreducible22Modes.m2386) (expanded := BetaIrreducible22Expanded.m2386.bad)
    (ids := BetaPrefixes.p331) (addresses := (wordBlock 5 33 0x19c4a937b9ac587569ca9181d0615eb49c94929060).toArray)
    (by decide +kernel) (by decide +kernel) BetaScalarPrefixes.p331 BetaIrreducible22Book.complete2386
    (by decide +kernel) (by decide +kernel)

def row2388_addresses : Array Nat := (wordBlock 9 60 0x1f8f87a3c1d8e872381b8d86a34198c86230178b85a2c158a85228138984a241188842200f8783a1c0d86832180b8582a14098482210078381a0c058281208038180400 ++
      wordBlock 9 60 0x379b4d66a349a0cc562a148ae55299449e4e2613494482812c924702806291388c32130875ba9d2e873b99cae471b89c2e06db69b2d86ab419acc441188a44219088240 ++
      wordBlock 9 60 0x82c1206fe7ec0a02ff803f1bedc6f375acd467b39966431180ca633097cba5b2c978b85a2c219088243a1506813f9f8f87d3d1e1007b3c9dcea73389d8e872381b8d867 ++
      wordBlock 9 60 0x5dadd74b65cad562b0572bd68ad59ab164ab4b2652a984a25d268c4922d228a4823d1c8d44a9d54a654a9550a44fa813a9e51a71449b50a6808038cc62251085c2a0f06 ++
      wordBlock 9 42 0x22f168ac3e1d0d7dbe9f2f87bbd9eaf479bc5e4f077bb1dced6bb4da4d16531992c5643118ec35fb097cc15eb0178b8).toArray

theorem row2388_length : List.length BetaIrreducible10Expanded.m2388.bad = 282 := by decide +kernel

theorem row2388_window0 : Scalars.locatedWindow BetaIrreducible10Expanded.m2388.bad beta1betaModes.m2388.bad row2388_addresses 0 100 = true := by decide +kernel

theorem row2388_window1 : Scalars.locatedWindow BetaIrreducible10Expanded.m2388.bad beta1betaModes.m2388.bad row2388_addresses 100 100 = true := by decide +kernel

theorem row2388_window2 : Scalars.locatedWindow BetaIrreducible10Expanded.m2388.bad beta1betaModes.m2388.bad row2388_addresses 200 82 = true := by decide +kernel

theorem row2388 : Scalars.Receipt GateBits.models[3]! 2388 beta1betaModes.m2388.bad :=
  Scalars.receipt (m := GateBits.models[3]!) (r := BetaIrreducible10Modes.m2388) (expanded := BetaIrreducible10Expanded.m2388.bad)
    (ids := BetaPrefixes.p331) (addresses := row2388_addresses)
    (by decide +kernel) (by decide +kernel) BetaScalarPrefixes.p331 BetaIrreducible10Book.complete2388
    (by decide +kernel) (Scalars.located_of_windows (by have h := (Scalars.locatedWindow_join (Scalars.locatedWindow_join row2388_window0 row2388_window1) row2388_window2); rw [row2388_length]; exact h))

end Seven.GateSheet.BetaScalarReceipts33
