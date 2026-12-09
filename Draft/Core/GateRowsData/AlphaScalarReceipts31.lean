module

public import Draft.Core.GateRowsData.ScalarOrbit1x1811Join
public import Draft.Core.GateRowsData.AlphaIrreducible17Book
public import Draft.Core.GateRowsData.AlphaIrreducible17Expanded
public import Draft.Core.GateRowsData.AlphaScalarPrefixes
public import Draft.Core.GateRowsData.alpha1betaModesPart1
public import Draft.Core.GateRowsData.alpha1betaModesPart6
public import Draft.Core.GateScalarReceipt
public import Draft.Core.GateScalarWindows

@[expose] public section

/-! # Numerical least-prefix receipts for the alpha model -/

namespace Seven.GateSheet.AlphaScalarReceipts31

open GateBits Scalars

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def row1803_addresses : Array Nat := (wordBlock 9 60 0x2d968803f1f0f4783b1d0e47030178b85a2c158a85228138984a241188842200f8783a1c0d86832180b8582a14098482210078381a0c058281208038180a04018080200 ++
      wordBlock 9 60 0x65b2992c863b193e9e4ea71369a4ca612e964aa510a8441a0902803f9f8fa7c3d9e8f2783b9d8ea74399c8e270379b8da6c359a8d26833998ca6431988c2602f978ba5c ++
      wordBlock 9 60 0xa9d4aa350a7d3a9b4ca5d2a9348a3d1a8b44a1d0a83409fcfa0b0481c0a03007fbf9fafc7dbe9f2f87bbd9eaf46fb79badc6db69b2d86bb59aad469b49a2d067b399acc ++
      wordBlock 9 60 0x50201a0b0481c0c04028000202018984822138944621100a4501f0f0743980bfdfafb7cbddeaf378bbddaeb74b9dcae370b7dbadb6cb5daad368b3d9acb64b1d8aab54 ++
      wordBlock 9 60 0x31184c05d2e17cbc5b2d1dcec753a1cce471381bcdc6d361acd467331a4d06532160b2572b154a853289486e361a8d0663218848261a0c05836190b854280e07840220c ++
      wordBlock 9 60 0x994c6612f974b658f278bcde0ec76bbddce773391caeb74ba9d0e271b85c0c9643198eca65b0d84c1602fd7cbd5e2ed74c562225108743241228e47a4d248b452311a63 ++
      wordBlock 9 60 0xddef373bae4f2b8fc8e2f1b87c4dbee365b1db6d769b3d7ec35dacd6d7ebd60b0d76b95bad562b356abd02833f9f5229346a3d168942a1cf27b3b9d4e26d349ccde6b33 ++
      wordBlock 9 60 0x2612c94492411c8c452210c844102810140d04830100b0381806020080048271189844251088050290e0743c1f0c06c2e1a0b0642a140904c1c0f0804781bfe0f0b7bbe ++
      wordBlock 9 60 0x5cae16ab45bad966b258ac15caf56ab156aa53a994aa454aa146a250284da6c359a8d26833998ca6431988c2602e970be5e2d968ee763a9d0e270399c8de6e281389e4d ++
      wordBlock 9 60 0xc1e130581a25168543a0d027d3fa45268f468ec7a371c944ae4f2a934a64b2491c8a43208fc6a2f198c45a2b1489c4a170a884461d0d87c3211098341d8cc765b2990c9 ++
      wordBlock 9 39 0x68343a3d167f3d9dce66f35aad5ea353a6d3e934b98cce5b2f95ca64f2590c8e3f1d8dc662f0f88c56270d85).toArray

theorem row1803_length : List.length AlphaIrreducible17Expanded.m1803.bad = 639 := by decide +kernel

theorem row1803_window0 : Scalars.locatedWindow AlphaIrreducible17Expanded.m1803.bad alpha1betaModes.m1803.bad row1803_addresses 0 100 = true := by decide +kernel

theorem row1803_window1 : Scalars.locatedWindow AlphaIrreducible17Expanded.m1803.bad alpha1betaModes.m1803.bad row1803_addresses 100 100 = true := by decide +kernel

theorem row1803_window2 : Scalars.locatedWindow AlphaIrreducible17Expanded.m1803.bad alpha1betaModes.m1803.bad row1803_addresses 200 87 = true := by decide +kernel

theorem row1803_window3 : Scalars.locatedWindow AlphaIrreducible17Expanded.m1803.bad alpha1betaModes.m1803.bad row1803_addresses 287 70 = true := by decide +kernel

theorem row1803_window4 : Scalars.locatedWindow AlphaIrreducible17Expanded.m1803.bad alpha1betaModes.m1803.bad row1803_addresses 357 59 = true := by decide +kernel

theorem row1803_window5 : Scalars.locatedWindow AlphaIrreducible17Expanded.m1803.bad alpha1betaModes.m1803.bad row1803_addresses 416 53 = true := by decide +kernel

theorem row1803_window6 : Scalars.locatedWindow AlphaIrreducible17Expanded.m1803.bad alpha1betaModes.m1803.bad row1803_addresses 469 48 = true := by decide +kernel

theorem row1803_window7 : Scalars.locatedWindow AlphaIrreducible17Expanded.m1803.bad alpha1betaModes.m1803.bad row1803_addresses 517 44 = true := by decide +kernel

theorem row1803_window8 : Scalars.locatedWindow AlphaIrreducible17Expanded.m1803.bad alpha1betaModes.m1803.bad row1803_addresses 561 41 = true := by decide +kernel

theorem row1803_window9 : Scalars.locatedWindow AlphaIrreducible17Expanded.m1803.bad alpha1betaModes.m1803.bad row1803_addresses 602 37 = true := by decide +kernel

theorem row1803 : Scalars.Receipt GateBits.models[1]! 1803 alpha1betaModes.m1803.bad :=
  Scalars.receipt (m := GateBits.models[1]!) (r := AlphaIrreducible17Modes.m1803) (expanded := AlphaIrreducible17Expanded.m1803.bad)
    (ids := AlphaPrefixes.p31) (addresses := row1803_addresses)
    (by decide +kernel) (by decide +kernel) AlphaScalarPrefixes.p31 AlphaIrreducible17Book.complete1803
    (by decide +kernel) (Scalars.located_of_windows (by have h := (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join row1803_window0 row1803_window1) row1803_window2) row1803_window3) row1803_window4) row1803_window5) row1803_window6) row1803_window7) row1803_window8) row1803_window9); rw [row1803_length]; exact h))

theorem row1811 : Scalars.Receipt GateBits.models[1]! 1811 alpha1betaModes.m1811.bad :=
  ScalarOrbit1x1811.receipt (ids := AlphaPrefixes.p32)
    AlphaScalarPrefixes.p32 AlphaIrreducible17Book.complete1811

end Seven.GateSheet.AlphaScalarReceipts31
