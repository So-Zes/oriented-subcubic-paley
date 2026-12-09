module

public import Draft.Core.GateRowsData.Compact0Level0Part1
public import Draft.Core.GateRowsData.Compact0Level0Part2
public import Draft.Core.GateRowsData.Compact0Level0Part3
public import Draft.Core.GateRowsData.alpha1betaTransfers0
public import Draft.Core.GateRowsData.alpha1betaTransfers1
public import Draft.Core.GateRowsData.alpha1betaTransfers2
public import Draft.Core.GateTransferReading

@[expose] public section

/-! # Applying the printed transformations to the elementary gate -/

namespace Seven.GateCore.CompactRows

open GateBits GateTable

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem cover1_44 : Covers (packedStencil 1 44).kinds (packedStencil 1 44).rules alpha1betaModes.m44.bad :=
  GateSheet.Transfer.Receipt.covers (i := 0) (j := 1) (u := 375) (v := 44)
    GateSheet.alpha1betaTransfers0.row44 cover0_375

theorem cover1_50 : Covers (packedStencil 1 50).kinds (packedStencil 1 50).rules alpha1betaModes.m50.bad :=
  GateSheet.Transfer.Receipt.covers (i := 0) (j := 1) (u := 453) (v := 50)
    GateSheet.alpha1betaTransfers0.row50 cover0_453

theorem cover1_52 : Covers (packedStencil 1 52).kinds (packedStencil 1 52).rules alpha1betaModes.m52.bad :=
  GateSheet.Transfer.Receipt.covers (i := 0) (j := 1) (u := 447) (v := 52)
    GateSheet.alpha1betaTransfers0.row52 cover0_447

theorem cover1_125 : Covers (packedStencil 1 125).kinds (packedStencil 1 125).rules alpha1betaModes.m125.bad :=
  GateSheet.Transfer.Receipt.covers (i := 0) (j := 1) (u := 376) (v := 125)
    GateSheet.alpha1betaTransfers0.row125 cover0_376

theorem cover1_131 : Covers (packedStencil 1 131).kinds (packedStencil 1 131).rules alpha1betaModes.m131.bad :=
  GateSheet.Transfer.Receipt.covers (i := 0) (j := 1) (u := 454) (v := 131)
    GateSheet.alpha1betaTransfers0.row131 cover0_454

theorem cover1_133 : Covers (packedStencil 1 133).kinds (packedStencil 1 133).rules alpha1betaModes.m133.bad :=
  GateSheet.Transfer.Receipt.covers (i := 0) (j := 1) (u := 448) (v := 133)
    GateSheet.alpha1betaTransfers0.row133 cover0_448

theorem cover1_149 : Covers (packedStencil 1 149).kinds (packedStencil 1 149).rules alpha1betaModes.m149.bad :=
  GateSheet.Transfer.Receipt.covers (i := 0) (j := 1) (u := 400) (v := 149)
    GateSheet.alpha1betaTransfers1.row149 cover0_400

theorem cover1_151 : Covers (packedStencil 1 151).kinds (packedStencil 1 151).rules alpha1betaModes.m151.bad :=
  GateSheet.Transfer.Receipt.covers (i := 0) (j := 1) (u := 394) (v := 151)
    GateSheet.alpha1betaTransfers1.row151 cover0_394

theorem cover1_176 : Covers (packedStencil 1 176).kinds (packedStencil 1 176).rules alpha1betaModes.m176.bad :=
  GateSheet.Transfer.Receipt.covers (i := 0) (j := 1) (u := 347) (v := 176)
    GateSheet.alpha1betaTransfers1.row176 cover0_347

theorem cover1_178 : Covers (packedStencil 1 178).kinds (packedStencil 1 178).rules alpha1betaModes.m178.bad :=
  GateSheet.Transfer.Receipt.covers (i := 0) (j := 1) (u := 341) (v := 178)
    GateSheet.alpha1betaTransfers1.row178 cover0_341

theorem cover1_184 : Covers (packedStencil 1 184).kinds (packedStencil 1 184).rules alpha1betaModes.m184.bad :=
  GateSheet.Transfer.Receipt.covers (i := 0) (j := 1) (u := 419) (v := 184)
    GateSheet.alpha1betaTransfers1.row184 cover0_419

theorem cover1_194 : Covers (packedStencil 1 194).kinds (packedStencil 1 194).rules alpha1betaModes.m194.bad :=
  GateSheet.Transfer.Receipt.covers (i := 0) (j := 1) (u := 293) (v := 194)
    GateSheet.alpha1betaTransfers1.row194 cover0_293

theorem cover1_196 : Covers (packedStencil 1 196).kinds (packedStencil 1 196).rules alpha1betaModes.m196.bad :=
  GateSheet.Transfer.Receipt.covers (i := 0) (j := 1) (u := 287) (v := 196)
    GateSheet.alpha1betaTransfers1.row196 cover0_287

theorem cover1_200 : Covers (packedStencil 1 200).kinds (packedStencil 1 200).rules alpha1betaModes.m200.bad :=
  GateSheet.Transfer.Receipt.covers (i := 0) (j := 1) (u := 371) (v := 200)
    GateSheet.alpha1betaTransfers1.row200 cover0_371

theorem cover1_202 : Covers (packedStencil 1 202).kinds (packedStencil 1 202).rules alpha1betaModes.m202.bad :=
  GateSheet.Transfer.Receipt.covers (i := 0) (j := 1) (u := 365) (v := 202)
    GateSheet.alpha1betaTransfers2.row202 cover0_365

theorem cover1_204 : Covers (packedStencil 1 204).kinds (packedStencil 1 204).rules alpha1betaModes.m204.bad :=
  GateSheet.Transfer.Receipt.covers (i := 0) (j := 1) (u := 359) (v := 204)
    GateSheet.alpha1betaTransfers2.row204 cover0_359

theorem cover1_208 : Covers (packedStencil 1 208).kinds (packedStencil 1 208).rules alpha1betaModes.m208.bad :=
  GateSheet.Transfer.Receipt.covers (i := 0) (j := 1) (u := 443) (v := 208)
    GateSheet.alpha1betaTransfers2.row208 cover0_443

theorem cover1_210 : Covers (packedStencil 1 210).kinds (packedStencil 1 210).rules alpha1betaModes.m210.bad :=
  GateSheet.Transfer.Receipt.covers (i := 0) (j := 1) (u := 437) (v := 210)
    GateSheet.alpha1betaTransfers2.row210 cover0_437

theorem cover1_220 : Covers (packedStencil 1 220).kinds (packedStencil 1 220).rules alpha1betaModes.m220.bad :=
  GateSheet.Transfer.Receipt.covers (i := 0) (j := 1) (u := 311) (v := 220)
    GateSheet.alpha1betaTransfers2.row220 cover0_311

theorem cover1_226 : Covers (packedStencil 1 226).kinds (packedStencil 1 226).rules alpha1betaModes.m226.bad :=
  GateSheet.Transfer.Receipt.covers (i := 0) (j := 1) (u := 389) (v := 226)
    GateSheet.alpha1betaTransfers2.row226 cover0_389

theorem cover1_228 : Covers (packedStencil 1 228).kinds (packedStencil 1 228).rules alpha1betaModes.m228.bad :=
  GateSheet.Transfer.Receipt.covers (i := 0) (j := 1) (u := 383) (v := 228)
    GateSheet.alpha1betaTransfers2.row228 cover0_383

end Seven.GateCore.CompactRows
