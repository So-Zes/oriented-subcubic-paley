module

public import Draft.Core.GateRowsData.alpha1betaRevTransportLevel1Read1
public import Draft.Core.GateRowsData.alpha1betaRevTransportLevel1Read2
public import Draft.Core.GateRowsData.alpha1betaRevTransportLevel1Read3
public import Draft.Core.GateRowsData.alpha1betaRevTransportLevel1Read4
public import Draft.Core.GateRowsData.beta1betaTransfers20
public import Draft.Core.GateRowsData.beta1betaTransfers21
public import Draft.Core.GateRowsData.beta1betaTransfers22
public import Draft.Core.GateRowsData.beta1betaTransfers23
public import Draft.Core.GateRowsData.beta1betaTransfers24
public import Draft.Core.GateRowsData.beta1betaTransfers25
public import Draft.Core.GateRowsData.beta1betaTransfers26
public import Draft.Core.GateRowsData.beta1betaTransfers27
public import Draft.Core.GateRowsData.beta1betaTransfers28
public import Draft.Core.GateRowsData.beta1betaTransfers29
public import Draft.Core.GateRowsData.beta1betaTransfers30
public import Draft.Core.GateRowsData.beta1betaTransfers31
public import Draft.Core.GateRowsData.beta1betaTransfers32
public import Draft.Core.GateRowsData.beta1betaTransfers33
public import Draft.Core.GateRowsData.beta1betaTransfers34
public import Draft.Core.GateRowsData.beta1betaTransfers35
public import Draft.Core.GateRowsData.beta1betaTransfers36
public import Draft.Core.GateRowsData.beta1betaTransfers37
public import Draft.Core.GateRowsData.beta1betaTransfers38
public import Draft.Core.GateRowsData.beta1betaTransfers39
public import Draft.Core.GateRowsData.beta1betaTransfers40
public import Draft.Core.GateRowsData.beta1betaTransfers41
public import Draft.Core.GateRowsData.beta1betaTransfers42
public import Draft.Core.GateRowsData.beta1betaTransfers43
public import Draft.Core.GateTransferReading

@[expose] public section

/-! # Applying the printed transformations to the elementary gate -/

namespace Seven.GateCore.CompactRows

open GateBits GateTable

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem cover3_384 : Covers (packedStencil 3 384).kinds (packedStencil 3 384).rules beta1betaModes.m384.bad :=
  GateSheet.Transfer.Receipt.covers_from_opposite (j := 3) (u := 1125) (v := 384)
    GateSheet.beta1betaTransfers20.row384 cover10_1125

theorem cover3_388 : Covers (packedStencil 3 388).kinds (packedStencil 3 388).rules beta1betaModes.m388.bad :=
  GateSheet.Transfer.Receipt.covers_from_opposite (j := 3) (u := 1075) (v := 388)
    GateSheet.beta1betaTransfers21.row388 cover10_1075

theorem cover3_390 : Covers (packedStencil 3 390).kinds (packedStencil 3 390).rules beta1betaModes.m390.bad :=
  GateSheet.Transfer.Receipt.covers_from_opposite (j := 3) (u := 1099) (v := 390)
    GateSheet.beta1betaTransfers22.row390 cover10_1099

theorem cover3_416 : Covers (packedStencil 3 416).kinds (packedStencil 3 416).rules beta1betaModes.m416.bad :=
  GateSheet.Transfer.Receipt.covers_from_opposite (j := 3) (u := 1789) (v := 416)
    GateSheet.beta1betaTransfers23.row416 cover10_1789

theorem cover3_418 : Covers (packedStencil 3 418).kinds (packedStencil 3 418).rules beta1betaModes.m418.bad :=
  GateSheet.Transfer.Receipt.covers_from_opposite (j := 3) (u := 1813) (v := 418)
    GateSheet.beta1betaTransfers24.row418 cover10_1813

theorem cover3_420 : Covers (packedStencil 3 420).kinds (packedStencil 3 420).rules beta1betaModes.m420.bad :=
  GateSheet.Transfer.Receipt.covers_from_opposite (j := 3) (u := 1837) (v := 420)
    GateSheet.beta1betaTransfers25.row420 cover10_1837

theorem cover3_424 : Covers (packedStencil 3 424).kinds (packedStencil 3 424).rules beta1betaModes.m424.bad :=
  GateSheet.Transfer.Receipt.covers_from_opposite (j := 3) (u := 1787) (v := 424)
    GateSheet.beta1betaTransfers25.row424 cover10_1787

theorem cover3_426 : Covers (packedStencil 3 426).kinds (packedStencil 3 426).rules beta1betaModes.m426.bad :=
  GateSheet.Transfer.Receipt.covers_from_opposite (j := 3) (u := 1811) (v := 426)
    GateSheet.beta1betaTransfers26.row426 cover10_1811

theorem cover3_434 : Covers (packedStencil 3 434).kinds (packedStencil 3 434).rules beta1betaModes.m434.bad :=
  GateSheet.Transfer.Receipt.covers_from_opposite (j := 3) (u := 1797) (v := 434)
    GateSheet.beta1betaTransfers27.row434 cover10_1797

theorem cover3_436 : Covers (packedStencil 3 436).kinds (packedStencil 3 436).rules beta1betaModes.m436.bad :=
  GateSheet.Transfer.Receipt.covers_from_opposite (j := 3) (u := 1821) (v := 436)
    GateSheet.beta1betaTransfers28.row436 cover10_1821

theorem cover3_438 : Covers (packedStencil 3 438).kinds (packedStencil 3 438).rules beta1betaModes.m438.bad :=
  GateSheet.Transfer.Receipt.covers_from_opposite (j := 3) (u := 1845) (v := 438)
    GateSheet.beta1betaTransfers29.row438 cover10_1845

theorem cover3_442 : Covers (packedStencil 3 442).kinds (packedStencil 3 442).rules beta1betaModes.m442.bad :=
  GateSheet.Transfer.Receipt.covers_from_opposite (j := 3) (u := 1795) (v := 442)
    GateSheet.beta1betaTransfers30.row442 cover10_1795

theorem cover3_444 : Covers (packedStencil 3 444).kinds (packedStencil 3 444).rules beta1betaModes.m444.bad :=
  GateSheet.Transfer.Receipt.covers_from_opposite (j := 3) (u := 1819) (v := 444)
    GateSheet.beta1betaTransfers31.row444 cover10_1819

theorem cover3_460 : Covers (packedStencil 3 460).kinds (packedStencil 3 460).rules beta1betaModes.m460.bad :=
  GateSheet.Transfer.Receipt.covers_from_opposite (j := 3) (u := 1803) (v := 460)
    GateSheet.beta1betaTransfers32.row460 cover10_1803

theorem cover3_462 : Covers (packedStencil 3 462).kinds (packedStencil 3 462).rules beta1betaModes.m462.bad :=
  GateSheet.Transfer.Receipt.covers_from_opposite (j := 3) (u := 1827) (v := 462)
    GateSheet.beta1betaTransfers32.row462 cover10_1827

theorem cover3_500 : Covers (packedStencil 3 500).kinds (packedStencil 3 500).rules beta1betaModes.m500.bad :=
  GateSheet.Transfer.Receipt.covers_from_opposite (j := 3) (u := 601) (v := 500)
    GateSheet.beta1betaTransfers32.row500 cover10_601

theorem cover3_502 : Covers (packedStencil 3 502).kinds (packedStencil 3 502).rules beta1betaModes.m502.bad :=
  GateSheet.Transfer.Receipt.covers_from_opposite (j := 3) (u := 625) (v := 502)
    GateSheet.beta1betaTransfers32.row502 cover10_625

theorem cover3_508 : Covers (packedStencil 3 508).kinds (packedStencil 3 508).rules beta1betaModes.m508.bad :=
  GateSheet.Transfer.Receipt.covers_from_opposite (j := 3) (u := 599) (v := 508)
    GateSheet.beta1betaTransfers33.row508 cover10_599

theorem cover3_518 : Covers (packedStencil 3 518).kinds (packedStencil 3 518).rules beta1betaModes.m518.bad :=
  GateSheet.Transfer.Receipt.covers_from_opposite (j := 3) (u := 609) (v := 518)
    GateSheet.beta1betaTransfers33.row518 cover10_609

theorem cover3_520 : Covers (packedStencil 3 520).kinds (packedStencil 3 520).rules beta1betaModes.m520.bad :=
  GateSheet.Transfer.Receipt.covers_from_opposite (j := 3) (u := 633) (v := 520)
    GateSheet.beta1betaTransfers33.row520 cover10_633

theorem cover3_524 : Covers (packedStencil 3 524).kinds (packedStencil 3 524).rules beta1betaModes.m524.bad :=
  GateSheet.Transfer.Receipt.covers_from_opposite (j := 3) (u := 583) (v := 524)
    GateSheet.beta1betaTransfers33.row524 cover10_583

theorem cover3_526 : Covers (packedStencil 3 526).kinds (packedStencil 3 526).rules beta1betaModes.m526.bad :=
  GateSheet.Transfer.Receipt.covers_from_opposite (j := 3) (u := 607) (v := 526)
    GateSheet.beta1betaTransfers33.row526 cover10_607

theorem cover3_528 : Covers (packedStencil 3 528).kinds (packedStencil 3 528).rules beta1betaModes.m528.bad :=
  GateSheet.Transfer.Receipt.covers_from_opposite (j := 3) (u := 631) (v := 528)
    GateSheet.beta1betaTransfers33.row528 cover10_631

theorem cover3_532 : Covers (packedStencil 3 532).kinds (packedStencil 3 532).rules beta1betaModes.m532.bad :=
  GateSheet.Transfer.Receipt.covers_from_opposite (j := 3) (u := 581) (v := 532)
    GateSheet.beta1betaTransfers33.row532 cover10_581

theorem cover3_534 : Covers (packedStencil 3 534).kinds (packedStencil 3 534).rules beta1betaModes.m534.bad :=
  GateSheet.Transfer.Receipt.covers_from_opposite (j := 3) (u := 605) (v := 534)
    GateSheet.beta1betaTransfers34.row534 cover10_605

theorem cover3_544 : Covers (packedStencil 3 544).kinds (packedStencil 3 544).rules beta1betaModes.m544.bad :=
  GateSheet.Transfer.Receipt.covers_from_opposite (j := 3) (u := 615) (v := 544)
    GateSheet.beta1betaTransfers34.row544 cover10_615

theorem cover3_550 : Covers (packedStencil 3 550).kinds (packedStencil 3 550).rules beta1betaModes.m550.bad :=
  GateSheet.Transfer.Receipt.covers_from_opposite (j := 3) (u := 589) (v := 550)
    GateSheet.beta1betaTransfers34.row550 cover10_589

theorem cover3_552 : Covers (packedStencil 3 552).kinds (packedStencil 3 552).rules beta1betaModes.m552.bad :=
  GateSheet.Transfer.Receipt.covers_from_opposite (j := 3) (u := 613) (v := 552)
    GateSheet.beta1betaTransfers34.row552 cover10_613

theorem cover3_578 : Covers (packedStencil 3 578).kinds (packedStencil 3 578).rules beta1betaModes.m578.bad :=
  GateSheet.Transfer.Receipt.covers_from_opposite (j := 3) (u := 1303) (v := 578)
    GateSheet.beta1betaTransfers34.row578 cover10_1303

theorem cover3_580 : Covers (packedStencil 3 580).kinds (packedStencil 3 580).rules beta1betaModes.m580.bad :=
  GateSheet.Transfer.Receipt.covers_from_opposite (j := 3) (u := 1327) (v := 580)
    GateSheet.beta1betaTransfers35.row580 cover10_1327

theorem cover3_582 : Covers (packedStencil 3 582).kinds (packedStencil 3 582).rules beta1betaModes.m582.bad :=
  GateSheet.Transfer.Receipt.covers_from_opposite (j := 3) (u := 1351) (v := 582)
    GateSheet.beta1betaTransfers36.row582 cover10_1351

theorem cover3_586 : Covers (packedStencil 3 586).kinds (packedStencil 3 586).rules beta1betaModes.m586.bad :=
  GateSheet.Transfer.Receipt.covers_from_opposite (j := 3) (u := 1301) (v := 586)
    GateSheet.beta1betaTransfers36.row586 cover10_1301

theorem cover3_588 : Covers (packedStencil 3 588).kinds (packedStencil 3 588).rules beta1betaModes.m588.bad :=
  GateSheet.Transfer.Receipt.covers_from_opposite (j := 3) (u := 1325) (v := 588)
    GateSheet.beta1betaTransfers37.row588 cover10_1325

theorem cover3_596 : Covers (packedStencil 3 596).kinds (packedStencil 3 596).rules beta1betaModes.m596.bad :=
  GateSheet.Transfer.Receipt.covers_from_opposite (j := 3) (u := 1311) (v := 596)
    GateSheet.beta1betaTransfers38.row596 cover10_1311

theorem cover3_598 : Covers (packedStencil 3 598).kinds (packedStencil 3 598).rules beta1betaModes.m598.bad :=
  GateSheet.Transfer.Receipt.covers_from_opposite (j := 3) (u := 1335) (v := 598)
    GateSheet.beta1betaTransfers39.row598 cover10_1335

theorem cover3_600 : Covers (packedStencil 3 600).kinds (packedStencil 3 600).rules beta1betaModes.m600.bad :=
  GateSheet.Transfer.Receipt.covers_from_opposite (j := 3) (u := 1359) (v := 600)
    GateSheet.beta1betaTransfers40.row600 cover10_1359

theorem cover3_604 : Covers (packedStencil 3 604).kinds (packedStencil 3 604).rules beta1betaModes.m604.bad :=
  GateSheet.Transfer.Receipt.covers_from_opposite (j := 3) (u := 1309) (v := 604)
    GateSheet.beta1betaTransfers41.row604 cover10_1309

theorem cover3_606 : Covers (packedStencil 3 606).kinds (packedStencil 3 606).rules beta1betaModes.m606.bad :=
  GateSheet.Transfer.Receipt.covers_from_opposite (j := 3) (u := 1333) (v := 606)
    GateSheet.beta1betaTransfers42.row606 cover10_1333

theorem cover3_622 : Covers (packedStencil 3 622).kinds (packedStencil 3 622).rules beta1betaModes.m622.bad :=
  GateSheet.Transfer.Receipt.covers_from_opposite (j := 3) (u := 1317) (v := 622)
    GateSheet.beta1betaTransfers43.row622 cover10_1317

theorem cover3_624 : Covers (packedStencil 3 624).kinds (packedStencil 3 624).rules beta1betaModes.m624.bad :=
  GateSheet.Transfer.Receipt.covers_from_opposite (j := 3) (u := 1341) (v := 624)
    GateSheet.beta1betaTransfers43.row624 cover10_1341

end Seven.GateCore.CompactRows
