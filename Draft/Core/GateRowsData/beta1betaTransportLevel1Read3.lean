module

public import Draft.Core.GateRowsData.AlphaScalarReading1
public import Draft.Core.GateRowsData.AlphaScalarReading2
public import Draft.Core.GateRowsData.BetaScalarReading0
public import Draft.Core.GateRowsData.BetaScalarReading1
public import Draft.Core.GateRowsData.BetaScalarReading2
public import Draft.Core.GateRowsData.BetaScalarReading3
public import Draft.Core.GateRowsData.beta1betaTransfers131
public import Draft.Core.GateRowsData.beta1betaTransfers132
public import Draft.Core.GateRowsData.beta1betaTransfers133
public import Draft.Core.GateRowsData.beta1betaTransfers134
public import Draft.Core.GateRowsData.beta1betaTransfers135
public import Draft.Core.GateRowsData.beta1betaTransfers136
public import Draft.Core.GateRowsData.beta1betaTransfers137
public import Draft.Core.GateRowsData.beta1betaTransfers138
public import Draft.Core.GateRowsData.beta1betaTransfers139
public import Draft.Core.GateRowsData.beta1betaTransfers140
public import Draft.Core.GateRowsData.beta1betaTransfers141
public import Draft.Core.GateRowsData.beta1betaTransfers142
public import Draft.Core.GateRowsData.beta1betaTransfers143
public import Draft.Core.GateRowsData.beta1betaTransfers144
public import Draft.Core.GateRowsData.beta1betaTransfers145
public import Draft.Core.GateRowsData.beta1betaTransfers146
public import Draft.Core.GateRowsData.beta1betaTransfers147
public import Draft.Core.GateRowsData.beta1betaTransfers148
public import Draft.Core.GateRowsData.beta1betaTransfers149
public import Draft.Core.GateRowsData.beta1betaTransfers150
public import Draft.Core.GateRowsData.beta1betaTransfers151
public import Draft.Core.GateRowsData.beta1betaTransfers152
public import Draft.Core.GateRowsData.beta1betaTransfers153
public import Draft.Core.GateRowsData.beta1betaTransfers154
public import Draft.Core.GateRowsData.beta1betaTransfers155
public import Draft.Core.GateRowsData.beta1betaTransfers156
public import Draft.Core.GateRowsData.beta1betaTransfers157
public import Draft.Core.GateTransferReading

@[expose] public section

/-! # Applying the printed transformations to the elementary gate -/

namespace Seven.GateCore.CompactRows

open GateBits GateTable

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem cover3_3708 : Covers (packedStencil 3 3708).kinds (packedStencil 3 3708).rules beta1betaModes.m3708.bad :=
  GateSheet.Transfer.Receipt.covers (i := 1) (j := 3) (u := 1303) (v := 3708)
    GateSheet.beta1betaTransfers131.row3708 cover1_1303

theorem cover3_3728 : Covers (packedStencil 3 3728).kinds (packedStencil 3 3728).rules beta1betaModes.m3728.bad :=
  GateSheet.Transfer.Receipt.covers (i := 3) (j := 3) (u := 2808) (v := 3728)
    GateSheet.beta1betaTransfers132.row3728 cover3_2808

theorem cover3_3730 : Covers (packedStencil 3 3730).kinds (packedStencil 3 3730).rules beta1betaModes.m3730.bad :=
  GateSheet.Transfer.Receipt.covers (i := 3) (j := 3) (u := 2784) (v := 3730)
    GateSheet.beta1betaTransfers133.row3730 cover3_2784

theorem cover3_3732 : Covers (packedStencil 3 3732).kinds (packedStencil 3 3732).rules beta1betaModes.m3732.bad :=
  GateSheet.Transfer.Receipt.covers (i := 3) (j := 3) (u := 2760) (v := 3732)
    GateSheet.beta1betaTransfers134.row3732 cover3_2760

theorem cover3_3736 : Covers (packedStencil 3 3736).kinds (packedStencil 3 3736).rules beta1betaModes.m3736.bad :=
  GateSheet.Transfer.Receipt.covers (i := 3) (j := 3) (u := 2790) (v := 3736)
    GateSheet.beta1betaTransfers135.row3736 cover3_2790

theorem cover3_3738 : Covers (packedStencil 3 3738).kinds (packedStencil 3 3738).rules beta1betaModes.m3738.bad :=
  GateSheet.Transfer.Receipt.covers (i := 3) (j := 3) (u := 2766) (v := 3738)
    GateSheet.beta1betaTransfers136.row3738 cover3_2766

theorem cover3_3744 : Covers (packedStencil 3 3744).kinds (packedStencil 3 3744).rules beta1betaModes.m3744.bad :=
  GateSheet.Transfer.Receipt.covers (i := 3) (j := 3) (u := 2772) (v := 3744)
    GateSheet.beta1betaTransfers137.row3744 cover3_2772

theorem cover3_3754 : Covers (packedStencil 3 3754).kinds (packedStencil 3 3754).rules beta1betaModes.m3754.bad :=
  GateSheet.Transfer.Receipt.covers (i := 3) (j := 3) (u := 2782) (v := 3754)
    GateSheet.beta1betaTransfers138.row3754 cover3_2782

theorem cover3_3756 : Covers (packedStencil 3 3756).kinds (packedStencil 3 3756).rules beta1betaModes.m3756.bad :=
  GateSheet.Transfer.Receipt.covers (i := 3) (j := 3) (u := 2758) (v := 3756)
    GateSheet.beta1betaTransfers139.row3756 cover3_2758

theorem cover3_3762 : Covers (packedStencil 3 3762).kinds (packedStencil 3 3762).rules beta1betaModes.m3762.bad :=
  GateSheet.Transfer.Receipt.covers (i := 3) (j := 3) (u := 2764) (v := 3762)
    GateSheet.beta1betaTransfers139.row3762 cover3_2764

theorem cover3_3780 : Covers (packedStencil 3 3780).kinds (packedStencil 3 3780).rules beta1betaModes.m3780.bad :=
  GateSheet.Transfer.Receipt.covers (i := 3) (j := 3) (u := 2756) (v := 3780)
    GateSheet.beta1betaTransfers139.row3780 cover3_2756

theorem cover3_3890 : Covers (packedStencil 3 3890).kinds (packedStencil 3 3890).rules beta1betaModes.m3890.bad :=
  GateSheet.Transfer.Receipt.covers (i := 3) (j := 3) (u := 1350) (v := 3890)
    GateSheet.beta1betaTransfers139.row3890 cover3_1350

theorem cover3_3892 : Covers (packedStencil 3 3892).kinds (packedStencil 3 3892).rules beta1betaModes.m3892.bad :=
  GateSheet.Transfer.Receipt.covers (i := 3) (j := 3) (u := 1326) (v := 3892)
    GateSheet.beta1betaTransfers140.row3892 cover3_1326

theorem cover3_3894 : Covers (packedStencil 3 3894).kinds (packedStencil 3 3894).rules beta1betaModes.m3894.bad :=
  GateSheet.Transfer.Receipt.covers (i := 3) (j := 3) (u := 1302) (v := 3894)
    GateSheet.beta1betaTransfers141.row3894 cover3_1302

theorem cover3_3898 : Covers (packedStencil 3 3898).kinds (packedStencil 3 3898).rules beta1betaModes.m3898.bad :=
  GateSheet.Transfer.Receipt.covers (i := 3) (j := 3) (u := 1332) (v := 3898)
    GateSheet.beta1betaTransfers142.row3898 cover3_1332

theorem cover3_3900 : Covers (packedStencil 3 3900).kinds (packedStencil 3 3900).rules beta1betaModes.m3900.bad :=
  GateSheet.Transfer.Receipt.covers (i := 3) (j := 3) (u := 1308) (v := 3900)
    GateSheet.beta1betaTransfers143.row3900 cover3_1308

theorem cover3_3906 : Covers (packedStencil 3 3906).kinds (packedStencil 3 3906).rules beta1betaModes.m3906.bad :=
  GateSheet.Transfer.Receipt.covers (i := 3) (j := 3) (u := 1314) (v := 3906)
    GateSheet.beta1betaTransfers144.row3906 cover3_1314

theorem cover3_3916 : Covers (packedStencil 3 3916).kinds (packedStencil 3 3916).rules beta1betaModes.m3916.bad :=
  GateSheet.Transfer.Receipt.covers (i := 3) (j := 3) (u := 1324) (v := 3916)
    GateSheet.beta1betaTransfers145.row3916 cover3_1324

theorem cover3_3918 : Covers (packedStencil 3 3918).kinds (packedStencil 3 3918).rules beta1betaModes.m3918.bad :=
  GateSheet.Transfer.Receipt.covers (i := 3) (j := 3) (u := 1300) (v := 3918)
    GateSheet.beta1betaTransfers146.row3918 cover3_1300

theorem cover3_3924 : Covers (packedStencil 3 3924).kinds (packedStencil 3 3924).rules beta1betaModes.m3924.bad :=
  GateSheet.Transfer.Receipt.covers (i := 3) (j := 3) (u := 1306) (v := 3924)
    GateSheet.beta1betaTransfers146.row3924 cover3_1306

theorem cover3_3942 : Covers (packedStencil 3 3942).kinds (packedStencil 3 3942).rules beta1betaModes.m3942.bad :=
  GateSheet.Transfer.Receipt.covers (i := 3) (j := 3) (u := 1298) (v := 3942)
    GateSheet.beta1betaTransfers147.row3942 cover3_1298

theorem cover3_3970 : Covers (packedStencil 3 3970).kinds (packedStencil 3 3970).rules beta1betaModes.m3970.bad :=
  GateSheet.Transfer.Receipt.covers (i := 3) (j := 3) (u := 3510) (v := 3970)
    GateSheet.beta1betaTransfers148.row3970 cover3_3510

theorem cover3_3972 : Covers (packedStencil 3 3972).kinds (packedStencil 3 3972).rules beta1betaModes.m3972.bad :=
  GateSheet.Transfer.Receipt.covers (i := 3) (j := 3) (u := 3486) (v := 3972)
    GateSheet.beta1betaTransfers149.row3972 cover3_3486

theorem cover3_3978 : Covers (packedStencil 3 3978).kinds (packedStencil 3 3978).rules beta1betaModes.m3978.bad :=
  GateSheet.Transfer.Receipt.covers (i := 3) (j := 3) (u := 3492) (v := 3978)
    GateSheet.beta1betaTransfers150.row3978 cover3_3492

theorem cover3_3996 : Covers (packedStencil 3 3996).kinds (packedStencil 3 3996).rules beta1betaModes.m3996.bad :=
  GateSheet.Transfer.Receipt.covers (i := 3) (j := 3) (u := 3484) (v := 3996)
    GateSheet.beta1betaTransfers151.row3996 cover3_3484

theorem cover3_4132 : Covers (packedStencil 3 4132).kinds (packedStencil 3 4132).rules beta1betaModes.m4132.bad :=
  GateSheet.Transfer.Receipt.covers (i := 3) (j := 3) (u := 2052) (v := 4132)
    GateSheet.beta1betaTransfers152.row4132 cover3_2052

theorem cover3_4134 : Covers (packedStencil 3 4134).kinds (packedStencil 3 4134).rules beta1betaModes.m4134.bad :=
  GateSheet.Transfer.Receipt.covers (i := 3) (j := 3) (u := 2028) (v := 4134)
    GateSheet.beta1betaTransfers152.row4134 cover3_2028

theorem cover3_4140 : Covers (packedStencil 3 4140).kinds (packedStencil 3 4140).rules beta1betaModes.m4140.bad :=
  GateSheet.Transfer.Receipt.covers (i := 3) (j := 3) (u := 2034) (v := 4140)
    GateSheet.beta1betaTransfers152.row4140 cover3_2034

theorem cover3_4158 : Covers (packedStencil 3 4158).kinds (packedStencil 3 4158).rules beta1betaModes.m4158.bad :=
  GateSheet.Transfer.Receipt.covers (i := 3) (j := 3) (u := 2026) (v := 4158)
    GateSheet.beta1betaTransfers152.row4158 cover3_2026

theorem cover3_4388 : Covers (packedStencil 3 4388).kinds (packedStencil 3 4388).rules beta1betaModes.m4388.bad :=
  GateSheet.Transfer.Receipt.covers (i := 1) (j := 3) (u := 1585) (v := 4388)
    GateSheet.beta1betaTransfers152.row4388 cover1_1585

theorem cover3_4390 : Covers (packedStencil 3 4390).kinds (packedStencil 3 4390).rules beta1betaModes.m4390.bad :=
  GateSheet.Transfer.Receipt.covers (i := 1) (j := 3) (u := 1603) (v := 4390)
    GateSheet.beta1betaTransfers152.row4390 cover1_1603

theorem cover3_4396 : Covers (packedStencil 3 4396).kinds (packedStencil 3 4396).rules beta1betaModes.m4396.bad :=
  GateSheet.Transfer.Receipt.covers (i := 1) (j := 3) (u := 1577) (v := 4396)
    GateSheet.beta1betaTransfers153.row4396 cover1_1577

theorem cover3_4406 : Covers (packedStencil 3 4406).kinds (packedStencil 3 4406).rules beta1betaModes.m4406.bad :=
  GateSheet.Transfer.Receipt.covers (i := 1) (j := 3) (u := 1587) (v := 4406)
    GateSheet.beta1betaTransfers153.row4406 cover1_1587

theorem cover3_4408 : Covers (packedStencil 3 4408).kinds (packedStencil 3 4408).rules beta1betaModes.m4408.bad :=
  GateSheet.Transfer.Receipt.covers (i := 1) (j := 3) (u := 1605) (v := 4408)
    GateSheet.beta1betaTransfers153.row4408 cover1_1605

theorem cover3_4412 : Covers (packedStencil 3 4412).kinds (packedStencil 3 4412).rules beta1betaModes.m4412.bad :=
  GateSheet.Transfer.Receipt.covers (i := 1) (j := 3) (u := 1561) (v := 4412)
    GateSheet.beta1betaTransfers153.row4412 cover1_1561

theorem cover3_4414 : Covers (packedStencil 3 4414).kinds (packedStencil 3 4414).rules beta1betaModes.m4414.bad :=
  GateSheet.Transfer.Receipt.covers (i := 1) (j := 3) (u := 1579) (v := 4414)
    GateSheet.beta1betaTransfers153.row4414 cover1_1579

theorem cover3_4416 : Covers (packedStencil 3 4416).kinds (packedStencil 3 4416).rules beta1betaModes.m4416.bad :=
  GateSheet.Transfer.Receipt.covers (i := 1) (j := 3) (u := 1597) (v := 4416)
    GateSheet.beta1betaTransfers153.row4416 cover1_1597

theorem cover3_4420 : Covers (packedStencil 3 4420).kinds (packedStencil 3 4420).rules beta1betaModes.m4420.bad :=
  GateSheet.Transfer.Receipt.covers (i := 1) (j := 3) (u := 1553) (v := 4420)
    GateSheet.beta1betaTransfers153.row4420 cover1_1553

theorem cover3_4422 : Covers (packedStencil 3 4422).kinds (packedStencil 3 4422).rules beta1betaModes.m4422.bad :=
  GateSheet.Transfer.Receipt.covers (i := 1) (j := 3) (u := 1571) (v := 4422)
    GateSheet.beta1betaTransfers153.row4422 cover1_1571

theorem cover3_4432 : Covers (packedStencil 3 4432).kinds (packedStencil 3 4432).rules beta1betaModes.m4432.bad :=
  GateSheet.Transfer.Receipt.covers (i := 1) (j := 3) (u := 1581) (v := 4432)
    GateSheet.beta1betaTransfers153.row4432 cover1_1581

theorem cover3_4438 : Covers (packedStencil 3 4438).kinds (packedStencil 3 4438).rules beta1betaModes.m4438.bad :=
  GateSheet.Transfer.Receipt.covers (i := 1) (j := 3) (u := 1555) (v := 4438)
    GateSheet.beta1betaTransfers154.row4438 cover1_1555

theorem cover3_4440 : Covers (packedStencil 3 4440).kinds (packedStencil 3 4440).rules beta1betaModes.m4440.bad :=
  GateSheet.Transfer.Receipt.covers (i := 1) (j := 3) (u := 1573) (v := 4440)
    GateSheet.beta1betaTransfers154.row4440 cover1_1573

theorem cover3_4460 : Covers (packedStencil 3 4460).kinds (packedStencil 3 4460).rules beta1betaModes.m4460.bad :=
  GateSheet.Transfer.Receipt.covers (i := 3) (j := 3) (u := 2406) (v := 4460)
    GateSheet.beta1betaTransfers154.row4460 cover3_2406

theorem cover3_4462 : Covers (packedStencil 3 4462).kinds (packedStencil 3 4462).rules beta1betaModes.m4462.bad :=
  GateSheet.Transfer.Receipt.covers (i := 3) (j := 3) (u := 2382) (v := 4462)
    GateSheet.beta1betaTransfers154.row4462 cover3_2382

theorem cover3_4466 : Covers (packedStencil 3 4466).kinds (packedStencil 3 4466).rules beta1betaModes.m4466.bad :=
  GateSheet.Transfer.Receipt.covers (i := 3) (j := 3) (u := 2412) (v := 4466)
    GateSheet.beta1betaTransfers154.row4466 cover3_2412

theorem cover3_4468 : Covers (packedStencil 3 4468).kinds (packedStencil 3 4468).rules beta1betaModes.m4468.bad :=
  GateSheet.Transfer.Receipt.covers (i := 3) (j := 3) (u := 2388) (v := 4468)
    GateSheet.beta1betaTransfers154.row4468 cover3_2388

theorem cover3_4470 : Covers (packedStencil 3 4470).kinds (packedStencil 3 4470).rules beta1betaModes.m4470.bad :=
  GateSheet.Transfer.Receipt.covers (i := 3) (j := 3) (u := 2364) (v := 4470)
    GateSheet.beta1betaTransfers154.row4470 cover3_2364

theorem cover3_4474 : Covers (packedStencil 3 4474).kinds (packedStencil 3 4474).rules beta1betaModes.m4474.bad :=
  GateSheet.Transfer.Receipt.covers (i := 3) (j := 3) (u := 2394) (v := 4474)
    GateSheet.beta1betaTransfers154.row4474 cover3_2394

theorem cover3_4476 : Covers (packedStencil 3 4476).kinds (packedStencil 3 4476).rules beta1betaModes.m4476.bad :=
  GateSheet.Transfer.Receipt.covers (i := 3) (j := 3) (u := 2370) (v := 4476)
    GateSheet.beta1betaTransfers154.row4476 cover3_2370

theorem cover3_4484 : Covers (packedStencil 3 4484).kinds (packedStencil 3 4484).rules beta1betaModes.m4484.bad :=
  GateSheet.Transfer.Receipt.covers (i := 3) (j := 3) (u := 2404) (v := 4484)
    GateSheet.beta1betaTransfers155.row4484 cover3_2404

theorem cover3_4486 : Covers (packedStencil 3 4486).kinds (packedStencil 3 4486).rules beta1betaModes.m4486.bad :=
  GateSheet.Transfer.Receipt.covers (i := 3) (j := 3) (u := 2380) (v := 4486)
    GateSheet.beta1betaTransfers155.row4486 cover3_2380

theorem cover3_4488 : Covers (packedStencil 3 4488).kinds (packedStencil 3 4488).rules beta1betaModes.m4488.bad :=
  GateSheet.Transfer.Receipt.covers (i := 3) (j := 3) (u := 2356) (v := 4488)
    GateSheet.beta1betaTransfers155.row4488 cover3_2356

theorem cover3_4492 : Covers (packedStencil 3 4492).kinds (packedStencil 3 4492).rules beta1betaModes.m4492.bad :=
  GateSheet.Transfer.Receipt.covers (i := 3) (j := 3) (u := 2386) (v := 4492)
    GateSheet.beta1betaTransfers155.row4492 cover3_2386

theorem cover3_4494 : Covers (packedStencil 3 4494).kinds (packedStencil 3 4494).rules beta1betaModes.m4494.bad :=
  GateSheet.Transfer.Receipt.covers (i := 3) (j := 3) (u := 2362) (v := 4494)
    GateSheet.beta1betaTransfers155.row4494 cover3_2362

theorem cover3_4500 : Covers (packedStencil 3 4500).kinds (packedStencil 3 4500).rules beta1betaModes.m4500.bad :=
  GateSheet.Transfer.Receipt.covers (i := 3) (j := 3) (u := 2368) (v := 4500)
    GateSheet.beta1betaTransfers155.row4500 cover3_2368

theorem cover3_4510 : Covers (packedStencil 3 4510).kinds (packedStencil 3 4510).rules beta1betaModes.m4510.bad :=
  GateSheet.Transfer.Receipt.covers (i := 3) (j := 3) (u := 2378) (v := 4510)
    GateSheet.beta1betaTransfers155.row4510 cover3_2378

theorem cover3_4512 : Covers (packedStencil 3 4512).kinds (packedStencil 3 4512).rules beta1betaModes.m4512.bad :=
  GateSheet.Transfer.Receipt.covers (i := 3) (j := 3) (u := 2354) (v := 4512)
    GateSheet.beta1betaTransfers155.row4512 cover3_2354

theorem cover3_4518 : Covers (packedStencil 3 4518).kinds (packedStencil 3 4518).rules beta1betaModes.m4518.bad :=
  GateSheet.Transfer.Receipt.covers (i := 3) (j := 3) (u := 2360) (v := 4518)
    GateSheet.beta1betaTransfers155.row4518 cover3_2360

theorem cover3_4566 : Covers (packedStencil 3 4566).kinds (packedStencil 3 4566).rules beta1betaModes.m4566.bad :=
  GateSheet.Transfer.Receipt.covers (i := 3) (j := 3) (u := 4540) (v := 4566)
    GateSheet.beta1betaTransfers156.row4566 cover3_4540

theorem cover3_4572 : Covers (packedStencil 3 4572).kinds (packedStencil 3 4572).rules beta1betaModes.m4572.bad :=
  GateSheet.Transfer.Receipt.covers (i := 3) (j := 3) (u := 4546) (v := 4572)
    GateSheet.beta1betaTransfers156.row4572 cover3_4546

theorem cover3_4622 : Covers (packedStencil 3 4622).kinds (packedStencil 3 4622).rules beta1betaModes.m4622.bad :=
  GateSheet.Transfer.Receipt.covers (i := 3) (j := 3) (u := 948) (v := 4622)
    GateSheet.beta1betaTransfers156.row4622 cover3_948

theorem cover3_4624 : Covers (packedStencil 3 4624).kinds (packedStencil 3 4624).rules beta1betaModes.m4624.bad :=
  GateSheet.Transfer.Receipt.covers (i := 3) (j := 3) (u := 924) (v := 4624)
    GateSheet.beta1betaTransfers156.row4624 cover3_924

theorem cover3_4628 : Covers (packedStencil 3 4628).kinds (packedStencil 3 4628).rules beta1betaModes.m4628.bad :=
  GateSheet.Transfer.Receipt.covers (i := 3) (j := 3) (u := 954) (v := 4628)
    GateSheet.beta1betaTransfers156.row4628 cover3_954

theorem cover3_4630 : Covers (packedStencil 3 4630).kinds (packedStencil 3 4630).rules beta1betaModes.m4630.bad :=
  GateSheet.Transfer.Receipt.covers (i := 3) (j := 3) (u := 930) (v := 4630)
    GateSheet.beta1betaTransfers156.row4630 cover3_930

theorem cover3_4632 : Covers (packedStencil 3 4632).kinds (packedStencil 3 4632).rules beta1betaModes.m4632.bad :=
  GateSheet.Transfer.Receipt.covers (i := 3) (j := 3) (u := 906) (v := 4632)
    GateSheet.beta1betaTransfers156.row4632 cover3_906

theorem cover3_4636 : Covers (packedStencil 3 4636).kinds (packedStencil 3 4636).rules beta1betaModes.m4636.bad :=
  GateSheet.Transfer.Receipt.covers (i := 3) (j := 3) (u := 936) (v := 4636)
    GateSheet.beta1betaTransfers156.row4636 cover3_936

theorem cover3_4638 : Covers (packedStencil 3 4638).kinds (packedStencil 3 4638).rules beta1betaModes.m4638.bad :=
  GateSheet.Transfer.Receipt.covers (i := 3) (j := 3) (u := 912) (v := 4638)
    GateSheet.beta1betaTransfers156.row4638 cover3_912

theorem cover3_4646 : Covers (packedStencil 3 4646).kinds (packedStencil 3 4646).rules beta1betaModes.m4646.bad :=
  GateSheet.Transfer.Receipt.covers (i := 3) (j := 3) (u := 946) (v := 4646)
    GateSheet.beta1betaTransfers157.row4646 cover3_946

theorem cover3_4648 : Covers (packedStencil 3 4648).kinds (packedStencil 3 4648).rules beta1betaModes.m4648.bad :=
  GateSheet.Transfer.Receipt.covers (i := 3) (j := 3) (u := 922) (v := 4648)
    GateSheet.beta1betaTransfers157.row4648 cover3_922

theorem cover3_4650 : Covers (packedStencil 3 4650).kinds (packedStencil 3 4650).rules beta1betaModes.m4650.bad :=
  GateSheet.Transfer.Receipt.covers (i := 3) (j := 3) (u := 898) (v := 4650)
    GateSheet.beta1betaTransfers157.row4650 cover3_898

end Seven.GateCore.CompactRows
