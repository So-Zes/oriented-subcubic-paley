module

public import Draft.Core.GateRowsData.alpha1betaRevTransportLevel1Read1
public import Draft.Core.GateRowsData.alpha1betaRevTransportLevel1Read2
public import Draft.Core.GateRowsData.alpha1betaRevTransportLevel1Read3
public import Draft.Core.GateRowsData.alpha1betaRevTransportLevel1Read4
public import Draft.Core.GateRowsData.alpha1betaTransportLevel1Read0
public import Draft.Core.GateRowsData.beta1betaTransfers0
public import Draft.Core.GateRowsData.beta1betaTransfers1
public import Draft.Core.GateRowsData.beta1betaTransfers10
public import Draft.Core.GateRowsData.beta1betaTransfers11
public import Draft.Core.GateRowsData.beta1betaTransfers12
public import Draft.Core.GateRowsData.beta1betaTransfers13
public import Draft.Core.GateRowsData.beta1betaTransfers14
public import Draft.Core.GateRowsData.beta1betaTransfers15
public import Draft.Core.GateRowsData.beta1betaTransfers16
public import Draft.Core.GateRowsData.beta1betaTransfers17
public import Draft.Core.GateRowsData.beta1betaTransfers18
public import Draft.Core.GateRowsData.beta1betaTransfers19
public import Draft.Core.GateRowsData.beta1betaTransfers2
public import Draft.Core.GateRowsData.beta1betaTransfers3
public import Draft.Core.GateRowsData.beta1betaTransfers4
public import Draft.Core.GateRowsData.beta1betaTransfers5
public import Draft.Core.GateRowsData.beta1betaTransfers6
public import Draft.Core.GateRowsData.beta1betaTransfers7
public import Draft.Core.GateRowsData.beta1betaTransfers8
public import Draft.Core.GateRowsData.beta1betaTransfers9
public import Draft.Core.GateTransferReading

@[expose] public section

/-! # Applying the printed transformations to the elementary gate -/

namespace Seven.GateCore.CompactRows

open GateBits GateTable

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem cover3_50 : Covers (packedStencil 3 50).kinds (packedStencil 3 50).rules beta1betaModes.m50.bad :=
  GateSheet.Transfer.Receipt.covers (i := 1) (j := 3) (u := 131) (v := 50)
    GateSheet.beta1betaTransfers0.row50 cover1_131

theorem cover3_52 : Covers (packedStencil 3 52).kinds (packedStencil 3 52).rules beta1betaModes.m52.bad :=
  GateSheet.Transfer.Receipt.covers (i := 1) (j := 3) (u := 149) (v := 52)
    GateSheet.beta1betaTransfers0.row52 cover1_149

theorem cover3_68 : Covers (packedStencil 3 68).kinds (packedStencil 3 68).rules beta1betaModes.m68.bad :=
  GateSheet.Transfer.Receipt.covers (i := 1) (j := 3) (u := 133) (v := 68)
    GateSheet.beta1betaTransfers0.row68 cover1_133

theorem cover3_70 : Covers (packedStencil 3 70).kinds (packedStencil 3 70).rules beta1betaModes.m70.bad :=
  GateSheet.Transfer.Receipt.covers (i := 1) (j := 3) (u := 151) (v := 70)
    GateSheet.beta1betaTransfers0.row70 cover1_151

theorem cover3_76 : Covers (packedStencil 3 76).kinds (packedStencil 3 76).rules beta1betaModes.m76.bad :=
  GateSheet.Transfer.Receipt.covers (i := 1) (j := 3) (u := 125) (v := 76)
    GateSheet.beta1betaTransfers0.row76 cover1_125

theorem cover3_98 : Covers (packedStencil 3 98).kinds (packedStencil 3 98).rules beta1betaModes.m98.bad :=
  GateSheet.Transfer.Receipt.covers_from_opposite (j := 3) (u := 871) (v := 98)
    GateSheet.beta1betaTransfers0.row98 cover10_871

theorem cover3_104 : Covers (packedStencil 3 104).kinds (packedStencil 3 104).rules beta1betaModes.m104.bad :=
  GateSheet.Transfer.Receipt.covers_from_opposite (j := 3) (u := 845) (v := 104)
    GateSheet.beta1betaTransfers0.row104 cover10_845

theorem cover3_106 : Covers (packedStencil 3 106).kinds (packedStencil 3 106).rules beta1betaModes.m106.bad :=
  GateSheet.Transfer.Receipt.covers_from_opposite (j := 3) (u := 869) (v := 106)
    GateSheet.beta1betaTransfers0.row106 cover10_869

theorem cover3_116 : Covers (packedStencil 3 116).kinds (packedStencil 3 116).rules beta1betaModes.m116.bad :=
  GateSheet.Transfer.Receipt.covers_from_opposite (j := 3) (u := 879) (v := 116)
    GateSheet.beta1betaTransfers1.row116 cover10_879

theorem cover3_121 : Covers (packedStencil 3 121).kinds (packedStencil 3 121).rules beta1betaModes.m121.bad :=
  GateSheet.Transfer.Receipt.covers_from_opposite (j := 3) (u := 850) (v := 121)
    GateSheet.beta1betaTransfers1.row121 cover10_850

theorem cover3_122 : Covers (packedStencil 3 122).kinds (packedStencil 3 122).rules beta1betaModes.m122.bad :=
  GateSheet.Transfer.Receipt.covers_from_opposite (j := 3) (u := 853) (v := 122)
    GateSheet.beta1betaTransfers1.row122 cover10_853

theorem cover3_124 : Covers (packedStencil 3 124).kinds (packedStencil 3 124).rules beta1betaModes.m124.bad :=
  GateSheet.Transfer.Receipt.covers_from_opposite (j := 3) (u := 877) (v := 124)
    GateSheet.beta1betaTransfers1.row124 cover10_877

theorem cover3_128 : Covers (packedStencil 3 128).kinds (packedStencil 3 128).rules beta1betaModes.m128.bad :=
  GateSheet.Transfer.Receipt.covers_from_opposite (j := 3) (u := 827) (v := 128)
    GateSheet.beta1betaTransfers1.row128 cover10_827

theorem cover3_130 : Covers (packedStencil 3 130).kinds (packedStencil 3 130).rules beta1betaModes.m130.bad :=
  GateSheet.Transfer.Receipt.covers_from_opposite (j := 3) (u := 851) (v := 130)
    GateSheet.beta1betaTransfers1.row130 cover10_851

theorem cover3_132 : Covers (packedStencil 3 132).kinds (packedStencil 3 132).rules beta1betaModes.m132.bad :=
  GateSheet.Transfer.Receipt.covers_from_opposite (j := 3) (u := 875) (v := 132)
    GateSheet.beta1betaTransfers1.row132 cover10_875

theorem cover3_140 : Covers (packedStencil 3 140).kinds (packedStencil 3 140).rules beta1betaModes.m140.bad :=
  GateSheet.Transfer.Receipt.covers_from_opposite (j := 3) (u := 861) (v := 140)
    GateSheet.beta1betaTransfers1.row140 cover10_861

theorem cover3_142 : Covers (packedStencil 3 142).kinds (packedStencil 3 142).rules beta1betaModes.m142.bad :=
  GateSheet.Transfer.Receipt.covers_from_opposite (j := 3) (u := 885) (v := 142)
    GateSheet.beta1betaTransfers1.row142 cover10_885

theorem cover3_146 : Covers (packedStencil 3 146).kinds (packedStencil 3 146).rules beta1betaModes.m146.bad :=
  GateSheet.Transfer.Receipt.covers_from_opposite (j := 3) (u := 835) (v := 146)
    GateSheet.beta1betaTransfers2.row146 cover10_835

theorem cover3_148 : Covers (packedStencil 3 148).kinds (packedStencil 3 148).rules beta1betaModes.m148.bad :=
  GateSheet.Transfer.Receipt.covers_from_opposite (j := 3) (u := 859) (v := 148)
    GateSheet.beta1betaTransfers2.row148 cover10_859

theorem cover3_150 : Covers (packedStencil 3 150).kinds (packedStencil 3 150).rules beta1betaModes.m150.bad :=
  GateSheet.Transfer.Receipt.covers_from_opposite (j := 3) (u := 883) (v := 150)
    GateSheet.beta1betaTransfers2.row150 cover10_883

theorem cover3_154 : Covers (packedStencil 3 154).kinds (packedStencil 3 154).rules beta1betaModes.m154.bad :=
  GateSheet.Transfer.Receipt.covers_from_opposite (j := 3) (u := 833) (v := 154)
    GateSheet.beta1betaTransfers2.row154 cover10_833

theorem cover3_156 : Covers (packedStencil 3 156).kinds (packedStencil 3 156).rules beta1betaModes.m156.bad :=
  GateSheet.Transfer.Receipt.covers_from_opposite (j := 3) (u := 857) (v := 156)
    GateSheet.beta1betaTransfers2.row156 cover10_857

theorem cover3_176 : Covers (packedStencil 3 176).kinds (packedStencil 3 176).rules beta1betaModes.m176.bad :=
  GateSheet.Transfer.Receipt.covers_from_opposite (j := 3) (u := 1573) (v := 176)
    GateSheet.beta1betaTransfers2.row176 cover10_1573

theorem cover3_178 : Covers (packedStencil 3 178).kinds (packedStencil 3 178).rules beta1betaModes.m178.bad :=
  GateSheet.Transfer.Receipt.covers_from_opposite (j := 3) (u := 1597) (v := 178)
    GateSheet.beta1betaTransfers2.row178 cover10_1597

theorem cover3_184 : Covers (packedStencil 3 184).kinds (packedStencil 3 184).rules beta1betaModes.m184.bad :=
  GateSheet.Transfer.Receipt.covers_from_opposite (j := 3) (u := 1571) (v := 184)
    GateSheet.beta1betaTransfers2.row184 cover10_1571

theorem cover3_194 : Covers (packedStencil 3 194).kinds (packedStencil 3 194).rules beta1betaModes.m194.bad :=
  GateSheet.Transfer.Receipt.covers_from_opposite (j := 3) (u := 1581) (v := 194)
    GateSheet.beta1betaTransfers2.row194 cover10_1581

theorem cover3_196 : Covers (packedStencil 3 196).kinds (packedStencil 3 196).rules beta1betaModes.m196.bad :=
  GateSheet.Transfer.Receipt.covers_from_opposite (j := 3) (u := 1605) (v := 196)
    GateSheet.beta1betaTransfers3.row196 cover10_1605

theorem cover3_200 : Covers (packedStencil 3 200).kinds (packedStencil 3 200).rules beta1betaModes.m200.bad :=
  GateSheet.Transfer.Receipt.covers_from_opposite (j := 3) (u := 1555) (v := 200)
    GateSheet.beta1betaTransfers3.row200 cover10_1555

theorem cover3_202 : Covers (packedStencil 3 202).kinds (packedStencil 3 202).rules beta1betaModes.m202.bad :=
  GateSheet.Transfer.Receipt.covers_from_opposite (j := 3) (u := 1579) (v := 202)
    GateSheet.beta1betaTransfers3.row202 cover10_1579

theorem cover3_204 : Covers (packedStencil 3 204).kinds (packedStencil 3 204).rules beta1betaModes.m204.bad :=
  GateSheet.Transfer.Receipt.covers_from_opposite (j := 3) (u := 1603) (v := 204)
    GateSheet.beta1betaTransfers3.row204 cover10_1603

theorem cover3_208 : Covers (packedStencil 3 208).kinds (packedStencil 3 208).rules beta1betaModes.m208.bad :=
  GateSheet.Transfer.Receipt.covers_from_opposite (j := 3) (u := 1553) (v := 208)
    GateSheet.beta1betaTransfers3.row208 cover10_1553

theorem cover3_210 : Covers (packedStencil 3 210).kinds (packedStencil 3 210).rules beta1betaModes.m210.bad :=
  GateSheet.Transfer.Receipt.covers_from_opposite (j := 3) (u := 1577) (v := 210)
    GateSheet.beta1betaTransfers3.row210 cover10_1577

theorem cover3_220 : Covers (packedStencil 3 220).kinds (packedStencil 3 220).rules beta1betaModes.m220.bad :=
  GateSheet.Transfer.Receipt.covers_from_opposite (j := 3) (u := 1587) (v := 220)
    GateSheet.beta1betaTransfers3.row220 cover10_1587

theorem cover3_226 : Covers (packedStencil 3 226).kinds (packedStencil 3 226).rules beta1betaModes.m226.bad :=
  GateSheet.Transfer.Receipt.covers_from_opposite (j := 3) (u := 1561) (v := 226)
    GateSheet.beta1betaTransfers3.row226 cover10_1561

theorem cover3_228 : Covers (packedStencil 3 228).kinds (packedStencil 3 228).rules beta1betaModes.m228.bad :=
  GateSheet.Transfer.Receipt.covers_from_opposite (j := 3) (u := 1585) (v := 228)
    GateSheet.beta1betaTransfers3.row228 cover10_1585

theorem cover3_260 : Covers (packedStencil 3 260).kinds (packedStencil 3 260).rules beta1betaModes.m260.bad :=
  GateSheet.Transfer.Receipt.covers_from_opposite (j := 3) (u := 385) (v := 260)
    GateSheet.beta1betaTransfers4.row260 cover10_385

theorem cover3_266 : Covers (packedStencil 3 266).kinds (packedStencil 3 266).rules beta1betaModes.m266.bad :=
  GateSheet.Transfer.Receipt.covers_from_opposite (j := 3) (u := 359) (v := 266)
    GateSheet.beta1betaTransfers4.row266 cover10_359

theorem cover3_268 : Covers (packedStencil 3 268).kinds (packedStencil 3 268).rules beta1betaModes.m268.bad :=
  GateSheet.Transfer.Receipt.covers_from_opposite (j := 3) (u := 383) (v := 268)
    GateSheet.beta1betaTransfers4.row268 cover10_383

theorem cover3_278 : Covers (packedStencil 3 278).kinds (packedStencil 3 278).rules beta1betaModes.m278.bad :=
  GateSheet.Transfer.Receipt.covers_from_opposite (j := 3) (u := 393) (v := 278)
    GateSheet.beta1betaTransfers4.row278 cover10_393

theorem cover3_283 : Covers (packedStencil 3 283).kinds (packedStencil 3 283).rules beta1betaModes.m283.bad :=
  GateSheet.Transfer.Receipt.covers_from_opposite (j := 3) (u := 364) (v := 283)
    GateSheet.beta1betaTransfers4.row283 cover10_364

theorem cover3_284 : Covers (packedStencil 3 284).kinds (packedStencil 3 284).rules beta1betaModes.m284.bad :=
  GateSheet.Transfer.Receipt.covers_from_opposite (j := 3) (u := 367) (v := 284)
    GateSheet.beta1betaTransfers4.row284 cover10_367

theorem cover3_286 : Covers (packedStencil 3 286).kinds (packedStencil 3 286).rules beta1betaModes.m286.bad :=
  GateSheet.Transfer.Receipt.covers_from_opposite (j := 3) (u := 391) (v := 286)
    GateSheet.beta1betaTransfers4.row286 cover10_391

theorem cover3_290 : Covers (packedStencil 3 290).kinds (packedStencil 3 290).rules beta1betaModes.m290.bad :=
  GateSheet.Transfer.Receipt.covers_from_opposite (j := 3) (u := 341) (v := 290)
    GateSheet.beta1betaTransfers4.row290 cover10_341

theorem cover3_292 : Covers (packedStencil 3 292).kinds (packedStencil 3 292).rules beta1betaModes.m292.bad :=
  GateSheet.Transfer.Receipt.covers_from_opposite (j := 3) (u := 365) (v := 292)
    GateSheet.beta1betaTransfers4.row292 cover10_365

theorem cover3_294 : Covers (packedStencil 3 294).kinds (packedStencil 3 294).rules beta1betaModes.m294.bad :=
  GateSheet.Transfer.Receipt.covers_from_opposite (j := 3) (u := 389) (v := 294)
    GateSheet.beta1betaTransfers5.row294 cover10_389

theorem cover3_302 : Covers (packedStencil 3 302).kinds (packedStencil 3 302).rules beta1betaModes.m302.bad :=
  GateSheet.Transfer.Receipt.covers_from_opposite (j := 3) (u := 375) (v := 302)
    GateSheet.beta1betaTransfers5.row302 cover10_375

theorem cover3_304 : Covers (packedStencil 3 304).kinds (packedStencil 3 304).rules beta1betaModes.m304.bad :=
  GateSheet.Transfer.Receipt.covers_from_opposite (j := 3) (u := 399) (v := 304)
    GateSheet.beta1betaTransfers5.row304 cover10_399

theorem cover3_308 : Covers (packedStencil 3 308).kinds (packedStencil 3 308).rules beta1betaModes.m308.bad :=
  GateSheet.Transfer.Receipt.covers_from_opposite (j := 3) (u := 349) (v := 308)
    GateSheet.beta1betaTransfers5.row308 cover10_349

theorem cover3_310 : Covers (packedStencil 3 310).kinds (packedStencil 3 310).rules beta1betaModes.m310.bad :=
  GateSheet.Transfer.Receipt.covers_from_opposite (j := 3) (u := 373) (v := 310)
    GateSheet.beta1betaTransfers5.row310 cover10_373

theorem cover3_312 : Covers (packedStencil 3 312).kinds (packedStencil 3 312).rules beta1betaModes.m312.bad :=
  GateSheet.Transfer.Receipt.covers_from_opposite (j := 3) (u := 397) (v := 312)
    GateSheet.beta1betaTransfers5.row312 cover10_397

theorem cover3_316 : Covers (packedStencil 3 316).kinds (packedStencil 3 316).rules beta1betaModes.m316.bad :=
  GateSheet.Transfer.Receipt.covers_from_opposite (j := 3) (u := 347) (v := 316)
    GateSheet.beta1betaTransfers5.row316 cover10_347

theorem cover3_318 : Covers (packedStencil 3 318).kinds (packedStencil 3 318).rules beta1betaModes.m318.bad :=
  GateSheet.Transfer.Receipt.covers_from_opposite (j := 3) (u := 371) (v := 318)
    GateSheet.beta1betaTransfers5.row318 cover10_371

theorem cover3_337 : Covers (packedStencil 3 337).kinds (packedStencil 3 337).rules beta1betaModes.m337.bad :=
  GateSheet.Transfer.Receipt.covers_from_opposite (j := 3) (u := 1084) (v := 337)
    GateSheet.beta1betaTransfers5.row337 cover10_1084

theorem cover3_338 : Covers (packedStencil 3 338).kinds (packedStencil 3 338).rules beta1betaModes.m338.bad :=
  GateSheet.Transfer.Receipt.covers_from_opposite (j := 3) (u := 1087) (v := 338)
    GateSheet.beta1betaTransfers6.row338 cover10_1087

theorem cover3_340 : Covers (packedStencil 3 340).kinds (packedStencil 3 340).rules beta1betaModes.m340.bad :=
  GateSheet.Transfer.Receipt.covers_from_opposite (j := 3) (u := 1111) (v := 340)
    GateSheet.beta1betaTransfers7.row340 cover10_1111

theorem cover3_344 : Covers (packedStencil 3 344).kinds (packedStencil 3 344).rules beta1betaModes.m344.bad :=
  GateSheet.Transfer.Receipt.covers_from_opposite (j := 3) (u := 1061) (v := 344)
    GateSheet.beta1betaTransfers7.row344 cover10_1061

theorem cover3_346 : Covers (packedStencil 3 346).kinds (packedStencil 3 346).rules beta1betaModes.m346.bad :=
  GateSheet.Transfer.Receipt.covers_from_opposite (j := 3) (u := 1085) (v := 346)
    GateSheet.beta1betaTransfers8.row346 cover10_1085

theorem cover3_348 : Covers (packedStencil 3 348).kinds (packedStencil 3 348).rules beta1betaModes.m348.bad :=
  GateSheet.Transfer.Receipt.covers_from_opposite (j := 3) (u := 1109) (v := 348)
    GateSheet.beta1betaTransfers9.row348 cover10_1109

theorem cover3_355 : Covers (packedStencil 3 355).kinds (packedStencil 3 355).rules beta1betaModes.m355.bad :=
  GateSheet.Transfer.Receipt.covers_from_opposite (j := 3) (u := 1092) (v := 355)
    GateSheet.beta1betaTransfers9.row355 cover10_1092

theorem cover3_356 : Covers (packedStencil 3 356).kinds (packedStencil 3 356).rules beta1betaModes.m356.bad :=
  GateSheet.Transfer.Receipt.covers_from_opposite (j := 3) (u := 1095) (v := 356)
    GateSheet.beta1betaTransfers10.row356 cover10_1095

theorem cover3_358 : Covers (packedStencil 3 358).kinds (packedStencil 3 358).rules beta1betaModes.m358.bad :=
  GateSheet.Transfer.Receipt.covers_from_opposite (j := 3) (u := 1119) (v := 358)
    GateSheet.beta1betaTransfers11.row358 cover10_1119

theorem cover3_361 : Covers (packedStencil 3 361).kinds (packedStencil 3 361).rules beta1betaModes.m361.bad :=
  GateSheet.Transfer.Receipt.covers_from_opposite (j := 3) (u := 1066) (v := 361)
    GateSheet.beta1betaTransfers12.row361 cover10_1066

theorem cover3_362 : Covers (packedStencil 3 362).kinds (packedStencil 3 362).rules beta1betaModes.m362.bad :=
  GateSheet.Transfer.Receipt.covers_from_opposite (j := 3) (u := 1069) (v := 362)
    GateSheet.beta1betaTransfers12.row362 cover10_1069

theorem cover3_363 : Covers (packedStencil 3 363).kinds (packedStencil 3 363).rules beta1betaModes.m363.bad :=
  GateSheet.Transfer.Receipt.covers_from_opposite (j := 3) (u := 1090) (v := 363)
    GateSheet.beta1betaTransfers13.row363 cover10_1090

theorem cover3_364 : Covers (packedStencil 3 364).kinds (packedStencil 3 364).rules beta1betaModes.m364.bad :=
  GateSheet.Transfer.Receipt.covers_from_opposite (j := 3) (u := 1093) (v := 364)
    GateSheet.beta1betaTransfers14.row364 cover10_1093

theorem cover3_366 : Covers (packedStencil 3 366).kinds (packedStencil 3 366).rules beta1betaModes.m366.bad :=
  GateSheet.Transfer.Receipt.covers_from_opposite (j := 3) (u := 1117) (v := 366)
    GateSheet.beta1betaTransfers15.row366 cover10_1117

theorem cover3_370 : Covers (packedStencil 3 370).kinds (packedStencil 3 370).rules beta1betaModes.m370.bad :=
  GateSheet.Transfer.Receipt.covers_from_opposite (j := 3) (u := 1067) (v := 370)
    GateSheet.beta1betaTransfers16.row370 cover10_1067

theorem cover3_372 : Covers (packedStencil 3 372).kinds (packedStencil 3 372).rules beta1betaModes.m372.bad :=
  GateSheet.Transfer.Receipt.covers_from_opposite (j := 3) (u := 1091) (v := 372)
    GateSheet.beta1betaTransfers17.row372 cover10_1091

theorem cover3_380 : Covers (packedStencil 3 380).kinds (packedStencil 3 380).rules beta1betaModes.m380.bad :=
  GateSheet.Transfer.Receipt.covers_from_opposite (j := 3) (u := 1077) (v := 380)
    GateSheet.beta1betaTransfers18.row380 cover10_1077

theorem cover3_382 : Covers (packedStencil 3 382).kinds (packedStencil 3 382).rules beta1betaModes.m382.bad :=
  GateSheet.Transfer.Receipt.covers_from_opposite (j := 3) (u := 1101) (v := 382)
    GateSheet.beta1betaTransfers19.row382 cover10_1101

end Seven.GateCore.CompactRows
