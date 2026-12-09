module

public import Draft.Core.GateAlphaReversal
public import Draft.Core.GateRowsData.AlphaScalarReading0
public import Draft.Core.GateRowsData.Compact1Level0Part0
public import Draft.Core.GateRowsData.Compact1Level0Part1
public import Draft.Core.GateRowsData.Compact1Level0Part2
public import Draft.Core.GateRowsData.Compact1Level0Part3
public import Draft.Core.GateRowsData.Compact1Level0Part4
public import Draft.Core.GateRowsData.Compact1Level0Part5
public import Draft.Core.GateRowsData.alpha1betaRevModes

@[expose] public section

/-! # Applying the printed transformations to the elementary gate -/

namespace Seven.GateCore.CompactRows

open GateBits GateTable

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem cover10_25 : Covers (packedStencil 10 25).kinds (packedStencil 10 25).rules alpha1betaRevModes.m25.bad :=
  AlphaReversal.covers cover1_25

theorem cover10_26 : Covers (packedStencil 10 26).kinds (packedStencil 10 26).rules alpha1betaRevModes.m26.bad :=
  AlphaReversal.covers cover1_26

theorem cover10_41 : Covers (packedStencil 10 41).kinds (packedStencil 10 41).rules alpha1betaRevModes.m41.bad :=
  AlphaReversal.covers cover1_41

theorem cover10_43 : Covers (packedStencil 10 43).kinds (packedStencil 10 43).rules alpha1betaRevModes.m43.bad :=
  AlphaReversal.covers cover1_43

theorem cover10_49 : Covers (packedStencil 10 49).kinds (packedStencil 10 49).rules alpha1betaRevModes.m49.bad :=
  AlphaReversal.covers cover1_49

theorem cover10_51 : Covers (packedStencil 10 51).kinds (packedStencil 10 51).rules alpha1betaRevModes.m51.bad :=
  AlphaReversal.covers cover1_51

theorem cover10_59 : Covers (packedStencil 10 59).kinds (packedStencil 10 59).rules alpha1betaRevModes.m59.bad :=
  AlphaReversal.covers cover1_59

theorem cover10_62 : Covers (packedStencil 10 62).kinds (packedStencil 10 62).rules alpha1betaRevModes.m62.bad :=
  AlphaReversal.covers cover1_62

theorem cover10_65 : Covers (packedStencil 10 65).kinds (packedStencil 10 65).rules alpha1betaRevModes.m65.bad :=
  AlphaReversal.covers cover1_65

theorem cover10_67 : Covers (packedStencil 10 67).kinds (packedStencil 10 67).rules alpha1betaRevModes.m67.bad :=
  AlphaReversal.covers cover1_67

theorem cover10_74 : Covers (packedStencil 10 74).kinds (packedStencil 10 74).rules alpha1betaRevModes.m74.bad :=
  AlphaReversal.covers cover1_74

theorem cover10_78 : Covers (packedStencil 10 78).kinds (packedStencil 10 78).rules alpha1betaRevModes.m78.bad :=
  AlphaReversal.covers cover1_78

theorem cover10_97 : Covers (packedStencil 10 97).kinds (packedStencil 10 97).rules alpha1betaRevModes.m97.bad :=
  AlphaReversal.covers cover1_97

theorem cover10_98 : Covers (packedStencil 10 98).kinds (packedStencil 10 98).rules alpha1betaRevModes.m98.bad :=
  AlphaReversal.covers cover1_98

theorem cover10_103 : Covers (packedStencil 10 103).kinds (packedStencil 10 103).rules alpha1betaRevModes.m103.bad :=
  AlphaReversal.covers cover1_103

theorem cover10_104 : Covers (packedStencil 10 104).kinds (packedStencil 10 104).rules alpha1betaRevModes.m104.bad :=
  AlphaReversal.covers cover1_104

theorem cover10_105 : Covers (packedStencil 10 105).kinds (packedStencil 10 105).rules alpha1betaRevModes.m105.bad :=
  AlphaReversal.covers cover1_105

theorem cover10_106 : Covers (packedStencil 10 106).kinds (packedStencil 10 106).rules alpha1betaRevModes.m106.bad :=
  AlphaReversal.covers cover1_106

theorem cover10_107 : Covers (packedStencil 10 107).kinds (packedStencil 10 107).rules alpha1betaRevModes.m107.bad :=
  AlphaReversal.covers cover1_107

theorem cover10_113 : Covers (packedStencil 10 113).kinds (packedStencil 10 113).rules alpha1betaRevModes.m113.bad :=
  AlphaReversal.covers cover1_113

theorem cover10_116 : Covers (packedStencil 10 116).kinds (packedStencil 10 116).rules alpha1betaRevModes.m116.bad :=
  AlphaReversal.covers cover1_116

theorem cover10_119 : Covers (packedStencil 10 119).kinds (packedStencil 10 119).rules alpha1betaRevModes.m119.bad :=
  AlphaReversal.covers cover1_119

theorem cover10_121 : Covers (packedStencil 10 121).kinds (packedStencil 10 121).rules alpha1betaRevModes.m121.bad :=
  AlphaReversal.covers cover1_121

theorem cover10_122 : Covers (packedStencil 10 122).kinds (packedStencil 10 122).rules alpha1betaRevModes.m122.bad :=
  AlphaReversal.covers cover1_122

theorem cover10_123 : Covers (packedStencil 10 123).kinds (packedStencil 10 123).rules alpha1betaRevModes.m123.bad :=
  AlphaReversal.covers cover1_123

theorem cover10_124 : Covers (packedStencil 10 124).kinds (packedStencil 10 124).rules alpha1betaRevModes.m124.bad :=
  AlphaReversal.covers cover1_124

theorem cover10_128 : Covers (packedStencil 10 128).kinds (packedStencil 10 128).rules alpha1betaRevModes.m128.bad :=
  AlphaReversal.covers cover1_128

theorem cover10_129 : Covers (packedStencil 10 129).kinds (packedStencil 10 129).rules alpha1betaRevModes.m129.bad :=
  AlphaReversal.covers cover1_129

theorem cover10_130 : Covers (packedStencil 10 130).kinds (packedStencil 10 130).rules alpha1betaRevModes.m130.bad :=
  AlphaReversal.covers cover1_130

theorem cover10_132 : Covers (packedStencil 10 132).kinds (packedStencil 10 132).rules alpha1betaRevModes.m132.bad :=
  AlphaReversal.covers cover1_132

theorem cover10_137 : Covers (packedStencil 10 137).kinds (packedStencil 10 137).rules alpha1betaRevModes.m137.bad :=
  AlphaReversal.covers cover1_137

theorem cover10_139 : Covers (packedStencil 10 139).kinds (packedStencil 10 139).rules alpha1betaRevModes.m139.bad :=
  AlphaReversal.covers cover1_139

theorem cover10_140 : Covers (packedStencil 10 140).kinds (packedStencil 10 140).rules alpha1betaRevModes.m140.bad :=
  AlphaReversal.covers cover1_140

theorem cover10_142 : Covers (packedStencil 10 142).kinds (packedStencil 10 142).rules alpha1betaRevModes.m142.bad :=
  AlphaReversal.covers cover1_142

theorem cover10_143 : Covers (packedStencil 10 143).kinds (packedStencil 10 143).rules alpha1betaRevModes.m143.bad :=
  AlphaReversal.covers cover1_143

theorem cover10_145 : Covers (packedStencil 10 145).kinds (packedStencil 10 145).rules alpha1betaRevModes.m145.bad :=
  AlphaReversal.covers cover1_145

theorem cover10_146 : Covers (packedStencil 10 146).kinds (packedStencil 10 146).rules alpha1betaRevModes.m146.bad :=
  AlphaReversal.covers cover1_146

theorem cover10_148 : Covers (packedStencil 10 148).kinds (packedStencil 10 148).rules alpha1betaRevModes.m148.bad :=
  AlphaReversal.covers cover1_148

theorem cover10_150 : Covers (packedStencil 10 150).kinds (packedStencil 10 150).rules alpha1betaRevModes.m150.bad :=
  AlphaReversal.covers cover1_150

theorem cover10_154 : Covers (packedStencil 10 154).kinds (packedStencil 10 154).rules alpha1betaRevModes.m154.bad :=
  AlphaReversal.covers cover1_154

theorem cover10_155 : Covers (packedStencil 10 155).kinds (packedStencil 10 155).rules alpha1betaRevModes.m155.bad :=
  AlphaReversal.covers cover1_155

theorem cover10_156 : Covers (packedStencil 10 156).kinds (packedStencil 10 156).rules alpha1betaRevModes.m156.bad :=
  AlphaReversal.covers cover1_156

theorem cover10_159 : Covers (packedStencil 10 159).kinds (packedStencil 10 159).rules alpha1betaRevModes.m159.bad :=
  AlphaReversal.covers cover1_159

theorem cover10_175 : Covers (packedStencil 10 175).kinds (packedStencil 10 175).rules alpha1betaRevModes.m175.bad :=
  AlphaReversal.covers cover1_175

theorem cover10_177 : Covers (packedStencil 10 177).kinds (packedStencil 10 177).rules alpha1betaRevModes.m177.bad :=
  AlphaReversal.covers cover1_177

theorem cover10_182 : Covers (packedStencil 10 182).kinds (packedStencil 10 182).rules alpha1betaRevModes.m182.bad :=
  AlphaReversal.covers cover1_182

theorem cover10_183 : Covers (packedStencil 10 183).kinds (packedStencil 10 183).rules alpha1betaRevModes.m183.bad :=
  AlphaReversal.covers cover1_183

theorem cover10_186 : Covers (packedStencil 10 186).kinds (packedStencil 10 186).rules alpha1betaRevModes.m186.bad :=
  AlphaReversal.covers cover1_186

theorem cover10_191 : Covers (packedStencil 10 191).kinds (packedStencil 10 191).rules alpha1betaRevModes.m191.bad :=
  AlphaReversal.covers cover1_191

theorem cover10_193 : Covers (packedStencil 10 193).kinds (packedStencil 10 193).rules alpha1betaRevModes.m193.bad :=
  AlphaReversal.covers cover1_193

theorem cover10_199 : Covers (packedStencil 10 199).kinds (packedStencil 10 199).rules alpha1betaRevModes.m199.bad :=
  AlphaReversal.covers cover1_199

theorem cover10_201 : Covers (packedStencil 10 201).kinds (packedStencil 10 201).rules alpha1betaRevModes.m201.bad :=
  AlphaReversal.covers cover1_201

theorem cover10_217 : Covers (packedStencil 10 217).kinds (packedStencil 10 217).rules alpha1betaRevModes.m217.bad :=
  AlphaReversal.covers cover1_217

theorem cover10_218 : Covers (packedStencil 10 218).kinds (packedStencil 10 218).rules alpha1betaRevModes.m218.bad :=
  AlphaReversal.covers cover1_218

theorem cover10_222 : Covers (packedStencil 10 222).kinds (packedStencil 10 222).rules alpha1betaRevModes.m222.bad :=
  AlphaReversal.covers cover1_222

theorem cover10_260 : Covers (packedStencil 10 260).kinds (packedStencil 10 260).rules alpha1betaRevModes.m260.bad :=
  AlphaReversal.covers cover1_260

theorem cover10_268 : Covers (packedStencil 10 268).kinds (packedStencil 10 268).rules alpha1betaRevModes.m268.bad :=
  AlphaReversal.covers cover1_268

theorem cover10_278 : Covers (packedStencil 10 278).kinds (packedStencil 10 278).rules alpha1betaRevModes.m278.bad :=
  AlphaReversal.covers cover1_278

theorem cover10_284 : Covers (packedStencil 10 284).kinds (packedStencil 10 284).rules alpha1betaRevModes.m284.bad :=
  AlphaReversal.covers cover1_284

theorem cover10_286 : Covers (packedStencil 10 286).kinds (packedStencil 10 286).rules alpha1betaRevModes.m286.bad :=
  AlphaReversal.covers cover1_286

theorem cover10_292 : Covers (packedStencil 10 292).kinds (packedStencil 10 292).rules alpha1betaRevModes.m292.bad :=
  AlphaReversal.covers cover1_292

theorem cover10_294 : Covers (packedStencil 10 294).kinds (packedStencil 10 294).rules alpha1betaRevModes.m294.bad :=
  AlphaReversal.covers cover1_294

theorem cover10_302 : Covers (packedStencil 10 302).kinds (packedStencil 10 302).rules alpha1betaRevModes.m302.bad :=
  AlphaReversal.covers cover1_302

theorem cover10_308 : Covers (packedStencil 10 308).kinds (packedStencil 10 308).rules alpha1betaRevModes.m308.bad :=
  AlphaReversal.covers cover1_308

theorem cover10_310 : Covers (packedStencil 10 310).kinds (packedStencil 10 310).rules alpha1betaRevModes.m310.bad :=
  AlphaReversal.covers cover1_310

theorem cover10_316 : Covers (packedStencil 10 316).kinds (packedStencil 10 316).rules alpha1betaRevModes.m316.bad :=
  AlphaReversal.covers cover1_316

theorem cover10_318 : Covers (packedStencil 10 318).kinds (packedStencil 10 318).rules alpha1betaRevModes.m318.bad :=
  AlphaReversal.covers cover1_318

theorem cover10_332 : Covers (packedStencil 10 332).kinds (packedStencil 10 332).rules alpha1betaRevModes.m332.bad :=
  AlphaReversal.covers cover1_332

theorem cover10_337 : Covers (packedStencil 10 337).kinds (packedStencil 10 337).rules alpha1betaRevModes.m337.bad :=
  AlphaReversal.covers cover1_337

theorem cover10_338 : Covers (packedStencil 10 338).kinds (packedStencil 10 338).rules alpha1betaRevModes.m338.bad :=
  AlphaReversal.covers cover1_338

end Seven.GateCore.CompactRows
