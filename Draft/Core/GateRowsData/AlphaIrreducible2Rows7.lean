module

public import Draft.Core.GateRowsData.Suffix21211
public import Draft.Core.GateRowsData.Suffix22211
public import Draft.Core.GateRankedSpan
public import Draft.Core.GateRowsData.AlphaIrreducible2Modes
public import Draft.Core.GateRowsData.AlphaPrefixLists

@[expose] public section

/-! # Scalar-representative centre-word blocks -/

namespace Seven.GateBits.AlphaIrreducible2Rows7

def input0 : Chunk := ⟨14,
      wordBlock 15 60 0xaa05719b140e71360e8e119c42b9957356e9d1dd15063a22b446aa2354cea9eb540ee31dcd1ba0b746b054e285c6078d7b34366a9ce2ae1d1d42bb95aa35711ae6762a9ce079d8d8d5ba63a1eb5416e6ae15ec50d9a39c31b9a27552eeae881d4d1aa2b71d2e7ae103c51d8d3338d675e ++
      wordBlock 15 11 0x144770576632711cea1aa31dd03c62b9c15c223a8d⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h0 : AlphaIrreducible2Modes.m385.check models[1]! input0=true := by
  apply ModeRow.check_shared (columns := Suffix22211.fits)
  all_goals decide +kernel

def input1 : Chunk := ⟨15,
      wordBlock 15 60 0x7328e8ad8393a6274e9433ae22dd10ba3582b3156635ec6c79a23388674c6340e1d1c4639ac748ae9d5d42bb95a0c143228685462a9e5546ae675d06ba3d8223088676360eae10dcc83a63a0eb5116a645c62ce9cc10d842b86070c4eeb2821d4d0b8e973cb042e106c5198d3b38d675e ++
      wordBlock 15 2 0x1dca3a46⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h1 : AlphaIrreducible2Modes.m385.check models[1]! input1=true := by
  apply ModeRow.check_shared (columns := Suffix22211.fits)
  all_goals decide +kernel

def input2 : Chunk := ⟨17,
      wordBlock 15 60 0x73298d85839384670e4e219cc8ba6074c4ea39dd15072a1e95182e665d10c11d82a70ace285c6218c7b1b166a9ce0d9c433a6676260c0e6b1d42d0c8a221518aa3954f2aa35733ae835d1ec2218aa6a645c62b9ab847b143668e610ae181dd4bbaca9a35356e796085c6999c6b3ace75a ++
      wordBlock 15 6 0x1dace6d1aa3d8d6b342b070⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h2 : AlphaIrreducible2Modes.m385.check models[1]! input2=true := by
  apply ModeRow.check_shared (columns := Suffix22211.fits)
  all_goals decide +kernel

def input3 : Chunk := ⟨21,
      wordBlock 15 54 0x1dd05d11ce90c681c3a388c7358e915d3abb95a1914442a3154f2aa35733ae836110c5538c471ace683cec6c1d5855b8837320ea3283ad11ea88b718b055e11ec60d8d83388b08570c0e189d55bbaca08d440ea685511b8eb73cb042e103c5118a3338f6759⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h3 : AlphaIrreducible2Modes.m385.check models[1]! input3=true := by
  apply ModeRow.check_shared (columns := Suffix22211.fits)
  all_goals decide +kernel

def input4 : Chunk := ⟨22,
      wordBlock 15 60 0xce96e219c4438ab7322ea21d473b91774543ca87a5119a99d53d6a8cdd10ba23823b0ad6163c50b8c0f1b16363cd0d9d333b139aca22153cae676088c2218583154e319cd079aaf3b1dcd5c1578a1b1b06711610ac219cd13aab7752eeb2881d4d1a9ab5442e795cf5c5118a3b38ce759 ++
      wordBlock 15 7 0x19bcb342b994751b446308c661e⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h4 : AlphaIrreducible2Modes.m385.check models[1]! input4=true := by
  apply ModeRow.check_shared (columns := Suffix22211.fits)
  all_goals decide +kernel

def input5 : Chunk := ⟨24,
      wordBlock 15 60 0x708ce221ccaba747510ee8a83a5115a233510ea235c63ba0b7442e8d6119c6219a23354e715ce98c221c3a3b95a221546b0446110c2c18aa718ce359cd079aaf3b1b1ab7086e20dd31d505ba2b857b1b06711ce9cc119c31b9a27346eaa5d55d046a20b5442a88d515b8e9820f1a76719 ++
      wordBlock 15 11 0xed31d2339607458ee96a815c32b86ac1d1854b1a3⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h5 : AlphaIrreducible2Modes.m385.check models[1]! input5=true := by
  apply ModeRow.check_shared (columns := Suffix22211.fits)
  all_goals decide +kernel

def input6 : Chunk := ⟨0,
      wordBlock 15 50 0xbc71b0c36c66e64dd0a74a4f22a40d48d2c6c5a2ab55613a42c694c72a66571ccaa99a93588d96265e5ae52bae65a97063606991a541cc852a0a56a4bc8a84352b50a1a17a15152b225654b8f1ba94eb4a18d4b12c75851d0b32555ccf4⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h6 : AlphaIrreducible2Modes.m389.check models[1]! input6=true := by
  apply ModeRow.check_shared (columns := Suffix21211.fits)
  all_goals decide +kernel

def input7 : Chunk := ⟨1,
      wordBlock 15 55 0x9e5969617863668b516561cad3290a5220ad416ce2f2c6b30d8e290352b0b1b168aad555acb091a1304274858d0d82571ccd49b445e6932d265e5344b5d2575caec996a5680bd11b034c8ca5216a64c852a0a99c9421c28685e92b30a8a959052c0b1c963a428e⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h7 : AlphaIrreducible2Modes.m389.check models[1]! input7=true := by
  apply ModeRow.check_shared (columns := Suffix21211.fits)
  all_goals decide +kernel

def input8 : Chunk := ⟨3,
      wordBlock 15 51 0xb4d0d821b942a025614b4716f22f1c6b313a527725084a4696d6424684c109d25acccd42f345e794d02d725ae92ba657615a02f449919622ad4c95a33214ad49791363299c94ad2c62850d0bd25664cac2a226ea53aca75a52c50a321474cf2⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h8 : AlphaIrreducible2Modes.m389.check models[1]! input8=true := by
  apply ModeRow.check_shared (columns := Suffix21211.fits)
  all_goals decide +kernel

def input9 : Chunk := ⟨7,
      wordBlock 15 40 0x858d288d4d129a3869c5e88d81a82b5a992a0e568cc1a990a5414ad496322f226e8d319274e52b4b58a17a4cd52a2a5654b0d171a34566eacdd6261a4ebcb0ca16642ce945730ca61accf5⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h9 : AlphaIrreducible2Modes.m389.check models[1]! input9=true := by
  apply ModeRow.check_shared (columns := Suffix21211.fits)
  all_goals decide +kernel

def input10 : Chunk := ⟨8,
      wordBlock 15 42 0xbd315084c1c9bc94a1a9585854b5556b2c2c6984530aa66a4dac28205340d9629a35aeb2bad4a4421e85a1306a64295052c646e8d3a742f495185454b0d161e375698693af296058650a3a1664cf2⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h10 : AlphaIrreducible2Modes.m389.check models[1]! input10=true := by
  apply ModeRow.check_shared (columns := Suffix21211.fits)
  all_goals decide +kernel

def input11 : Chunk := ⟨9,
      wordBlock 15 52 0x5abb08a2662950836986e85318a6d15030a4414ac2d6584610b1a1784a2395472b2e5accd955040b5d665a282b5290b5321684a8395a33214a1495052b525e44d0ca74e94332a326564cd52a205644b0c9a2934566ea530ca75985910b3a555ccf5⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h11 : AlphaIrreducible2Modes.m389.check models[1]! input11=true := by
  apply ModeRow.check_shared (columns := Suffix21211.fits)
  all_goals decide +kernel

def input12 : Chunk := ⟨10,
      wordBlock 15 47 0xb5161174c84998a5614d861b4c36b26e8530726f24f22a0416152d55858d0bc26154ce29ac46cb14102d7595d2b53210f42d095a256a4b19171136329d394ad4a8c2b2a5868b0f17192e346ea530d275e58650a3a1644aac⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h12 : AlphaIrreducible2Modes.m389.check models[1]! input12=true := by
  apply ModeRow.check_shared (columns := Suffix21211.fits)
  all_goals decide +kernel

def input13 : Chunk := ⟨11,
      wordBlock 15 42 0x13a529435a2b0b1a1784a2395325044a68a9a32f4498a6568cc8528525414b191a19374698c940d295a5ac50a1a50cccd52b2a5868b8d1a29375698693ad296252c6b0d6144428e85910b3a515ccf2⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h13 : AlphaIrreducible2Modes.m389.check models[1]! input13=true := by
  apply ModeRow.check_shared (columns := Suffix21211.fits)
  all_goals decide +kernel

def input14 : Chunk := ⟨12,
      wordBlock 15 45 0x178629526d313a8a818528708821184284858d33526b14dac28205340bcf28235346b5c96ba4cb24c52a0ae1684ad128525c44d8c9ba34e9ca5696b142f495985864b8c971a345268acdd626194ebd0a221674a29⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h14 : AlphaIrreducible2Modes.m389.check models[1]! input14=true := by
  apply ModeRow.check_shared (columns := Suffix21211.fits)
  all_goals decide +kernel

def input15 : Chunk := ⟨13,
      wordBlock 15 48 0x53352b0e579a6f24ea2a50e511cacb96b330566154ce25044a08d4d129a3869850d4bd11b035056a5216a64a83990a5414b19171136326e8d319281a5ac52a326564cd52b2a5868b8c971a375698693aca75a586b0a22515ccf2⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h15 : AlphaIrreducible2Modes.m389.check models[1]! input15=true := by
  apply ModeRow.check_shared (columns := Suffix21211.fits)
  all_goals decide +kernel

def input16 : Chunk := ⟨21,
      wordBlock 15 47 0x5a68bd7435e991a5214bcb1b8c4c22a50d68ac246951730566514d629b585045411a9a3841d0d3a6591435360698a53232c45843d2a0e64294292a0a6e8d3a7295a5ac508d0a8a96192e346eacdd6275a4ebcb0d163aca2c⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h16 : AlphaIrreducible2Modes.m389.check models[1]! input16=true := by
  apply ModeRow.check_shared (columns := Suffix21211.fits)
  all_goals decide +kernel

def input17 : Chunk := ⟨22,
      wordBlock 15 45 0x27aa848929b0ac295a852b0b1556cac2608509308a6d1282353465680b8317a23606a521622ad4c843d306a64295052c646e8d319281a585908d25464cac2a205640aca961a2c3c5c68d159bac5868b1d61444a2b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h17 : AlphaIrreducible2Modes.m389.check models[1]! input17=true := by
  apply ModeRow.check_shared (columns := Suffix21211.fits)
  all_goals decide +kernel

def input18 : Chunk := ⟨23,
      wordBlock 15 44 0x2b0a56a142829105286b15614242a08741298e5accd9584190838a1a95a04c8cb1156a64c8528525414d0ca74e846928665464c2c99585440a8a95902c3c6eb130ca61e4eb2a181431a960586b0a22515cc34⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h18 : AlphaIrreducible2Modes.m389.check models[1]! input18=true := by
  apply ModeRow.check_shared (columns := Suffix21211.fits)
  all_goals decide +kernel

def input19 : Chunk := ⟨24,
      wordBlock 15 46 0xbc34c8229525404bcb2910848d2d6660acda23658a6814d12d74869c5680b8317a24c8cb1156a64c1a285258c8b889a19363298c93a7295a94332a3265615102a225878b8d1a294c349d794b12c3258eb28a6554cc35⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h19 : AlphaIrreducible2Modes.m389.check models[1]! input19=true := by
  apply ModeRow.check_shared (columns := Suffix21211.fits)
  all_goals decide +kernel

def input20 : Chunk := ⟨25,
      wordBlock 15 56 0x2f5d084252195a82f2c6d64db1a6514ce29d2942829435a2ab5556d1426094c72a8e5accc2a99553688d95ad728411083a1a44cb52b405c18bd11b035056a522541cc1a990a50a4b191a194c64a069421a95a94325440a8a95902c345878b8d261e4eb2a182515caab⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h20 : AlphaIrreducible2Modes.m389.check models[1]! input20=true := by
  apply ModeRow.check_shared (columns := Suffix21211.fits)
  all_goals decide +kernel

def input21 : Chunk := ⟨26,
      wordBlock 15 47 0x5e1a6414d5a29525e38bcb1b8c4ee4a1414a1adac84c10a121b04ca29ac450456b9420e869132c8b831b034c52a0ad4a42d4c843c5c44dd1a84352b4b58a11a4a8c98585444b0c971a375898653aca75a50c6b0d2515caa9⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h21 : AlphaIrreducible2Modes.m389.check models[1]! input21=true := by
  apply ModeRow.check_shared (columns := Suffix21211.fits)
  all_goals decide +kernel

def input22 : Chunk := ⟨27,
      wordBlock 15 50 0x14a5cd5a29105620ad41b8c4ea29dc94a1a9905b2ab6b2130427494392d665b1cd62841108321a4434c286a5680d1a1b035290b1156a64a83990a5414b889b195ac508d25464c2c99585454aca971a37589d653ad2860586ab1d65164aab⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h22 : AlphaIrreducible2Modes.m389.check models[1]! input22=true := by
  apply ModeRow.check_shared (columns := Suffix21211.fits)
  all_goals decide +kernel

def input23 : Chunk := ⟨49,
      wordBlock 15 39 0xe289cb15451a8ab5647166630cc61cc655d3a3b91a19d7332e8d6163cd539d8983ab0ab7086e20dd31d075a23d5116a82dd15c157847b183668e610ae18dd54bba9b8e973d3043675a⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h23 : AlphaIrreducible2Modes.m389.check models[1]! input23=true := by
  apply ModeRow.check_shared (columns := Suffix21211.fits)
  all_goals decide +kernel

def input24 : Chunk := ⟨50,
      wordBlock 15 40 0xa0d785773593a6b74d95142ac85d35cd34e1c9c443a74a19d5182e666115c5598c41c21b99074c6ea3288f5505b8c58a1b1836360cd1cc219cd13aaca0874416a8adcf4c20b8d231a6671e⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h24 : AlphaIrreducible2Modes.m389.check models[1]! input24=true := by
  apply ModeRow.check_shared (columns := Suffix21211.fits)
  all_goals decide +kernel

def input25 : Chunk := ⟨52,
      wordBlock 15 37 0x5455611ce1caa8cdcccba358ab3354e76260eae641d465445b8c58a1b3476711608ac119842b86070c4e681d54baac7752eeb2a68d511b8e973cae7a6085c5198d3338ce75a⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h25 : AlphaIrreducible2Modes.m389.check models[1]! input25=true := by
  apply ModeRow.check_shared (columns := Suffix21211.fits)
  all_goals decide +kernel

def input26 : Chunk := ⟨56,
      wordBlock 15 46 0x1da65dacc16b8477095e374cd159acb39938a372c4e58eac8dc32b86b74cae9ae2ce632aee468675cccc22b858f3b13883774743d6a82dcd5ba2b82af0af39a27346eeaddd65103a9a35356a8ae083c10b8d331a7671a⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h26 : AlphaIrreducible2Modes.m389.check models[1]! input26=true := by
  apply ModeRow.check_shared (columns := Suffix21211.fits)
  all_goals decide +kernel

def input27 : Chunk := ⟨57,
      wordBlock 15 42 0x1cc1dcd4b9c58a8318263347144e581cb1d0c6ba69851b30d661ecd34e22308ae163c5598c418d5ba8c77475322a82e15ec50d8d83347674e610ceab1dd5bbaca20b5342a885515b9e58217146628e⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h27 : AlphaIrreducible2Modes.m389.check models[1]! input27=true := by
  apply ModeRow.check_shared (columns := Suffix21211.fits)
  all_goals decide +kernel

def input28 : Chunk := ⟨58,
      wordBlock 15 42 0x318c3b597743521715a6304c68d9b3b368b8a07146e581d15d0c6ba69986734cb1957723433b08ae2acc6219aa5855b883751943d6a645505b9ab857b1b0674e77535346a885515c1078417144634c⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h28 : AlphaIrreducible2Modes.m389.check models[1]! input28=true := by
  apply ModeRow.check_shared (columns := Suffix21211.fits)
  all_goals decide +kernel

def input29 : Chunk := ⟨59,
      wordBlock 15 41 0x670176b2ee86e9662a0c6098cd31b36732cee4c615c513962a18b70cae9a308e632ae221dc8d519ba358ab3354ba8ca1eb5322e6ae15ec50d9c473a730867552eea6a68d511c10d8a33147671a⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h29 : AlphaIrreducible2Modes.m389.check models[1]! input29=true := by
  apply ModeRow.check_shared (columns := Suffix21211.fits)
  all_goals decide +kernel

theorem span385 : AlphaIrreducible2Modes.m385.Ranked models[1]! AlphaPrefixes.p31 6 12 :=
  (((ModeRow.Ranked.leaf (j:=6) (ids:=AlphaPrefixes.p31) input0 (by decide +kernel) h0).append ((ModeRow.Ranked.leaf (j:=7) (ids:=AlphaPrefixes.p31) input1 (by decide +kernel) h1).append (ModeRow.Ranked.leaf (j:=8) (ids:=AlphaPrefixes.p31) input2 (by decide +kernel) h2))).append ((ModeRow.Ranked.leaf (j:=9) (ids:=AlphaPrefixes.p31) input3 (by decide +kernel) h3).append ((ModeRow.Ranked.leaf (j:=10) (ids:=AlphaPrefixes.p31) input4 (by decide +kernel) h4).append (ModeRow.Ranked.leaf (j:=11) (ids:=AlphaPrefixes.p31) input5 (by decide +kernel) h5))))

theorem span389 : AlphaIrreducible2Modes.m389.Ranked models[1]! AlphaPrefixes.p32 0 24 :=
  (((((ModeRow.Ranked.leaf (j:=0) (ids:=AlphaPrefixes.p32) input6 (by decide +kernel) h6).append ((ModeRow.Ranked.leaf (j:=1) (ids:=AlphaPrefixes.p32) input7 (by decide +kernel) h7).append (ModeRow.Ranked.leaf (j:=2) (ids:=AlphaPrefixes.p32) input8 (by decide +kernel) h8))).append ((ModeRow.Ranked.leaf (j:=3) (ids:=AlphaPrefixes.p32) input9 (by decide +kernel) h9).append ((ModeRow.Ranked.leaf (j:=4) (ids:=AlphaPrefixes.p32) input10 (by decide +kernel) h10).append (ModeRow.Ranked.leaf (j:=5) (ids:=AlphaPrefixes.p32) input11 (by decide +kernel) h11)))).append (((ModeRow.Ranked.leaf (j:=6) (ids:=AlphaPrefixes.p32) input12 (by decide +kernel) h12).append ((ModeRow.Ranked.leaf (j:=7) (ids:=AlphaPrefixes.p32) input13 (by decide +kernel) h13).append (ModeRow.Ranked.leaf (j:=8) (ids:=AlphaPrefixes.p32) input14 (by decide +kernel) h14))).append ((ModeRow.Ranked.leaf (j:=9) (ids:=AlphaPrefixes.p32) input15 (by decide +kernel) h15).append ((ModeRow.Ranked.leaf (j:=10) (ids:=AlphaPrefixes.p32) input16 (by decide +kernel) h16).append (ModeRow.Ranked.leaf (j:=11) (ids:=AlphaPrefixes.p32) input17 (by decide +kernel) h17))))).append ((((ModeRow.Ranked.leaf (j:=12) (ids:=AlphaPrefixes.p32) input18 (by decide +kernel) h18).append ((ModeRow.Ranked.leaf (j:=13) (ids:=AlphaPrefixes.p32) input19 (by decide +kernel) h19).append (ModeRow.Ranked.leaf (j:=14) (ids:=AlphaPrefixes.p32) input20 (by decide +kernel) h20))).append ((ModeRow.Ranked.leaf (j:=15) (ids:=AlphaPrefixes.p32) input21 (by decide +kernel) h21).append ((ModeRow.Ranked.leaf (j:=16) (ids:=AlphaPrefixes.p32) input22 (by decide +kernel) h22).append (ModeRow.Ranked.leaf (j:=17) (ids:=AlphaPrefixes.p32) input23 (by decide +kernel) h23)))).append (((ModeRow.Ranked.leaf (j:=18) (ids:=AlphaPrefixes.p32) input24 (by decide +kernel) h24).append ((ModeRow.Ranked.leaf (j:=19) (ids:=AlphaPrefixes.p32) input25 (by decide +kernel) h25).append (ModeRow.Ranked.leaf (j:=20) (ids:=AlphaPrefixes.p32) input26 (by decide +kernel) h26))).append ((ModeRow.Ranked.leaf (j:=21) (ids:=AlphaPrefixes.p32) input27 (by decide +kernel) h27).append ((ModeRow.Ranked.leaf (j:=22) (ids:=AlphaPrefixes.p32) input28 (by decide +kernel) h28).append (ModeRow.Ranked.leaf (j:=23) (ids:=AlphaPrefixes.p32) input29 (by decide +kernel) h29))))))


end Seven.GateBits.AlphaIrreducible2Rows7
