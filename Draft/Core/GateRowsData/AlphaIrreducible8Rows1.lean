module

public import Draft.Core.GateRowsData.Suffix211111
public import Draft.Core.GateRankedSpan
public import Draft.Core.GateRowsData.AlphaIrreducible8Modes
public import Draft.Core.GateRowsData.AlphaPrefixLists

@[expose] public section

/-! # Scalar-representative centre-word blocks -/

namespace Seven.GateBits.AlphaIrreducible8Rows1

def input0 : Chunk := ⟨22,
      wordBlock 15 60 0x2f205e88c0d190332206830d0f1a2334686c0cd8d1b1c37186e80dd1201e405680d503aa26046c0983933a26754e909d314082818503ca0c9422a8505290a5416112c6c5a98b55600f402b806b087a110422c85090a16242c48894692a2260acc2a990b3230b191ba3503508d25464c2c ++
      wordBlock 15 19 0x64193b0295d805902b22564aa098204478a8195062a1056a0b83170e2e205c54b99178e⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h0 : AlphaIrreducible8Modes.m851.check models[1]! input0=true := by
  apply ModeRow.check_shared (columns := Suffix211111.fits)
  all_goals decide +kernel

def input1 : Chunk := ⟨23,
      wordBlock 15 60 0x2b5056b0b0716112c6258d0b8817902f2a6440d061a1e34466c30d8e1b8c374080ad03aa15e44e88d8130726114c5298d1328a7484e98a04140f2845508ca1414a1a94852a0a565614ac4558c6b1b200f4035845908d61424285854110a6242c488982b30aca14950534329d39421c234 ++
      wordBlock 15 16 0x2e6a5e80bd61905322a6461635ad519539329480f1035283250acac415a0⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h1 : AlphaIrreducible8Modes.m851.check models[1]! input1=true := by
  apply ModeRow.check_shared (columns := Suffix211111.fits)
  all_goals decide +kernel

def input2 : Chunk := ⟨24,
      wordBlock 15 60 0x2b4056a0b1a97062e1c5c40b99178e2f2c6068c88199034346c30d889b1c363c6e80dd1203542bc891930726114c529945338a6754e949d313b128105032a115423295952bcb11562aad5a803d00d6110423084650a1215642b48853305660d4c22991850a4b191a195034a56a5464cac ++
      wordBlock 15 15 0x6838dc729555aa300ba05642a288112a8661410352a025418a841588⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h2 : AlphaIrreducible8Modes.m851.check models[1]! input2=true := by
  apply ModeRow.check_shared (columns := Suffix211111.fits)
  all_goals decide +kernel

def input3 : Chunk := ⟨25,
      wordBlock 15 60 0x2b505838b14970e2e205c54bc7179632066440d0d1a1e34466c0cd8d1b1e37406e89015a26046c09839308a6514ce29d213a8a762503ca0ad41928505290a5414acac6058c6b5556ad2d63803d00ae055c22084610a0e214c4859435287a541cc229855321665594292a0a58c940d2843 ++
      wordBlock 15 24 0x374ca5094a2a95d5820b141635ad61891b2846518ca3294672a2a54d4aa29833323488f14192a065418a841588⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h3 : AlphaIrreducible8Modes.m851.check models[1]! input3=true := by
  apply ModeRow.check_shared (columns := Suffix211111.fits)
  all_goals decide +kernel

def input4 : Chunk := ⟨26,
      wordBlock 15 60 0x28105064a1415012a0c56acad616312c685c18b8717322f1c5e58c8d1a1e344668d0d819b0c36226c70dc6201e44688d8130726114c5299453a4274c4ea29d893b928105032a50d4a829595852b0ad631ad5a803d08821164284885312a650e4a99995450a4b889ba35086a5696b14234 ++
      wordBlock 15 21 0x226358a0b5660174034815302b214142a2856512062464a189545305260ccc239850407888f11ab⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h4 : AlphaIrreducible8Modes.m851.check models[1]! input4=true := by
  apply ModeRow.check_shared (columns := Suffix211111.fits)
  all_goals decide +kernel

def input5 : Chunk := ⟨27,
      wordBlock 15 60 0x2b1056a0ad616342c6a5cc8bc8179532066440c8d199034686c0cd889b1a37186e8103aa23444c089d11b026344cea9d213a5274c4ea29d89408284550a0a50d4a8295958aab1b16aaad63806b02ae11ac28485411216545caa3982b32166464ca299565414b889b195858b58a11a4c2c ++
      wordBlock 15 21 0x1788303080b11b1a81552ab00b20564218854710a2216448d8d152862550caa2206a50d4a949585⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h5 : AlphaIrreducible8Modes.m851.check models[1]! input5=true := by
  apply ModeRow.check_shared (columns := Suffix211111.fits)
  all_goals decide +kernel

def input6 : Chunk := ⟨49,
      wordBlock 15 60 0x7322e655d2cba837516ee45ecad05ea0e943ce87a5246a5e95106a3ad4cca99d540ea8356ceb8c77196e665cecba0b74b304760aec16b845708d612bc2b585770b1e283c50b8c0f1826305c6698d8b1b1e4a9cd0d9aa73596715cec59dcb5b1b0756156e10dc41d11ea88b745708f6306 ++
      wordBlock 15 19 0xe97ac8f5c61ba578ad71bae4abce299cd348f6b5a6152c6a5a54b845708ce219c4d38ab⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h6 : AlphaIrreducible8Modes.m851.check models[1]! input6=true := by
  apply ModeRow.check_shared (columns := Suffix211111.fits)
  all_goals decide +kernel

def input7 : Chunk := ⟨50,
      wordBlock 15 60 0x7134e669d313a88751cee81dd13da2a0bd418e835d074a19d43ae87a511da25744d6a21d446a8c15332a675503aa0d5422b3956ceb8c1718ee365cccb9d97442e96608ec15982d708ae12bc2eb8a171566304c6218c7b19a6374ca919a1b3596710ce90e10dcc83a6375195417183668e ++
      wordBlock 15 25 0x35a0a9d754af1a86365ce299cd33aae774d291a56358e6b48d6b8c1ad8393074690ae119c28385a70e4e209c433888⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h7 : AlphaIrreducible8Modes.m851.check models[1]! input7=true := by
  apply ModeRow.check_shared (columns := Suffix211111.fits)
  all_goals decide +kernel

def input8 : Chunk := ⟨52,
      wordBlock 15 60 0x732ae669d2cba627510ea39d4cbb8c7722ee6682f5074a1e543d288cd11aa48d498293a52f4a88d5182a34d475a99953a6a8cd529b88b7182e32dc6cb9997346e715cecba23746b04f60a9c15982bb0ad6285c5598c1319a6362c90b9a33354e732cea39d8b5a63075a0eb5117143668e ++
      wordBlock 15 22 0x34a8e372d10ba223488e919613cc6558cf31ae6740d115a4435a9708ae141c2d38727104e219c4d3991⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h8 : AlphaIrreducible8Modes.m851.check models[1]! input8=true := by
  apply ModeRow.check_shared (columns := Suffix211111.fits)
  all_goals decide +kernel

def input9 : Chunk := ⟨56,
      wordBlock 15 60 0x6352c6b1ad4b882710ae269c55b9917326e655ccd3a837718ee45dd13da27b59433a87950f3a1e9446a88ed2f4a999533aa74d4f5aa075b3ab68d903b99973b308ae135c29d85670ad6163c2eb8a0f142e303c60b8d9b1ba6485cd159acb38ae74ccec59dcb5acb0ab77475416e6ae0ab ++
      wordBlock 15 37 0x531ab9c38aa98ccb1a66956e619ccb3b9c7b22f6a68665303aa1b7396e74dd2bc2cd85cb1516332c66b8dd7255e6b5cee9a4574ace95ed607ac6b5a5eb5ad6bdad898cf31a3⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h9 : AlphaIrreducible8Modes.m851.check models[1]! input9=true := by
  apply ModeRow.check_shared (columns := Suffix211111.fits)
  all_goals decide +kernel

def input10 : Chunk := ⟨57,
      wordBlock 15 60 0xd691ad735b0309e616ac68da42b4887104e215c4338887134e60dcd5ba8e7718f6b2875d0f2a1e743d288ed2f4a999533aa8456f2b1a17332e685ce2c15982bb05ae115c26b853b0aee285c5418ab315a6304c60b8cd31b1e366ca919acb3886715d6c6c6add463ba3aa0b8a1b1b0674e ++
      wordBlock 15 36 0x7941631b5ac309a634cd2a1ad5b996733cf289ed5d11ca5c15382a75d51daa5154d6e755d0cc1658a0b1596350c90d95833516734cead9d9b3ba6905d291a5434ac6b1c⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h10 : AlphaIrreducible8Modes.m851.check models[1]! input10=true := by
  apply ModeRow.check_shared (columns := Suffix211111.fits)
  all_goals decide +kernel

def input11 : Chunk := ⟨58,
      wordBlock 15 60 0xd20ba4574ace95ed639ad81856319e6352c6b9a42b5a9710ae2adcc8b9957510ee45dccbcaca1e74476a66d4cea9eb5b46c685910ba0b82a705660b5c22b84d70bae283c5418ab315a6304c60b8c431a36485cd119a33388674cd107ad335acb0ab7106ea3287ad505b9ab74570af6360 ++
      wordBlock 15 31 0xe2d75ac399e7b23438e88e52e0a6094c1699a54c6a9975382a745528b20b6462e69dce0b9c773a6e865d1cc25984d32b06714ce699d433b36774⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h11 : AlphaIrreducible8Modes.m851.check models[1]! input11=true := by
  apply ModeRow.check_shared (columns := Suffix211111.fits)
  all_goals decide +kernel

def input12 : Chunk := ⟨59,
      wordBlock 15 60 0xd639ad6b5af6b62613cc2b1857319e6352d221a54b5a97104e219c44389a7322e655d443b917732ee85e563d95a19d43568795119a98b533aa74d501aa536342c8d5cd1ba2382a7056611ac29d85670ad615dc5098ad31826334c6c59a333596751cec5a56b5acba8ca1eb53230af6286 ++
      wordBlock 15 38 0x34a8b1a5733cea19e5552e0a5eb4c1299a54c6a9e15432a9656d0b1ab63cae705ce5ba057412e866132c5658c0b1b2e4a8c95995332ace6aece299cd33ba6882d223a4674aceb1a⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h12 : AlphaIrreducible8Modes.m851.check models[1]! input12=true := by
  apply ModeRow.check_shared (columns := Suffix211111.fits)
  all_goals decide +kernel

def input13 : Chunk := ⟨60,
      wordBlock 15 60 0x613cc2a58d1b4886952e215c4338887156e64dccab99a7506ea21d473a997744f68a86ad0f2a1e74476a66d4f5aa075b3ab68d903b9a1734704f60a9c15d845708d612bc26b856b0b1e283c5418c0f182e362c6c7921738ae732cec59dcb5b1b0ab6356e20e87ad4c8aa0b7357143668e ++
      wordBlock 15 36 0x6b3ad63698ad31ab1e79ac1dc5bb9a7b554b4297054c6a9975382a86d51daa575b42c68d8f2b99173a6e95e2aec56b8c57199635ac6eb92072546913d607ad6b5b1308e⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h13 : AlphaIrreducible8Modes.m851.check models[1]! input13=true := by
  apply ModeRow.check_shared (columns := Suffix211111.fits)
  all_goals decide +kernel

def input14 : Chunk := ⟨61,
      wordBlock 15 60 0x6346c6b18d734886952e209c44389a7156e64dcd5ba887516ee3286750f3a1e9446688d52f4a99d53a6a80d519aa536342e665cd0b9a373b2e88dd14c15382b308ce14ec2b5858f141e284c5418ab319a6346c6bd8d8b1b1e374cd119a2b354e74ccec59dcb58ceb4c6356e20ea64615e ++
      wordBlock 15 33 0x358c7944f2aa96352e0a9875382a7a5504ada16346c88dce0b9c7740ae94e111c26585cf15162b2c60592b335a6714ce699d5b4816919d623ad6b5b1319e⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h14 : AlphaIrreducible8Modes.m851.check models[1]! input14=true := by
  apply ModeRow.check_shared (columns := Suffix211111.fits)
  all_goals decide +kernel

def input15 : Chunk := ⟨62,
      wordBlock 15 60 0x7110e269cc9b99a7356ea0dd443a8b7744f2b2879d119a23b5336a7ad501aa075422a8cd529b221738ae82dd10ba23746b054e0acc16b8457095e135c2b5858f0bae285c5418ad3181e304c6698d8b1b1e374c90b92232a46688cd659c4338ae751d107ac675a630ab7106ee8e87adcd5 ++
      wordBlock 15 30 0x1e50d2d3a5c4c695c40d304a66953aea9658f2ba1974a71966332c959958338a6734cea19dd3588eb5ad6c2c2a585631a36910d2a5c413885⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h15 : AlphaIrreducible8Modes.m851.check models[1]! input15=true := by
  apply ModeRow.check_shared (columns := Suffix211111.fits)
  all_goals decide +kernel

def input16 : Chunk := ⟨70,
      wordBlock 15 60 0xd635ad2f5ad6b62616ac68d8d631ae648cd115c22b8467104e269c55b99374b2e985d45bb8c7b59417a88ad11aa48d4c1aa20d446a8d3540ec81d91ab88b7196e8a611ac29d85670ad615dc6078c1318f6362c6c79acb3836715ce659d2b441eb59d6c6c1d5855b1aba23d5117055e306 ++
      wordBlock 15 41 0x388a74bcea8a834d10ea4eb4c1699a5459a8c35196a38d50daa3d54b2c815915b8a37186e865d2bc26985cb15162b5c62b8c731996375c91b92af2a6e6b5ce199c533b0e771d227a4574ace95e⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h16 : AlphaIrreducible8Modes.m851.check models[1]! input16=true := by
  apply ModeRow.check_shared (columns := Suffix211111.fits)
  all_goals decide +kernel

def input17 : Chunk := ⟨71,
      wordBlock 15 60 0x616ac6558d73445690ad221c22b850710ae221cc1b99a7356e981d443b8c7740ee89e563da2a0e9446a9305274a60d51d6a81d506aa117116e305c65ba29746b05660b5c2578ab315a6303c63d8cd32a4668cce0d9c3b38ae732ce919d33488691a60eae641d46511ea88b74571836360 ++
      wordBlock 15 26 0x18d33996733cf23282ed244a8d154aec8f610ec2658c5b1996350c6eb92b335a6755cec19dd3442e950d691ad7183a30ac⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h17 : AlphaIrreducible8Modes.m851.check models[1]! input17=true := by
  apply ModeRow.check_shared (columns := Suffix211111.fits)
  all_goals decide +kernel

def input18 : Chunk := ⟨72,
      wordBlock 15 60 0xd638c2b185ab195648cd115c233850710ae221ccaba5974c2ea21dd03caca0bd418e835d074a23b4982a21d460a8d351d6a845c63b8d97416e8860acc16b853b0b1e284c50b8a831566310c68d8d7b1b36374c9119a233886751d221ad335b1b0757086e641d31ba8ca88b74570af674e ++
      wordBlock 15 27 0xc1c5ad639987918f682838d11ca6094c16a38d50caa3b7146e34dd1cc6a192b335a6714ce699d9b3b8e775d22ba5234a86959⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h18 : AlphaIrreducible8Modes.m851.check models[1]! input18=true := by
  apply ModeRow.check_shared (columns := Suffix211111.fits)
  all_goals decide +kernel

def input19 : Chunk := ⟨73,
      wordBlock 15 60 0xd6bcc2a585631ae648cd115a54b845708ce209c4d399a74c2ea65dd03ba27958f68a82f5119a2354c1aa34d475aa035422a8cdc45b8ab7442e88dd2cc15382b308ce14ec2b5857715662b4c6218c7b1b16374cd159a33354e6b2ce219c5b3a66762d220c1d5cc83a8ca0eb511708f674e ++
      wordBlock 15 28 0xd2a2c6a9d423da0a4cd49d698f5334a8b35186a38d50cb223647ae94e134c6658d971bae4acca9b9cd33ba6882d2b3a57b588eb4e⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h19 : AlphaIrreducible8Modes.m851.check models[1]! input19=true := by
  apply ModeRow.check_shared (columns := Suffix211111.fits)
  all_goals decide +kernel

def input20 : Chunk := ⟨74,
      wordBlock 15 60 0xd291a56758f6b48d6b5ad875b130b5635cce81a42b882710ae269c55b99a7486e965d303a8b7744f68a831d073a23b44ae89ad260a60d510ea305469aa075422e305c63c16b845708d612bc2b38a0f181e363ca919acb3886732ce919d8b3b930ab7086e20dcc85505ba2b82af08f6306 ++
      wordBlock 15 35 0xe165c4539aa7482ee69dd33da0a0d341c6938531ea8e35476a95d535aca3640ac8adc51b8c371a6e8edd2ac265858b155e2b5c62b8c5b1996372c6eb95673aae761⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h20 : AlphaIrreducible8Modes.m851.check models[1]! input20=true := by
  apply ModeRow.check_shared (columns := Suffix211111.fits)
  all_goals decide +kernel

def input21 : Chunk := ⟨75,
      wordBlock 15 60 0xd691ad89854b0ac6358d2a5c2838827134e64dcd5ba4374b2e985dc63caca0d741ce88d5260a60d5106a21d460a8d3540ec8d5c60b8c77446e8a60a9c1598467095e159c2b5858f14262b4c6078c1319a6362c6c78dd334666b2ce0d9c5b3a4674cd2b5ac658d5b8437519447b08f6360 ++
      wordBlock 15 35 0xd631a4634ac7164ee99e513da3a21d498e9385303a6695166a38550caa1d640ac835911b23d740ae8660b2c22d84cb1516332c6e592b338a6734cee9a4474aceb11⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h21 : AlphaIrreducible8Modes.m851.check models[1]! input21=true := by
  apply ModeRow.check_shared (columns := Suffix211111.fits)
  all_goals decide +kernel

theorem span851 : AlphaIrreducible8Modes.m851.Ranked models[1]! AlphaPrefixes.p32 11 33 :=
  (((((ModeRow.Ranked.leaf (j:=11) (ids:=AlphaPrefixes.p32) input0 (by decide +kernel) h0).append (ModeRow.Ranked.leaf (j:=12) (ids:=AlphaPrefixes.p32) input1 (by decide +kernel) h1)).append ((ModeRow.Ranked.leaf (j:=13) (ids:=AlphaPrefixes.p32) input2 (by decide +kernel) h2).append ((ModeRow.Ranked.leaf (j:=14) (ids:=AlphaPrefixes.p32) input3 (by decide +kernel) h3).append (ModeRow.Ranked.leaf (j:=15) (ids:=AlphaPrefixes.p32) input4 (by decide +kernel) h4)))).append (((ModeRow.Ranked.leaf (j:=16) (ids:=AlphaPrefixes.p32) input5 (by decide +kernel) h5).append ((ModeRow.Ranked.leaf (j:=17) (ids:=AlphaPrefixes.p32) input6 (by decide +kernel) h6).append (ModeRow.Ranked.leaf (j:=18) (ids:=AlphaPrefixes.p32) input7 (by decide +kernel) h7))).append ((ModeRow.Ranked.leaf (j:=19) (ids:=AlphaPrefixes.p32) input8 (by decide +kernel) h8).append ((ModeRow.Ranked.leaf (j:=20) (ids:=AlphaPrefixes.p32) input9 (by decide +kernel) h9).append (ModeRow.Ranked.leaf (j:=21) (ids:=AlphaPrefixes.p32) input10 (by decide +kernel) h10))))).append ((((ModeRow.Ranked.leaf (j:=22) (ids:=AlphaPrefixes.p32) input11 (by decide +kernel) h11).append (ModeRow.Ranked.leaf (j:=23) (ids:=AlphaPrefixes.p32) input12 (by decide +kernel) h12)).append ((ModeRow.Ranked.leaf (j:=24) (ids:=AlphaPrefixes.p32) input13 (by decide +kernel) h13).append ((ModeRow.Ranked.leaf (j:=25) (ids:=AlphaPrefixes.p32) input14 (by decide +kernel) h14).append (ModeRow.Ranked.leaf (j:=26) (ids:=AlphaPrefixes.p32) input15 (by decide +kernel) h15)))).append (((ModeRow.Ranked.leaf (j:=27) (ids:=AlphaPrefixes.p32) input16 (by decide +kernel) h16).append ((ModeRow.Ranked.leaf (j:=28) (ids:=AlphaPrefixes.p32) input17 (by decide +kernel) h17).append (ModeRow.Ranked.leaf (j:=29) (ids:=AlphaPrefixes.p32) input18 (by decide +kernel) h18))).append ((ModeRow.Ranked.leaf (j:=30) (ids:=AlphaPrefixes.p32) input19 (by decide +kernel) h19).append ((ModeRow.Ranked.leaf (j:=31) (ids:=AlphaPrefixes.p32) input20 (by decide +kernel) h20).append (ModeRow.Ranked.leaf (j:=32) (ids:=AlphaPrefixes.p32) input21 (by decide +kernel) h21))))))


end Seven.GateBits.AlphaIrreducible8Rows1
