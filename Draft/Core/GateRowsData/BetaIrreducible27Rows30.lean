module

public import Draft.Core.GateRowsData.Suffix311111
public import Draft.Core.GateRankedSpan
public import Draft.Core.GateRowsData.BetaIrreducible27Modes
public import Draft.Core.GateRowsData.BetaPrefixLists

@[expose] public section

/-! # Scalar-representative centre-word blocks -/

namespace Seven.GateBits.BetaIrreducible27Rows30

def input0 : Chunk := ⟨49,
      wordBlock 18 60 0x1152c45ad1234048d21256c499084a0212f6872b61cd08734a1d94889c222f688e822a898aa862ca58b2b62da5909c2428092a264aca932ae4cd2a417a906ea41da90eea446e9440a52a29caca734a9d12a8176a076a847aa4c8a9402a501ab192c0abb046ec12bb11a2ccea06640236008e80295810bc044c8116a21cac90bc24a8ba447ac4c8 ++
      wordBlock 18 45 0x4850b3444126609504299d10dce126684e821ba4873aa2a8c8aa622a9b8aa722aa3a511a9c55a71829c62a71969c6aa744ea46da9236ada4b1116c509b344c136004e8015ac056b418d606460195b08e9023a5095202549096b4291810bc84370113a04549⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h0 : BetaIrreducible27Modes.m1066.check models[3]! input0=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input1 : Chunk := ⟨50,
      wordBlock 18 60 0x123484992848da128084a1a12f484bda1a1e870b61ca88734a1cd587652223688a8222f588bda2a218ad862ba18b0962c2d8b2962cad908da42b090bca4a8992b264aca930b6902ea42ba911ba52a29500a54a29cd2a76529daca8076a119a9336a501ab396c0abb046ec12bb1222c4a8b1326c4cdb36a819580a5604548873522a1992a2ea0f5 ++
      wordBlock 18 53 0x13a28758a2b9c93346c031b3346cd11092b4437312608499a8489a12a684b9a1daa8aa222aa08ab322b5c8b5922da490bd69ceaa9216a488a9236a508ab296ada4b00d6c0b3b03c6c509b3442cd1304d801364052a018d60646019500656c199208e9024c90952025490a4604370112a045491152c45a9⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h1 : BetaIrreducible27Modes.m1066.check models[3]! input1=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input2 : Chunk := ⟨51,
      wordBlock 18 60 0x12348495a1264e12f68686e1b5c870aa1c2d8734a1cec8765222358898222e088bd222f68a86e2b598ad862ba18b0962da5908ca4233909c242f290bda4a0b92b264aca930ae4c2d9334a4ceaa417a9076a446e911da44ba9468a54a29cd0a74429daca8076a076a84d6a4c8ab696c076b046ec1abb11a2c4c9b1422cc6a0634042f0a8476c4c8 ++
      wordBlock 18 60 0x8ae724d93b33441260053b8185006160199b089d8237408e8c28580a674490312440499b8499a12e68a9822b5c8b5922da490b024b4aa50b69446a71829c62a76aaa05ea9422ada4b01bac0f1b133acd10b344c136404e9014e806358191806648199308980236408e9023a50932024c90952425ad0a46042701132444e81152445a9116b448d0 ++
      wordBlock 18 4 0x93644254c121421d62⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h2 : BetaIrreducible27Modes.m1066.check models[3]! input2=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input3 : Chunk := ⟨52,
      wordBlock 18 60 0x952025ad0a4604370112a04549116ac45ad1256c49921264e12808686e1b5c870aa1ca8888d2223688a0222a088ac22a1b8a8722a898aa862b618b0962da5908ce428090ac24a8992d2e4c2d932ae4daaa40ba906ea52a29528a71529c64a744aa01da80d6a073a84d6a505ab192ada5b00cec076b02aec11bb12202360115221a1ca8476c073 ++
      wordBlock 18 54 0x84e88485386d824d93a8172a40db34441266089d0258509634295e0a67449101244c49821266e126684a821b5e872ae1d92889da2a648aa222a988aa822b5c909da4b8ba41ae9446a764a9daaa817aa488b00bac0b3b1226c4a9b1436c529b3454136004d9814a806440191806540195e06648199308d902366⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h3 : BetaIrreducible27Modes.m1066.check models[3]! input3=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input4 : Chunk := ⟨53,
      wordBlock 18 60 0x12348495b126404992848da128084a121a1b8687a1ca88734a2234888da22b088e822a1b8a8722b618b2b62da5908ce427090a0242b090bca4a0b9286e4a8892b264aca92d2e4c2b932b64daaa40ba905ea41ba94a8a71529caca734a9d94a81cea0f1a9326ac64ab696c06bb01d6c488b12a2c4c9056a0199008e821cac87352a075ab196c073 ++
      wordBlock 18 48 0x1214c48d18758a4cd193642ccd109234299d84e821cea876aa2a888aa622b5c8b0922ca48b5929c50a71569c60a73aaa09da91b6a48dab392ada1b03c6c48d04d9813a004e9018d2065681992089c022f408d9023660952429590a660427010bc844a8113244549116a445ad⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h4 : BetaIrreducible27Modes.m1066.check models[3]! input4=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input5 : Chunk := ⟨54,
      wordBlock 18 60 0x96b42998109c04488112a044c9113344588116ac45ad12640499284bda1a1b86a721c2a888d622f68a86e2aa18ab262c258b2962cad8b3964233909c2428090bda4a0b92a264ac9932b6902ea446e9440a52a29c54a71929c6ca744a9d15a8076a05da83c6a0f6a846ea4cdab696c075b046ec133b1222c4a8b132415a8066421caca81d6a11d ++
      wordBlock 18 48 0x1214048d18aa7a4cd1053b8191b0660028400a67444891244c491b1260e122684a9a12c684b9a1a9886a7a1d92876aa228688ad22a608aa322a988b2922da492e2e4cd5a71429c60a9222a48dab4b6c0f1b0476c48904e8013a4052a018d606648199308980227008e9024c9⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h5 : BetaIrreducible27Modes.m1066.check models[3]! input5=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input6 : Chunk := ⟨55,
      wordBlock 18 60 0x1256e123484a1a12f68686e1c14872b61cd2873562235888da227088bda2a1b8a8722a998b2964233908da427090bca4a1b92a264ac992b2a4c2b932b6902ea417a90aea44ba9468a54029528a71529c64a71b29cd0a734a9cd5a744aa01da80d6a076a83daac64ab396c06bb01dac0f5b1326c4cdb1402ccd2b34a818d008bc042f0b01cec4c8 ++
      wordBlock 18 59 0x24c1109530289d1214e2a0ca81701260051a0248d092b4284010dcc4468112b4454e1250c495384a9a12e68759222858a9922b5c8b5924a8e932a69c60a718aa09da82d6a489a9422ac63ab296c0f1b046ac489b1236c4a9b34401366053a0191006460195b08980227008d9824c80932424cd0a460295b109c042f21132444cd113a048d0⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h6 : BetaIrreducible27Modes.m1066.check models[3]! input6=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input7 : Chunk := ⟨98,
      wordBlock 18 60 0x6a865aa636a991aa896aa65aaa1700cdc076702b9c1ad7210dc99372a25cb4b72e2e902ea41ba911ba44769c2ca71529c6ca744aa01da81daa0f1a846ea4c9a9336ac64ab396ada5b00aec033b03d6c4c9c40bb10adc4d931366c5b5b1712c5d5b201dc8277211bc857b2364d00cf4133d05cf4632d1a27470ad1c4990aea8476c073c42bb211d ++
      wordBlock 18 56 0x66e89c031a8072ccd1c40ab274c646a99856665799b9b66e8daa1c6ad71ab647214dc91372d6dcb9ba70aa9d92a76b6a48da9436acedab6b6c46bb142ec52bb16aeccedb364b1266c4a9b1346c5bdb2019c89d322a5c8ad72305c8dd32636c9ddb4631d19db46c9d1bc746f6d1dd9902e66649999366871a01d680d5a076⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h7 : BetaIrreducible27Modes.m1066.check models[3]! input7=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

theorem span1066 : BetaIrreducible27Modes.m1066.Ranked models[3]! BetaPrefixes.p331 27 35 :=
  ((((ModeRow.Ranked.leaf (j:=27) (ids:=BetaPrefixes.p331) input0 (by decide +kernel) h0).append (ModeRow.Ranked.leaf (j:=28) (ids:=BetaPrefixes.p331) input1 (by decide +kernel) h1)).append ((ModeRow.Ranked.leaf (j:=29) (ids:=BetaPrefixes.p331) input2 (by decide +kernel) h2).append (ModeRow.Ranked.leaf (j:=30) (ids:=BetaPrefixes.p331) input3 (by decide +kernel) h3))).append (((ModeRow.Ranked.leaf (j:=31) (ids:=BetaPrefixes.p331) input4 (by decide +kernel) h4).append (ModeRow.Ranked.leaf (j:=32) (ids:=BetaPrefixes.p331) input5 (by decide +kernel) h5)).append ((ModeRow.Ranked.leaf (j:=33) (ids:=BetaPrefixes.p331) input6 (by decide +kernel) h6).append (ModeRow.Ranked.leaf (j:=34) (ids:=BetaPrefixes.p331) input7 (by decide +kernel) h7))))


end Seven.GateBits.BetaIrreducible27Rows30
