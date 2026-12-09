module

public import Draft.Core.GateRowsData.Suffix311111
public import Draft.Core.GateRankedSpan
public import Draft.Core.GateRowsData.BetaIrreducible27Modes
public import Draft.Core.GateRowsData.BetaPrefixLists

@[expose] public section

/-! # Scalar-representative centre-word blocks -/

namespace Seven.GateBits.BetaIrreducible27Rows29

def input0 : Chunk := ⟨27,
      wordBlock 18 60 0x4b0952c2d4b1912d64518c54636519c146ca5206d4840530ad4c6a641d9909e642b5915e664619a1c68075a035681d9a09d6a161a9186a865aa996aa85c02b700cdc06b701d9ca8972d2e901ea41ba912ea510294e8a54a29c54a71929cd2a7356a01da847aa4c8a9336a500ab396c0f2b1326c4cdb13a2c508b14a14672642b9c073a83d6c4c8 ++
      wordBlock 18 49 0x1aa0c66d99c0317204d1c624744926094b18d470a5234149105250d4953534499842661499a60669999b6468579aa1c6a999ab5c6ad91c910a718a9ceaa9236a508ab2b6c0f1b1236ccadb3441161645c591756463411910465791c14470b51c6c498d92670499d928194a0752918⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h0 : BetaIrreducible27Modes.m1066.check models[3]! input0=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input1 : Chunk := ⟨42,
      wordBlock 18 60 0x932425ad0a56c42f61132444cd116ac45ad1256c49921264e128684bda1a1e86d721c2a870b61cd5888d222368a86e2a1c8a8862a998aa862c258b2962ce58b6964232908ce42f692a264ac992d2e4c2d932b6902ea417a906ea41da90aea44769c54a71b29cd5a744aa01da80d6a076a846ea135ab192ada5b00aec0f6b04cec4c9a8476c073 ++
      wordBlock 18 60 0x8708a2a0c93346a05cb00c6ccd1053b8191b0666c2264089d023a30923424ed0a67443731122444ce1153849131246c49838499a12a684b9a1d92876aa22668a9922b5c8b2a62d6490a1a4ace92e2e4d92a446a91aba764a9daaa9226a48da9436ac63b00cac06eb1226c4a9b142ec50d04d9815ad06358195e06648199308bd422f608d9023a5 ++
      wordBlock 18 7 0x24c1104e88146e06608254c1214c48d1⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h1 : BetaIrreducible27Modes.m1066.check models[3]! input1=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input2 : Chunk := ⟨43,
      wordBlock 18 60 0x84a02128484bda1a1b872b61cd08734a1d94888d22236889c222e088bda23a08a86e2a1c8b6964233909c2428090ac242f290bda4a0b92a224aca92d2e4c2b932b6902ea41ba90eea44ba94a8a54a29c54a72b29cd2a744a9d94a8176a073a81daa11ea9116a4c8ab192ada5b01aec075b33aacd2a056a042f0116a21cac90bc2911eb01cec4c8 ++
      wordBlock 18 51 0x48539304c248d0a67442731210c495384e821a98873aa1d648889a2a988ad722b638b2922d64a541a9c55a71829c62a91b6a48db046ac4ce04d9813a004e9015ac056b418d606460195b06578226008bd8236408d9823a40932029180a56c2998109c042f2113a04588116b448d0123484990⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h2 : BetaIrreducible27Modes.m1066.check models[3]! input2=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input3 : Chunk := ⟨44,
      wordBlock 18 60 0x11524454b116b4499084a02128484a1a1a1e872a21dac888d62236889c222a088ac222f68aa862ac98ad662b618b0962cad8b396427090ac242f692b264c2d932ae901ea40ba90aea43ba9440a52a29528a71529c64a7652a01da8176a119a9102a4cdab192ace5b02aec0f5b046ec12bb11a2c4a8b132415a80656019900a560454892a2ea075 ++
      wordBlock 18 49 0x21ba0933464d90b3346cd1104b9814ee10dce12268498212a684b9a2a8c8aa622a9c8b6924a8ea427a9c50a8676a508b02cec0f1b133ac509b3442cd1304d8013a0052a015ac056b418d606440191806540195b08e9024c90933425480952425ad0a460299810bd84370112a044cd⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h3 : BetaIrreducible27Modes.m1066.check models[3]! input3=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input4 : Chunk := ⟨45,
      wordBlock 18 60 0x1152445a9123404992848da128684bda1b5c870b61cd2873561d94876b22235888da2260889c222e08a8862a998ad662c258b2962cad908da427090bca4a8992b264aca930b64cad9334a902ea417a90aea44ba9440a51a29500a54a29cd0a73569ceca7652a01da847aa4c8ab396c0f5b1326c4cdb1422cceab34a818d008bc042f087352c4c8 ++
      wordBlock 18 60 0xb3344126004998146806160227608dd024ad0a1002858111a0448d112b449001244212a684b9a2a608ad722d648b69242c092d2a4d92a71829c62a73aa9daaa8276a48da9422aca5ab2b6ada1ab692c035b03c6c11ab10a6c489b1236c4a9b12b6cd1004e9014e8064401918065681992089c023a40932024c90933425490a46042701132444cd ++
      wordBlock 18 8 0x9530289d121421d628ae724b5a92e26c031⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h4 : BetaIrreducible27Modes.m1066.check models[3]! input4=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input5 : Chunk := ⟨46,
      wordBlock 18 60 0x10dc044a81152445ad1234048d21256c499384a0212f68686e1c2a870b61cd2889c222a088b8222f68aa662aa18ad662c258b6964232908ce427090a0242f69286e4a8992b2a4c2d932ae905ea41da90eea446e912ea51029cd0a8076a035a84d6a440a9406ada5b02aec11bb04aec133b1222ccd206340295810bc044c81152242f092a2ea11d ++
      wordBlock 18 48 0x121421b609364ea40d04998227609634299d10dce126684a8212e6872ae2a608aa622aa08ab824b8ba40ae9446a71829c6aa76aaa50dab6b6c501b1426cd1504d8014a8053a015ad06358191806540195b06648199308b8022f608dc023a50932025480952425ad0a46042f2⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h5 : BetaIrreducible27Modes.m1066.check models[3]! input5=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input6 : Chunk := ⟨47,
      wordBlock 18 60 0x8e9024c90952025a90a46029590a56c42f210dc044a811524454b1264a123684a021a1b872a21cd2888da228088ac22a1b8a8722a898ab262ae1908ce428090ac242f292a264ac992b2a4cab9334a4daaa40ba906ea41da911ba52a29528a734a9ceca7652a073a8466ac64b00aec076b02aec11bb12a2c4c9b14a02360115221cd492a2ec073 ++
      wordBlock 18 60 0x84e8aa19c051ba1d6293346a05cb3346cd11049d82276109cc499a8499a12a0872ae1daa8aa222a988aa822acc8ad722ba48b0922d6492d6e902ba41ae9446a52029ceaa744ea01ea81d2a480a9206a488a9422ace4ab686c02eb02cec0f1b110ec503b3442cd1304d80136604e9014a8056b018d206440191806540195a0656c199208bd02366⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h6 : BetaIrreducible27Modes.m1066.check models[3]! input6=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input7 : Chunk := ⟨48,
      wordBlock 18 60 0x116b4499012648499384a021a1b86a721c2a872a21cd2888d6228088e822a1b8ad862ba18b0962ca58b2b64233909c2428090ac242f29282e4a1b92a224ac992b2a4c2b930b64cad9334a911ba52a29c54a71929d12a8076a035a8176a0f1a846ea135a9102a445a9326ac64ab696c11bb04cec1abb1222c4a8b132415a80664023a0872b2a11d ++
      wordBlock 18 54 0x4d88254c0a2744850123464cd1b314018500646c491b8498212a084b1213a086a621cea8aa322a988b2924b8ba43b29c50a71829daaa9222ace4ab4b6c0f1b0476c50db344c136404e8015ac056b418d20656819920664c2260089c0236408e9024c9095242998109c042f2112a044c9115244588116a445ab⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h7 : BetaIrreducible27Modes.m1066.check models[3]! input7=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

theorem span1066 : BetaIrreducible27Modes.m1066.Ranked models[3]! BetaPrefixes.p331 19 27 :=
  ((((ModeRow.Ranked.leaf (j:=19) (ids:=BetaPrefixes.p331) input0 (by decide +kernel) h0).append (ModeRow.Ranked.leaf (j:=20) (ids:=BetaPrefixes.p331) input1 (by decide +kernel) h1)).append ((ModeRow.Ranked.leaf (j:=21) (ids:=BetaPrefixes.p331) input2 (by decide +kernel) h2).append (ModeRow.Ranked.leaf (j:=22) (ids:=BetaPrefixes.p331) input3 (by decide +kernel) h3))).append (((ModeRow.Ranked.leaf (j:=23) (ids:=BetaPrefixes.p331) input4 (by decide +kernel) h4).append (ModeRow.Ranked.leaf (j:=24) (ids:=BetaPrefixes.p331) input5 (by decide +kernel) h5)).append ((ModeRow.Ranked.leaf (j:=25) (ids:=BetaPrefixes.p331) input6 (by decide +kernel) h6).append (ModeRow.Ranked.leaf (j:=26) (ids:=BetaPrefixes.p331) input7 (by decide +kernel) h7))))


end Seven.GateBits.BetaIrreducible27Rows29
