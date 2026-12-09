module

public import Draft.Core.GateRowsData.Suffix22121
public import Draft.Core.GateRowsData.Suffix22211
public import Draft.Core.GateRankedSpan
public import Draft.Core.GateRowsData.BetaIrreducible1Modes
public import Draft.Core.GateRowsData.BetaPrefixLists

@[expose] public section

/-! # Scalar-representative centre-word blocks -/

namespace Seven.GateBits.BetaIrreducible1Rows3

def input0 : Chunk := ⟨15,
      wordBlock 18 60 0x59bc9671a6c079b8606e469bb59740add046ac07ad02bb411ad4a9b5442ddacb80d6e1034d91936664d9d9376155d2558335656d5c446c199b0766e649ba816ea25da64769d1da8976e51e0ad786b5e9927a992b4c9af40ad113b53c6dc44b7192ec64bb32aed12bb469582b5658de9a27a9d2b4d16c119baa9b71d1361e5b0d56c7476eb2ecf2 ++
      wordBlock 18 60 0x6c656e5a54db2937aa4f649564655b25670259c4967925a3296da57646ddb4b7a222b489b435ae518bb2b53c1d558b968605a58de870b9346e5104f0b53da255b4556f15a06d68405a56dd0337640dd9137a409e91a7ad72b02ead206b4a9b40ced0f6b7652e01db846ee48d5652d5d4c57571e19578695eb94ac33ab0d6ad3c538604e4695dac ++
      wordBlock 18 3 0x13d957a8ceb5ad⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h0 : BetaIrreducible1Modes.m1350.check models[3]! input0=true := by
  apply ModeRow.check_shared (columns := Suffix22121.fits)
  all_goals decide +kernel

def input1 : Chunk := ⟨17,
      wordBlock 18 60 0x189d23b59989d26288b40aed046b52a6ddacb80d6e1030cbd8356114d9054f115524595b18d7065ad1a32a3a818eb263cd2968ce5a8196a265ad19b2166c8d9b34ab066ac1dab4c9b444ed11bb5326d4f1b7112ec44bb46832ce0d344355914eb059631965468f21a68a321e8f3cabcf20e68854d18eaa6b046b440ed4d1b71d25a2b9b3caec74 ++
      wordBlock 18 58 0xaf65468700d2a26b5baf6b66b941646e3c8594e925b4c96d725b949ae926d649b696e08db82b6e1adbb696edad1a58e3c1d8f0d652ce9a8cc32661491052f61640c591319214648d1a56e3cad948da5244989126a1bac0bab440ad206b4a9af192d076b7652e01db846ee4850cb5834f11652c63941969469aa8cb5a3ad1ac338391a⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h1 : BetaIrreducible1Modes.m1350.check models[3]! input1=true := by
  apply ModeRow.check_shared (columns := Suffix22121.fits)
  all_goals decide +kernel

def input2 : Chunk := ⟨21,
      wordBlock 18 60 0x6c215bb59740ade035ac07ad02bb411ad510b76b2e035cc07b502bd80d76103d8a2366f26c199b0766ea05ba8976911da64769d1da8976e51e08d786b5e9927a912b4c9b444ed11bb5326d4f1b7112ec64bb32aed12bb46b3689cdc4b3761d4d935689d8d736364d9c09e9a27a9d2b4d1af3cb534cd5aa5b9a26eaa6dc74d9c69dbacbb3cb3759 ++
      wordBlock 18 54 0x7a8cebc1dd58b9e95bad6b6bdadd4bd9d94bb433ae5a5cc35b32d6d858dd95b76c6de888ad182e5adbb2b732f6cd9db53107658de870ad462e595ccb39bb6176201d9137a201e91aad2a6dd94b9216e48dcc0bb30adcc91b3266d40cf5244d49d356f1d856f66ca7a6a9eb94ac35ab4f1af32b514bd4d71b01e⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h2 : BetaIrreducible1Modes.m1350.check models[3]! input2=true := by
  apply ModeRow.check_shared (columns := Suffix22121.fits)
  all_goals decide +kernel

def input3 : Chunk := ⟨22,
      wordBlock 18 60 0xd452f5163d5d84391a152a63b59976b3301ecc2176035d840f62740cbd835610e64839aa14e50554918d7063a4196b468ca1a64a3a818eb265a3396a265af19b0766c2d9b23736a9cdc4b3761d444f511bd456f5689d823760add8d9367120d344355914d3053ac1658c68f21a68a321e8cb3b534c153463aa9d440f671a968ae6c359b3cb3759 ++
      wordBlock 18 45 0x35100d463562ed5bda6b94d858c591b96d325b5c96e526d649b69736d6d852e3c1d8f0d66a330c99835ad1491059031644c64851a408695b8f68a5236949125d949a86f302ecc2b73246cc99b5033d49135274d807432d60d3c438ca1652c65a58cb5a3ad1⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h3 : BetaIrreducible1Modes.m1350.check models[3]! input3=true := by
  apply ModeRow.check_shared (columns := Suffix22121.fits)
  all_goals decide +kernel

def input4 : Chunk := ⟨24,
      wordBlock 18 60 0x3ae51594b575315d5cd452f5163d4d7357612eaa4bb592eeb0d4a935440e6f24e6895daccc2176103d89d366f22d8d8b7aa368ccdb0336c6cdb94396b4e7023ae9136464d99936764dd255c44571915d645b1916d5ccdaa73712d444f515bd5a07608dd82b7635cd9c0b6712390d55759560ad5963d4d315c74d440f634c368ad361e5b0d56c74 ++
      wordBlock 18 60 0xd48db308dccb5b61132d694b6d62ea04ba892eb24daf13ac0d36d64f4493d925a6496d125b6556da5cc19b3076cc3db36d6d4990b41d2d460b5953a8cd3c1d4f0d5562e5a68b32ceccc6352a82d0b4b4812d6b4bb6139234e6ca3ac6ceb4c4e10139024f0b53da24f6a956765a10169025a56f30add49135274d846f615bd9b28e5a539e88e7aa ++
      wordBlock 18 1 0x13d95⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h4 : BetaIrreducible1Modes.m1350.check models[3]! input4=true := by
  apply ModeRow.check_shared (columns := Suffix22121.fits)
  all_goals decide +kernel

def input5 : Chunk := ⟨0,
      wordBlock 18 60 0x316b4c63631ea8ca33458b9195b470b51d5c498d9267649d852d64518d9467651d254833521c1494b530b6122e84b5a1a1b870b61cad8734a22f68a86e2af18b0764c2d932b64cca25344975926aa4a9a249c6929a24b3c9434c853464c74256549a2b49879296386b4642ce930d4961e26eb127594b0d64a2b933c8a71a32eb1175986aa62cf2 ++
      wordBlock 18 42 0x26648c4a9320acc833326a9121e448b9191a480d92364500da102d880ce227488e92241d890d6402d91324c488464422260310d5182b8887894a929bc8cb4c45b454dac8b68897922686c9b1b26e50a41d29460a5a5298d8aa1b2ac6caba4⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h5 : BetaIrreducible1Modes.m3132.check models[3]! input5=true := by
  apply ModeRow.check_shared (columns := Suffix22211.fits)
  all_goals decide +kernel

def input6 : Chunk := ⟨1,
      wordBlock 18 60 0x49999c08da819916d149bc92da2509d14b4c536b19b5970a21ca2ba52a6c2744606d1c2d4757127614a06d2c644b5914636520cd48705252d4c2d646b5999266e51a0766a1c1aa64701d9c1ad72a26911ba5462a076a83daa11ba9182c076b1325271a4b3c9434ca9c692c744587927594a1812c3566eb29510b33c94c7466aa5a9a272eb2cc74 ++
      wordBlock 18 54 0x71526c68946b4696a9448792a1b4a99195ad6656d9b1b67655a276691c1ab637052dc5ad720adc94ba40b695ada5c4a9cada89daa676b02b6c48db12b6c676b232accad468ad28f2529d19595440791910500ad46ca536a9991867651a01d6b695c02b72d2dcdaaa64429d94a80d6a6f1ab696c02bb1bc9182b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h6 : BetaIrreducible1Modes.m3132.check models[3]! input6=true := by
  apply ModeRow.check_shared (columns := Suffix22211.fits)
  all_goals decide +kernel

def input7 : Chunk := ⟨3,
      wordBlock 18 60 0xab696c02bb09c2c6caa819ac0ce054401bac09bc82759136b2161e85b464b4c936b294a9aa182a91aab0d6ada2b09d013940656c199208bd824f10969444c91152445ad1252e121e84aa212d68686e1cad88bda4cada446e9cd2a81daa11ba9182a470ab190175912eb24bac05564159510b3aac74ab46a4288933c829a286aa62cf2a5346cc74 ++
      wordBlock 18 51 0x1b1b0ac6e115b8856e981bb20aec8330644c191b0abc446f6842b6135c883da23648ad6e2b63902b640f691236902da634a991ba76b6a033a89d2a41da90d6c0adb10b6c48db21c2c8cab30b6ccad131d01ad19353019180a4604b4b85b5a1b5c880762b5991b2a4b4ba407a96d6a8982a6f1⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h7 : BetaIrreducible1Modes.m3132.check models[3]! input7=true := by
  apply ModeRow.check_shared (columns := Suffix22211.fits)
  all_goals decide +kernel

def input8 : Chunk := ⟨7,
      wordBlock 18 60 0xd2d2dc08da819b1113652a59b596a469ada2709d1c288728ae94a9a5b46a860ab68b1510c5b4726f2d09d34b4c646b59992681d9a8706a991c076706b5c87072221c9aaa446e9d12a81daa0f6a846ea4f1a9462c0f6b132710adc456f12a8c4c43135cc856f2364d02b74689731d2a71ac6aa5ca74ab4699bac6a1829510c9d674288b31d3271a ++
      wordBlock 18 60 0x716b5c82b7252e95ada644e9dada899aa274a89daa2f6a90d6a5a5b06b6c5adb1b3ac6f1b1bdaccadc487b1913c6c6f20f6c88db2266c89db22f6c99db2b5bcad8f4035d03db42f6d123744add19db46ced252d9595b0b3b296367651a01d6ad85ada5700adcb4b736aa96d6a7652a01da9bc6c02bb1b2acdaac5b5b1b5cc80d72b59d00af4488 ++
      wordBlock 18 8 0x6656d9d95676a99dad6a56dc14b71235c4ad⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h8 : BetaIrreducible1Modes.m3132.check models[3]! input8=true := by
  apply ModeRow.check_shared (columns := Suffix22211.fits)
  all_goals decide +kernel

def input9 : Chunk := ⟨8,
      wordBlock 18 60 0x89bca4274936b314a9c544326f204b581394056b418d20656c22f608e9024f109564256109694295b10bd844c91152445ad1232a121e848ba12a884b5a1a1b888da2a1b8abc62c1d908da42a892a264ac9930b64cadc456f1318c5c4b215bc8d932761d1a2417590b3c84bac92eb24c740565442ce86b464a2bc9d6414d186aa71759c9c6b434c ++
      wordBlock 18 55 0x3483304c601b94076b4448d842b6139487572203388e9224358ae9240ad91237121ec48bb191ac656f2266c98db4035d12b74636131d243acca58c16d609bc42da512d2e101e86d722035900ae403391b2a4b4bc407b16d6c64431b5cd00af46cad1bcb4b4b8a8ce422e09bc8427412d304cf2136b2161e85b461bac⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h9 : BetaIrreducible1Modes.m3132.check models[3]! input9=true := by
  apply ModeRow.check_shared (columns := Suffix22211.fits)
  all_goals decide +kernel

theorem span1350 : BetaIrreducible1Modes.m1350.Ranked models[3]! BetaPrefixes.p33 7 12 :=
  (((ModeRow.Ranked.leaf (j:=7) (ids:=BetaPrefixes.p33) input0 (by decide +kernel) h0).append (ModeRow.Ranked.leaf (j:=8) (ids:=BetaPrefixes.p33) input1 (by decide +kernel) h1)).append ((ModeRow.Ranked.leaf (j:=9) (ids:=BetaPrefixes.p33) input2 (by decide +kernel) h2).append ((ModeRow.Ranked.leaf (j:=10) (ids:=BetaPrefixes.p33) input3 (by decide +kernel) h3).append (ModeRow.Ranked.leaf (j:=11) (ids:=BetaPrefixes.p33) input4 (by decide +kernel) h4))))

theorem span3132 : BetaIrreducible1Modes.m3132.Ranked models[3]! BetaPrefixes.p33 0 5 :=
  (((ModeRow.Ranked.leaf (j:=0) (ids:=BetaPrefixes.p33) input5 (by decide +kernel) h5).append (ModeRow.Ranked.leaf (j:=1) (ids:=BetaPrefixes.p33) input6 (by decide +kernel) h6)).append ((ModeRow.Ranked.leaf (j:=2) (ids:=BetaPrefixes.p33) input7 (by decide +kernel) h7).append ((ModeRow.Ranked.leaf (j:=3) (ids:=BetaPrefixes.p33) input8 (by decide +kernel) h8).append (ModeRow.Ranked.leaf (j:=4) (ids:=BetaPrefixes.p33) input9 (by decide +kernel) h9))))


end Seven.GateBits.BetaIrreducible1Rows3
