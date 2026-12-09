module

public import Draft.Core.GateRowsData.Suffix311111
public import Draft.Core.GateRankedSpan
public import Draft.Core.GateRowsData.BetaIrreducible10Modes
public import Draft.Core.GateRowsData.BetaPrefixLists

@[expose] public section

/-! # Scalar-representative centre-word blocks -/

namespace Seven.GateBits.BetaIrreducible10Rows30

def input0 : Chunk := ⟨52,
      wordBlock 18 60 0x112a044c91232848f21256c49aa848da12d684bda1a9886b5a1c2d888da2a608aa222a898aa822aa18ad662c1d8b0962cad8b69642f69286e4ac9932b6901ea40ba905ca41ba9076a43ba911aa446e91aca510294a8a54629528a734a9d12a744ea01da81daa4c9a9462ada5b00cec133b10aec470b12a2c503b14a2cd131152e423392a22c0f2 ++
      wordBlock 18 50 0xa6362c0d9084e4ad1049982870115cc48d1123c449131254c499a8489a12c684b9a1aa0873aa1d928aa022b5c8ad922ba492bc64c13a41529066a51829daaa8172a05ea8276a19da9222cd0b04e9013ac052a019100656c199206654236408e9024f10958428f10a460299d10dcc4488⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h0 : BetaIrreducible10Modes.m1092.check models[3]! input0=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input1 : Chunk := ⟨53,
      wordBlock 18 60 0x116b612d684bda1ad68734a1d9488876228588a962a998b0762c258b2962d618b696427090ac24a0b92b264b4b932224cd2a40ba905ea43ba9440a5112946ca52a29518a54a29c54a71829c64a71a29cd2a74a2a074a81daa518ab386ad18b00aec033b01dac133b11c2c488b12a2c508b31a2cd10056b023a58687a1ca8888d64233932a2ac60 ++
      wordBlock 18 43 0x459d10c4c43538b03642139284ea40dab234126608e74254c09634259d111c2122684b9a1c98872821d928ad722c8d8b2762d598b5924b5b93346a41da9236ac58b3346cd02b342012d604e5013a4052a0227008bd82363096b4427010dcc4488⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h1 : BetaIrreducible10Modes.m1092.check models[3]! input1=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input2 : Chunk := ⟨54,
      wordBlock 18 60 0x1122044a8116b448ca1234848f21252c495b84a021cd2876521dac88876222588a1622a08b0762ca08b6964235909c2428090ac24c88932b64cd2a407a905ea41da90eea446a942ea51ba94a8a54029518a54a29c54a734a9d28a81daa11ba9462ada5b00aec033b032ac0f1b04cec488b1326c508b32a2cd13056b023a5872a22235930aeac60 ++
      wordBlock 18 44 0x8738a2c0da768aa40db0344126009530255c0963444f11244c4953125cc499a8764a229d8b2362c9d8b5924c0b9304e4d4ba419aa09da9076a48dab162cd0b04e5013a4052a014ee06348195b06648227008d9024c9093c425490958425ad0a6744270⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h2 : BetaIrreducible10Modes.m1092.check models[3]! input2=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input3 : Chunk := ⟨55,
      wordBlock 18 60 0xb12b4136404e5013a4053b815ad06440191806648227008bd8236408e9024c9093c42549095642561096b4291810dcc44ce1152445ad1264a122e848da128084aa212d684bda1ad6889c222a0909c2428090aa242b09282e4ace92d2e901ea417a906ca41ba911ba511aa01da81d2a076a846ec02bb00cec076b03c6c0f6b046ec133b13264233 ++
      wordBlock 18 60 0x8ae7242139284ea40db0344126604e8813aa051b81898062a018ee09234258d0967428580a20028980a40044f11222048a81240049101266a121684a6212e68685a1a2686d9223a48a89a2a648a99a2ae68ad722b648ae9242c29283a9054a415a9066a50b69466a52b694c6a8172a05ea8276a466a9236a4c1a9386c0a9b042ec113b1226c48d ++
      wordBlock 18 3 0x4353121422b4c⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h3 : BetaIrreducible10Modes.m1092.check models[3]! input3=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input4 : Chunk := ⟨98,
      wordBlock 18 60 0x669999b5c66e719ba4681d1a0b568565a19d6a075a8856a275a99d6a991aa666ae91c033701d9c0a972d2e901ea40ba906ea43ba911aa446e91aca51ba94eea734aa01da81d2a076a9326ada5b00cec076b03aac12bb04cec4c9b133acccab344f101ec40bb111ac4d9316d6c8077209dc83c72171c8d8f2364c9a37402bd00cf4373d1a274749 ++
      wordBlock 18 49 0x191a26ae31c953a768aa40db03471226c853346d168235a88d6ad71c8337260a9066a519a9d2ba76aaa41da9306ac25b11bac4e9b340f122ec4c4f1344c585b1656c89d32333c8dd32681d044f4313d0caf4343d18db4676d1ad746ced1bc746f6640b991aa666499995668799a5c⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h4 : BetaIrreducible10Modes.m1092.check models[3]! input4=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input5 : Chunk := ⟨99,
      wordBlock 18 60 0x72221c992726a9cb4ba407a902ea435a90eea43da9440a51129518a54a29c54a71829c64a74629daca81d2a076a83daa11ba9102a518ab462ada5b00cec076b03dac12bb04cec440b1402c508b3443101ec4aa31300c5aa316d6c846f215bc85732235c8a972318c8d932688d00af4033d052f42a8d0ac34332d0dcf4710a7442ac60c5c434688 ++
      wordBlock 18 43 0x1ca1366899ab8ca439aa40dc489b12e6c85334153d0d4da8886ae71c14b7282ea41da9236a508ab076cc50c48bb26f6d0ad74343641b99856666499a1e669799a6666d719ba46a161a8706a201a8986a991aa666ae91c02b700cdc076721c1c880⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h5 : BetaIrreducible10Modes.m1092.check models[3]! input5=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input6 : Chunk := ⟨101,
      wordBlock 18 60 0x6a1c1a8806a461aa646aa65ab596ae91c076702a5c0ad706b5c840721c1c88072649ca8972e2a901ea417a90f6a50ba9446a53ba9c64a734a9d12a76529daca8076a076ab386c076b03c6c4c9b332accd2b33aacd2ab36ab101ec40bb10adc4a031300c5b5b201dc827720b5c8a0322a0c8c032635c9d8742b0d0ccb4670d1c2b4710d1d274688 ++
      wordBlock 18 49 0x1ab8ca768aa40dc489b475166e89a08d6a221ab5c6ae71c08972441cb4972e6a9066a517a9466a76aaa1a5a9076a5adab692ccd1b33a712a0c80b7274cc9dd34171d0ca34636d1b4b46f1d1dc5902e641b991ad661199856661799898666499b5c68275a0b568675a1ad6a101a858⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h6 : BetaIrreducible10Modes.m1092.check models[3]! input6=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input7 : Chunk := ⟨105,
      wordBlock 18 60 0x6a201a8816a265a9596a9c1aa886aa25aa986aa85ab596ad85c870722a1c992729c1cb4ba5102946ca54029518a54a29c54a71829c68a74629d94a9462ad18ab696c42bb11c2c4c9b140ec50bb14aecd10c4a0312a8c4c6316a8c5b5b2235c8a0322a0c8c032318c8d932688d0aa342b0d1aa346cad1c4347306a981ca88a7442ac60c5c434688 ++
      wordBlock 18 52 0x7284eac0dc5899c8137254ea40da96371226c4b99986e66a81a8b0720cdc868728ce9458a540e9da4a9076a435a94c2ac1dab162c533b16b6cc50b36b7121ec48bb1298c4bdb1354c58bb1636c5ca3229dc8bdb2636c99db2708d0a1742b5d0ca1981e66159985e6620198a8666499a606a161a870⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h7 : BetaIrreducible10Modes.m1092.check models[3]! input7=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

theorem span1092 : BetaIrreducible10Modes.m1092.Ranked models[3]! BetaPrefixes.p331 30 38 :=
  ((((ModeRow.Ranked.leaf (j:=30) (ids:=BetaPrefixes.p331) input0 (by decide +kernel) h0).append (ModeRow.Ranked.leaf (j:=31) (ids:=BetaPrefixes.p331) input1 (by decide +kernel) h1)).append ((ModeRow.Ranked.leaf (j:=32) (ids:=BetaPrefixes.p331) input2 (by decide +kernel) h2).append (ModeRow.Ranked.leaf (j:=33) (ids:=BetaPrefixes.p331) input3 (by decide +kernel) h3))).append (((ModeRow.Ranked.leaf (j:=34) (ids:=BetaPrefixes.p331) input4 (by decide +kernel) h4).append (ModeRow.Ranked.leaf (j:=35) (ids:=BetaPrefixes.p331) input5 (by decide +kernel) h5)).append ((ModeRow.Ranked.leaf (j:=36) (ids:=BetaPrefixes.p331) input6 (by decide +kernel) h6).append (ModeRow.Ranked.leaf (j:=37) (ids:=BetaPrefixes.p331) input7 (by decide +kernel) h7))))


end Seven.GateBits.BetaIrreducible10Rows30
