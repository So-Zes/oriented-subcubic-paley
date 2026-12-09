module

public import Draft.Core.GateComputedColumn
public import Draft.Core.GateRowsData.Suffix21121
public import Draft.Core.GateRowsData.Suffix21211
public import Draft.Core.GateRankedSpan
public import Draft.Core.GateRowsData.AlphaIrreducible0Modes
public import Draft.Core.GateRowsData.AlphaPrefixLists

@[expose] public section

/-! # Scalar-representative centre-word blocks -/

namespace Seven.GateBits.AlphaIrreducible0Rows2

def input0 : Chunk := ⟨24,
      wordBlock 15 45 0x39ab7698ed66ecadda2c5078d79c01d04ea24746d6a02d44ca89d7132e906206c6d99a433b4b05e60d6e60dccd3a99a2575422a94dc6cc2578a831ba6732cea2e10ddd1d505ba2b82af1b0674e636ae242e916691⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h0 : AlphaIrreducible0Modes.m292.check models[1]! input0=true := by
  apply ModeRow.check_shared (columns := Suffix21211.fits)
  all_goals decide +kernel

def input1 : Chunk := ⟨0,
      wordBlock 15 60 0xa257511aa6754e9aa077182e365cd1b9c57443054e0b5c2578a171ba6688ce659d333a895b2340a6ed53b5a96c7098e6d1ddac2d9a9b5548ae6f6291ced6500cbda9b204c90a0154032d695ad6c6d1c48b8957490e93a102cada95bd324286d544cba41748f0b4e322c6479a4334a9405 ++
      wordBlock 15 60 0x983d333a66d4d6ca9b35482e235cceb9b5848f1036290c6b38db33276703cec79da4a1595082b0a56b0b0717102f2a6e30dd1274c4ea2a1414a1a959582ab1816362d6360bcc1d185ab1ac708ce141ccab99a74c0ea21d4cbb8c77450a1615042c694472a665674cd199c5417a879511a ++
      wordBlock 15 33 0x153250d90a64a07178c502ab546111caa095c45468a9015a2346a6b64dda262b4ed29ec942428745298a5ad60f39b2750aee55dda429085530b4616f4a35⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h1 : AlphaIrreducible0Modes.m294.check models[1]! input1=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input2 : Chunk := ⟨0,
      wordBlock 15 60 0x4eb49d79431286352c0a58961a3043608ac20d843386270c6e681cd1baac7752eeae146428e85910b32555caac986533d267ad043a08b441688354d5aa235456e395c75b9e9820f0436105c20d8a3b1a7671eceb468ad30f38607344eaa5dd64c35a9a35442e3a5cf2c5118d3338d6759 ++
      wordBlock 15 60 0x4c8c99c93a7281a5056a10d4ad2c625a98b589c21b8837110e98dd3a3a8c7747087a11a428685e92a325664ad1985932166564cd5a19d43d6a22d460a9915416e315cd5ba2b746b055e163c50d8c431b0668ecd539c473a715112a2a5640ac896192c345c78d149a2c37526ead30ca61a ++
      wordBlock 15 38 0xa64299074330d82e166632343c6d30dd126354da29d31481a910848d0982142cb59985733466d1602bc23456814a42c4585a050a4a1a95052b5258c8b8897912f446c0cd8c9ba3⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h2 : AlphaIrreducible0Modes.m302.check models[1]! input2=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input3 : Chunk := ⟨0,
      wordBlock 15 60 0xa88b5182a645505b8c57356e8d611ec2bd858f1436306c6218d8334766a9ce239d38a08179e5040b5d5c513a6984112bae861d451ba698c3334d15152b205644b0d17192e3c6ead3af28635868c10d822b8627340eaadd563ba9775728a667ad045a20d5342e7ae083c20b8a331a45510 ++
      wordBlock 15 60 0x4cbca0414d12d555ae8e58dd2cc22086992b8e574cca2996b5656e1add2cc59d987b34ce6b2285250d4a8295a92f446864d819ba34c649919339274e5034a0ad421a95a5a98b58983ab1956356e10dc41b8887320e98dd3a3a8c7747087a11a428685e92b32568cc2c990b32b266ad0ce ++
      wordBlock 15 28 0x291052a4ac297325220a4694a1adac84c109d21634b592b405c194a42c4570e50b42541d519b9998ab33b114d12f1c6c30d95a651⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h3 : AlphaIrreducible0Modes.m308.check models[1]! input3=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input4 : Chunk := ⟨0,
      wordBlock 15 40 0x5286a57a16342f594c72d32668cda229a2a68a1a61b034c8ca0c96a64c8528525414d0c9ba34c649d3940d2c2c8469286666a95152b2a5878b8d1bab4c34a18d4b1ac34851d28ae554ccf5⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h4 : AlphaIrreducible0Modes.m310.check models[1]! input4=true := by
  apply ModeRow.check_shared (columns := Suffix21121.fits)
  all_goals decide +kernel

def input5 : Chunk := ⟨1,
      wordBlock 15 44 0x29106e8131a29105234a50d4af2c2b58ab0a1617943a0943d298cad017063468a0ae10f42d0990a99c93a72843585908d25464c2c99585440ac815952c3c5c68dd6275e50c4a58d61a2c7485190b3a515caac⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h5 : AlphaIrreducible0Modes.m310.check models[1]! input5=true := by
  apply ModeRow.check_shared (columns := Suffix21121.fits)
  all_goals decide +kernel

def input6 : Chunk := ⟨3,
      wordBlock 15 37 0x4da295d850d4b8317a22f5299194392d4c5ab52b4657a14292b525e44d0ca67252b4b18a14342f495993354a8815912c3c68a4dd626194c3c9d654302962586b0a3a514cc35⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h6 : AlphaIrreducible0Modes.m310.check models[1]! input6=true := by
  apply ModeRow.check_shared (columns := Suffix21121.fits)
  all_goals decide +kernel

def input7 : Chunk := ⟨7,
      wordBlock 15 50 0xad616ce2de45c38dc627484ea2a40d4acad605ac6b6556d64246858d0bca1d04aa395912d665b1cce29b2b36b0a8c95a036066c45323266250e4a52215642d0990a5c44d8cccac2b205654b8f1bac4eb2a1894b02c7585190b22555ccf2⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h7 : AlphaIrreducible0Modes.m310.check models[1]! input7=true := by
  apply ModeRow.check_shared (columns := Suffix21121.fits)
  all_goals decide +kernel

def input8 : Chunk := ⟨8,
      wordBlock 15 40 0x4f22a40e67129a295d850d4d81a6295290b5316ad4a8395a32bd264294292b526c654ad2d6285e928665664cd52a205644b0f171937526eb130ca75952c4a58d61ac288851d0b3a67a4cf5⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h8 : AlphaIrreducible0Modes.m310.check models[1]! input8=true := by
  apply ModeRow.check_shared (columns := Suffix21121.fits)
  all_goals decide +kernel

def input9 : Chunk := ⟨10,
      wordBlock 15 43 0x1320cac295ab52b2b45612342748541298e6114cab9b45083a1a717a24c8ca0ad4a42d4c843d08b251a4a8398345414b19171136329d39421c23498585444a8a95952c3c68acdd5a75952c0b0d563a4288⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h9 : AlphaIrreducible0Modes.m310.check models[1]! input9=true := by
  apply ModeRow.check_shared (columns := Suffix21121.fits)
  all_goals decide +kernel

def input10 : Chunk := ⟨14,
      wordBlock 15 37 0x54e9b85982a71ba66327357433ae8d6115c6bd9aa58d5b84374c6ee8e87ad505b9ab857b143668ece9cc215c31b9a27552eeae881d4d1a9ab5456e3a5cf5c10b840f1a6671a⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h10 : AlphaIrreducible0Modes.m310.check models[1]! input10=true := by
  apply ModeRow.check_shared (columns := Suffix21121.fits)
  all_goals decide +kernel

def input11 : Chunk := ⟨15,
      wordBlock 15 35 0x17655d15d595b868e90dd3a5c45ba35858f188635e60eae10dcc83a63a23d5116a645c62c60d9d39823308570c4eab1dd654d0aa2182170836288c69d9c6b38f675e⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h11 : AlphaIrreducible0Modes.m310.check models[1]! input11=true := by
  apply ModeRow.check_shared (columns := Suffix21121.fits)
  all_goals decide +kernel

def input12 : Chunk := ⟨17,
      wordBlock 15 36 0xbb45856b3b9559170e4ee468675d1ac6219aa73b150f5a991718ae6ae11ec50d8c1b3473085610ce181c3139a27552eea5dd654d1aa2171cae7a6085c20d8a3b1a6671e⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h12 : AlphaIrreducible0Modes.m310.check models[1]! input12=true := by
  apply ModeRow.check_shared (columns := Suffix21121.fits)
  all_goals decide +kernel

def input13 : Chunk := ⟨21,
      wordBlock 15 38 0x2ed666f2ce655657167630e70e4e9d1d41dc45ba358ab3354e70660eae20dcc83a8ca88b5322e31611ec60d8d83388b86070c4e681d563baca20d5342a885c75c1078a231a4671e⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h13 : AlphaIrreducible0Modes.m310.check models[1]! input13=true := by
  apply ModeRow.check_shared (columns := Suffix21121.fits)
  all_goals decide +kernel

def input14 : Chunk := ⟨22,
      wordBlock 15 40 0x7733768aed66119c5e99d31cb13963b86ae221dc8d0cea1ab53d6a8cdcccc11d858f343676271077357055e286c6c19a3b388b085610ce689d54baab7752eeb2a885cf5c2078a231a46759⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h14 : AlphaIrreducible0Modes.m310.check models[1]! input14=true := by
  apply ModeRow.check_shared (columns := Suffix21121.fits)
  all_goals decide +kernel

def input15 : Chunk := ⟨24,
      wordBlock 15 37 0x3b59ab2b70d2e1ab1957110e6add3a5519ba0b746b188635ecd52c2adc21ba6377475416e8ae0abc2bd8d83388e74e608ce689cd1baa97556eeae8235103aa2371d3144634c⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h15 : AlphaIrreducible0Modes.m310.check models[1]! input15=true := by
  apply ModeRow.check_shared (columns := Suffix21121.fits)
  all_goals decide +kernel

theorem span292 : AlphaIrreducible0Modes.m292.Ranked models[1]! AlphaPrefixes.p31 11 12 :=
  (ModeRow.Ranked.leaf (j:=11) (ids:=AlphaPrefixes.p31) input0 (by decide +kernel) h0)

theorem span294 : AlphaIrreducible0Modes.m294.Ranked models[1]! AlphaPrefixes.p0 0 1 :=
  (ModeRow.Ranked.leaf (j:=0) (ids:=AlphaPrefixes.p0) input1 (by decide +kernel) h1)

theorem span302 : AlphaIrreducible0Modes.m302.Ranked models[1]! AlphaPrefixes.p0 0 1 :=
  (ModeRow.Ranked.leaf (j:=0) (ids:=AlphaPrefixes.p0) input2 (by decide +kernel) h2)

theorem span308 : AlphaIrreducible0Modes.m308.Ranked models[1]! AlphaPrefixes.p0 0 1 :=
  (ModeRow.Ranked.leaf (j:=0) (ids:=AlphaPrefixes.p0) input3 (by decide +kernel) h3)

theorem span310 : AlphaIrreducible0Modes.m310.Ranked models[1]! AlphaPrefixes.p31 0 12 :=
  ((((ModeRow.Ranked.leaf (j:=0) (ids:=AlphaPrefixes.p31) input4 (by decide +kernel) h4).append ((ModeRow.Ranked.leaf (j:=1) (ids:=AlphaPrefixes.p31) input5 (by decide +kernel) h5).append (ModeRow.Ranked.leaf (j:=2) (ids:=AlphaPrefixes.p31) input6 (by decide +kernel) h6))).append ((ModeRow.Ranked.leaf (j:=3) (ids:=AlphaPrefixes.p31) input7 (by decide +kernel) h7).append ((ModeRow.Ranked.leaf (j:=4) (ids:=AlphaPrefixes.p31) input8 (by decide +kernel) h8).append (ModeRow.Ranked.leaf (j:=5) (ids:=AlphaPrefixes.p31) input9 (by decide +kernel) h9)))).append (((ModeRow.Ranked.leaf (j:=6) (ids:=AlphaPrefixes.p31) input10 (by decide +kernel) h10).append ((ModeRow.Ranked.leaf (j:=7) (ids:=AlphaPrefixes.p31) input11 (by decide +kernel) h11).append (ModeRow.Ranked.leaf (j:=8) (ids:=AlphaPrefixes.p31) input12 (by decide +kernel) h12))).append ((ModeRow.Ranked.leaf (j:=9) (ids:=AlphaPrefixes.p31) input13 (by decide +kernel) h13).append ((ModeRow.Ranked.leaf (j:=10) (ids:=AlphaPrefixes.p31) input14 (by decide +kernel) h14).append (ModeRow.Ranked.leaf (j:=11) (ids:=AlphaPrefixes.p31) input15 (by decide +kernel) h15)))))


end Seven.GateBits.AlphaIrreducible0Rows2
