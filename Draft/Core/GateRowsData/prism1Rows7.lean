module

public import Draft.Core.GateRowsData.Suffix021111
public import Draft.Core.GateRowsData.Suffix02112
public import Draft.Core.GateRowsData.Suffix02121
public import Draft.Core.GateRowsData.prism1Modes
public import Draft.Core.GateBlockSpan

@[expose] public section

/-! # Checked boundary blocks for the prism1 elementary gate -/

namespace Seven.GateBits.prism1Rows7

def input0 : Chunk := ⟨0,
      wordBlock 18 58 0x9aa2e8c65a33569cacb023ae519ba22f068ec1c5b0accc445b2063cd197567206448226411224aa1c2abc4ab5c358c4d6d235bc53c2a4f6913daa518c546f151ea98b646a8c5d9127a8721c1c870aa1d92876aa6a1c9ad266b5ca364a8da4a70aabc2ab922706c9cc9934631d58c58b1170539d832a3232a1a3b90670662c4357322c⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified0 : prism1Modes.m6896.check models[5]! input0 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix021111.fits (by decide +kernel)

def input1 : Chunk := ⟨0,
      wordBlock 18 59 0x26b4ca30cac08eba22f0619c298f0accc406f10d6c81973465d590819120899044892abc4ab5c2ad90d6d235bc53da44f6a946c951bc547aa62d258b64660a9aa1c6a8c5c43176449ea1c875721d92876aa6b499ad728c2aa364a8da4a7072a21caf0aac431b92270631c1b2706d2c88733264d18a9d832a3232a1a3b90670662c4357322c⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified1 : prism1Modes.m2522.check models[5]! input1 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix021111.fits (by decide +kernel)

def input2 : Chunk := ⟨0,
      wordBlock 18 29 0x111608194408b10238d28434b5135a159405871161c59874e961ca694aa2a328b91aae8eea19baa330c65c33573c2ccf10b3c62718a9c631aa8c6ea1cc70733c2a⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified2 : prism1Modes.m578.check models[5]! input2 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix02112.fits (by decide +kernel)

def input3 : Chunk := ⟨0,
      wordBlock 18 38 0x3ab311cd447455570155c5957916445591166ac65e94a7ac660b9182e8e2a638ae863c428f1963d62a72b2b5a1af212c08bc818f2065d19cb52d4d5909982a6a871ea1ca70729c2aaf0ab221cd18c756317053ae419⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified3 : prism1Modes.m6734.check models[5]! input3 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix02121.fits (by decide +kernel)

def input4 : Chunk := ⟨0,
      wordBlock 18 40 0x3ab310ccc434551d1555c05571655e4591166ac660ba3831960d4a8a98e3c658f58a9cacaf2b2c08ec81974672d4b535672da871aa1c7a8729c2aaf0aac431d18ab4631d58c58b1170539d832a3232a1a3b90670662c4357322c⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified4 : prism1Modes.m416.check models[5]! input4 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix02121.fits (by decide +kernel)

def input5 : Chunk := ⟨0,
      wordBlock 18 60 0x9a9126a8ba8696e08eb946706cec1c5b1116cc1973244ccab3567206448226411224aa1c2abc4ab5c35b48d6f14f0a93da4518c546c951bc547aa62d258b646a871aa3176449ea1c870aa1d5c8764a1daa9a8726b499ad728d92a36929c1cab072bc2ab922706c9c1b4b162ac88734631d58c58b1170539d832a3232a1a3b90670662c4357322c ++
      wordBlock 18 2 0x94e52634e⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified5 : prism1Modes.m6680.check models[5]! input5 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix021111.fits (by decide +kernel)

def input6 : Chunk := ⟨0,
      wordBlock 18 55 0x18d627052e3d62949da539495e466a449ad6e8791a3696a1a5b022ec08eb823ae88bc1b5b0a63c2b3310d6c818f3465d4b5019120899044892abc4ab5c2ad90d6f14f6a946c951ea98b64660a9aa1c6a8c5ea1c875721d929ad728d92a70aabc2ac1b274631d58c58b1170539d832a3232a1a3b90670662c4357322c⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified6 : prism1Modes.m362.check models[5]! input6 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix021111.fits (by decide +kernel)

def input7 : Chunk := ⟨0,
      wordBlock 18 35 0x58721a108eacc4745557016ac65e94a7ac660b918a98e3c428f196bcacb022f2063d4b52d431d8871982a6a871ea1ca70aabc2ac8873462ad18c7563162c45c14ea3232a1a3b90670662c4357322c⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified7 : prism1Modes.m200.check models[5]! input7 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix02112.fits (by decide +kernel)

def input8 : Chunk := ⟨0,
      wordBlock 18 28 0x62c468c8cc1988111608194408b10238b2ac34a10d2d44d685650159465876271d3a58729a10a694aa2e46aba3c33331cd5718a9d631aa8c6ea1cc70733c2a⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified8 : prism1Modes.m7052.check models[5]! input8 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix02121.fits (by decide +kernel)

def input9 : Chunk := ⟨0,
      wordBlock 18 59 0x1d84294b5256729aa326acc9ae066b9ba1e46a19baf2b2c08eb9606e599c2b33106dc445b32ecd19cb567206148186a08a7022a41142445312aa90aae4358c53c2a4f391463151c254789628258b096a8c5d8127654a1c1c870aa1c529a8728c24a32929c2ac184b0652ccb93462ad18c7563162c45c14e760ca8c8ca868ee419c4357322c⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified9 : prism1Modes.m6890.check models[5]! input9 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix021111.fits (by decide +kernel)

def input10 : Chunk := ⟨0,
      wordBlock 18 56 0x8f196564295e466a5b9ad3a8da3a866ec08bb922f06d5c41b73262ccb13467206148186a08a7045312aa70aaa435d494709628918b096a871aa31700a9c431760c61c52871aa6b89a32929c1ca70aaa01ca80c6bc2ab10c6e41cc194b102ac60ab322accb93462ad58c58b1170539d832a3232a1a3b90670662c4357322c⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified10 : prism1Modes.m1058.check models[5]! input10 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix021111.fits (by decide +kernel)

def input11 : Chunk := ⟨0,
      wordBlock 18 25 0x206510238b2ac34a10d2d44d685651961c59874e71d39d7169610a5872a2e46aba3baa330cd5c73573c65718c5d631aa872ea1cc70ab3c2a⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified11 : prism1Modes.m572.check models[5]! input11 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix02112.fits (by decide +kernel)

def input12 : Chunk := ⟨0,
      wordBlock 18 38 0x3aa10ea8c434551d1555c0557166ac65e94a7ac660c658358a2a638f10a3c65a72b2b5a1af2b34672d4b535672b58c76a1c660a9aa31a7072bc2ab10c7221cd18a98b1170539d832a3232a1a3b90670662c4357322c⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified12 : prism1Modes.m410.check models[5]! input12 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix02121.fits (by decide +kernel)

def input13 : Chunk := ⟨0,
      wordBlock 18 60 0x705d9d1167650a1cac94b5256729ab326b819ae6e85a1a1e468d15a826ea0b6a866ee08eb940702ccc0b530622c298f105bc43b73063ccb1332ec06148186a08a7022a41142445312aa90aae4358c53c2a4f391470951e258a09710c5d8127654a1c2a8714a1d52a8872e409c184b182acc8918b1170539d832a3232a1a3b90670662c4357322c ++
      wordBlock 18 3 0xab19519c9c136⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified13 : prism1Modes.m6836.check models[5]! input13 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix021111.fits (by decide +kernel)

def input14 : Chunk := ⟨0,
      wordBlock 18 25 0x206510238b2ac34a10d2d44d685651961c59874e71d39d7169610a5872a2e46aba3baa330cd5c73573c65718c5d631aa872ea1cc70ab3c2a⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified14 : prism1Modes.m518.check models[5]! input14 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix02112.fits (by decide +kernel)

def input15 : Chunk := ⟨0,
      wordBlock 18 56 0x5ab31d9428f10a3d6294dda579198d3a6a5b9ae0685a1a866ee08eba22f02d4c43b73065d19cb52d4d59c8186a08a7022a42aa70aaa42ab91470951cc5478962825982a710c5d8127a8721c529ae268c24a32929c2aa8872c431b90270652c60ab221ccc8934631d58c58b1170539d832a3232a1a3b90670662c4357322c⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified15 : prism1Modes.m356.check models[5]! input15 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix021111.fits (by decide +kernel)

def input16 : Chunk := ⟨0,
      wordBlock 18 55 0x26b5ba3696c08eba22f06d1c1b5b0accc41b710d6c8194191208990229c1122445312ad90d6d235bc53ce44f6913daa51b25470951ea98a0962d258b64710c5d9127a8721d52876aa6b499ad726b89a304a8ca4a364a9c2aa88730612c194b3264d18ab4631d58c58b1170539d832a3232a1a3b90670662c4357322c⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified16 : prism1Modes.m338.check models[5]! input16 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix021111.fits (by decide +kernel)

def groups : List ChunkGroup := [⟨prism1Modes.m6896,[input0]⟩,⟨prism1Modes.m2522,[input1]⟩,⟨prism1Modes.m578,[input2]⟩,⟨prism1Modes.m6734,[input3]⟩,⟨prism1Modes.m416,[input4]⟩,⟨prism1Modes.m6680,[input5]⟩,⟨prism1Modes.m362,[input6]⟩,⟨prism1Modes.m200,[input7]⟩,⟨prism1Modes.m7052,[input8]⟩,⟨prism1Modes.m6890,[input9]⟩,⟨prism1Modes.m1058,[input10]⟩,⟨prism1Modes.m572,[input11]⟩,⟨prism1Modes.m410,[input12]⟩,⟨prism1Modes.m6836,[input13]⟩,⟨prism1Modes.m518,[input14]⟩,⟨prism1Modes.m356,[input15]⟩,⟨prism1Modes.m338,[input16]⟩]

theorem checked : groups.all (fun g => g.check models[5]!) = true := by
  simp [groups,ChunkGroup.check,verified0,verified1,verified2,verified3,verified4,verified5,verified6,verified7,verified8,verified9,verified10,verified11,verified12,verified13,verified14,verified15,verified16]

theorem span6896 : prism1Modes.m6896.Span models[5]! 0 1 :=
  (ModeRow.Span.leaf input0 verified0)

theorem span2522 : prism1Modes.m2522.Span models[5]! 0 1 :=
  (ModeRow.Span.leaf input1 verified1)

theorem span578 : prism1Modes.m578.Span models[5]! 0 1 :=
  (ModeRow.Span.leaf input2 verified2)

theorem span6734 : prism1Modes.m6734.Span models[5]! 0 1 :=
  (ModeRow.Span.leaf input3 verified3)

theorem span416 : prism1Modes.m416.Span models[5]! 0 1 :=
  (ModeRow.Span.leaf input4 verified4)

theorem span6680 : prism1Modes.m6680.Span models[5]! 0 1 :=
  (ModeRow.Span.leaf input5 verified5)

theorem span362 : prism1Modes.m362.Span models[5]! 0 1 :=
  (ModeRow.Span.leaf input6 verified6)

theorem span200 : prism1Modes.m200.Span models[5]! 0 1 :=
  (ModeRow.Span.leaf input7 verified7)

theorem span7052 : prism1Modes.m7052.Span models[5]! 0 1 :=
  (ModeRow.Span.leaf input8 verified8)

theorem span6890 : prism1Modes.m6890.Span models[5]! 0 1 :=
  (ModeRow.Span.leaf input9 verified9)

theorem span1058 : prism1Modes.m1058.Span models[5]! 0 1 :=
  (ModeRow.Span.leaf input10 verified10)

theorem span572 : prism1Modes.m572.Span models[5]! 0 1 :=
  (ModeRow.Span.leaf input11 verified11)

theorem span410 : prism1Modes.m410.Span models[5]! 0 1 :=
  (ModeRow.Span.leaf input12 verified12)

theorem span6836 : prism1Modes.m6836.Span models[5]! 0 1 :=
  (ModeRow.Span.leaf input13 verified13)

theorem span518 : prism1Modes.m518.Span models[5]! 0 1 :=
  (ModeRow.Span.leaf input14 verified14)

theorem span356 : prism1Modes.m356.Span models[5]! 0 1 :=
  (ModeRow.Span.leaf input15 verified15)

theorem span338 : prism1Modes.m338.Span models[5]! 0 1 :=
  (ModeRow.Span.leaf input16 verified16)

end Seven.GateBits.prism1Rows7
