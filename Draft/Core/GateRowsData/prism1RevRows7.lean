module

public import Draft.Core.GateRowsData.Suffix021111
public import Draft.Core.GateRowsData.Suffix02112
public import Draft.Core.GateRowsData.Suffix02121
public import Draft.Core.GateRowsData.prism1RevModes
public import Draft.Core.GateBlockSpan

@[expose] public section

/-! # Checked boundary blocks for the prism1Rev elementary gate -/

namespace Seven.GateBits.prism1RevRows7

def input0 : Chunk := ⟨0,
      wordBlock 18 55 0x1ad8b73141cc998126e04ec89bb6278c8c15231549428650e299a9696e0a5b969730a99b2b132b8bab0899c6a833971d2d434b562e038dc23398553a0e5708d62156528de22378949e2558508e540e9508e96e4ae03ab909ae43ac255ca427290ed2d4b54a4d54383b8a173846754384a9505c78a9630b1ae15b550b⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified0 : prism1RevModes.m6896.check models[11]! input0 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix021111.fits (by decide +kernel)

def input1 : Chunk := ⟨0,
      wordBlock 18 50 0x8126ea708b0c2ecc50b99b31aa0ca2874b0ad2cab4b50d2d5b50990ed485d8919b90880e2e038b8153809102154088d3a0e5885562236528d94a46b625e2528103a04238508e540e9508e96e4ae156b909b094ac255ca43b4b52d52903b8a173846754384a9505c78a9630b1ae15b550b⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified1 : prism1RevModes.m2522.check models[11]! input1 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix021111.fits (by decide +kernel)

def input2 : Chunk := ⟨0,
      wordBlock 18 26 0x1467060ea18544833238ca9045c65a95a78c799b1e6a0822c638b1a6b8abb08b2942ca56cb42f4c99d7420c21538854e2234508d54238a03a3815⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified2 : prism1RevModes.m578.check models[11]! input2 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix02112.fits (by decide +kernel)

def input3 : Chunk := ⟨0,
      wordBlock 18 39 0x1615473141d59c85a8216a59428650e19838666a5a0baa8332a9c22e2eab8caae66cc25c71aa0ce2c73971cecc8a80e3708d3a0e5085562155888e14239503a5423998543b8a173846754384a9505c78a9630b1ae15b550b⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified3 : prism1RevModes.m6734.check models[11]! input3 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix02121.fits (by decide +kernel)

def input4 : Chunk := ⟨0,
      wordBlock 18 32 0x4e9594a5661671cc997567216a099a8282eab8caae650c25c71aa0c6ccb3b322508ca80e2e038b8154e83942155885562238508e5423173846754384a9505c78a9630b1ae15b550b⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified4 : prism1RevModes.m416.check models[11]! input4 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix02121.fits (by decide +kernel)

def input5 : Chunk := ⟨0,
      wordBlock 18 51 0x2049b89bb650a19438a66a0a0caa96e0a5b96a708acc2ec65cb8bab08b1c6a831b32ce5c74b50d2d58a80e2e054e8154e83952235885562236508d94a36b625e25278956540e9508e6615a5b92b909ae43ac255ca03b290ed2d4b54a3d52903b8a173846754384a9505c78a9630b1ae15b550b⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified5 : prism1RevModes.m6680.check models[11]! input5 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix021111.fits (by decide +kernel)

def input6 : Chunk := ⟨0,
      wordBlock 18 53 0x1026d52959a38a8126e049c813b226ed8b02e50e2a0cca96e0b1942c65cb8baae66cc6a831b32cacab3971cec234554d2d4358a52a038b8153708ce8154e83942155488d62156528d94a46b625e2a38508e340e9503a6615a5b92b909ca43b4b52d52903b8a173846754384a9505c78a9630b1ae15b550b⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified6 : prism1RevModes.m362.check models[11]! input6 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix021111.fits (by decide +kernel)

def input7 : Chunk := ⟨0,
      wordBlock 18 35 0x1317152959cc9975671dca085a9666a5a0baa8332a99b2a708b8baae66cc25c71aa0cec233b322708e46152a038b80e4e83942155888e14239503a54230ee285ce1384a9505c78a9630b1ae15b550b⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified7 : prism1RevModes.m200.check models[11]! input7 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix02112.fits (by decide +kernel)

def input8 : Chunk := ⟨0,
      wordBlock 18 27 0x519c1838460ea18544833238ca9046c55171a78c79941e65479a8208998e2c69ae2aec22bb32b29434d51d72835d0838854e2235503954238e03a3815⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified8 : prism1RevModes.m7052.check models[11]! input8 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix02121.fits (by decide +kernel)

def input9 : Chunk := ⟨0,
      wordBlock 18 56 0x94286a708ac42ab8f6b0c6ecc50b99531aa0c9c234a98d4287510ad5533555b0ee485cc9175245d6319e90a80e2e054dc2338648e1a44e83942155452551645708d62156519195a46b225e3958508e30c98c34a540e998569664ae326b8ceb0b4ac312ca2272949d55903b8a173846754384a9505c78a9630b1ae15b550b⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified9 : prism1RevModes.m6890.check models[11]! input9 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix021111.fits (by decide +kernel)

def input10 : Chunk := ⟨0,
      wordBlock 18 55 0x266a5a0caab908b3142e32ab99430971c6a8328adca423292acec234b54d4267510ad556c3ace0ee485cc91758c676419e54a80e2e038cc153708ce192398551a234e839421554591621565191ac8978e4a14238983a30c99503a6615a5992b8ceb0c4b2949d2c4b55640ee285ce119d50e12a54171e2a58c2c6b856⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified10 : prism1RevModes.m1058.check models[11]! input10 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix021111.fits (by decide +kernel)

def input11 : Chunk := ⟨0,
      wordBlock 18 27 0x60ea18550832a38ca9045c411b1545c65a95a66c69e31e65479a8208b18e2c69ae2a6ccabb08b29432d08d32674d51d7280c2153888d14238a03a3815⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified11 : prism1RevModes.m572.check models[11]! input11 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix02112.fits (by decide +kernel)

def input12 : Chunk := ⟨0,
      wordBlock 18 36 0x52959859c75671dc997728216a599a82832aa0ccaa708b8caae66cc25c71aa0ce2c73b08cecc9280e2a038dc234e83942155885614239503a5423998543b8a173846754384a9505c78a9630b1ae15b550b⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified12 : prism1RevModes.m410.check models[11]! input12 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix02121.fits (by decide +kernel)

def input13 : Chunk := ⟨0,
      wordBlock 18 58 0x40d6d09717915a045c813da26ad89e322c0b8c5529625a5cc2b10aae35ab8f1b0c6ec654ca2b72b0acacab4a16d2a63545cd62943ace0eb485d491758c67a438648e1a43a05551645488d94236519195a478855e3958c32630d28d03ab8c9ae33ac215b0c4b2889d508f5563d55903b8a173846754384a9505c78a9630b1ae15b550b⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified13 : prism1RevModes.m6836.check models[11]! input13 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix021111.fits (by decide +kernel)

def input14 : Chunk := ⟨0,
      wordBlock 18 27 0x60ea18550832a38ca9045c411b1545c65a95a66c69e31e65479a8208b18e2c69ae2a6ccabb08b29432d08d32674d51d7280c2153888d14238a03a3815⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified14 : prism1RevModes.m518.check models[11]! input14 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix02112.fits (by decide +kernel)

def input15 : Chunk := ⟨0,
      wordBlock 18 56 0x7314204f68b02e66a5a0caa98e1a9c22b30bb1942c65cb99530971ca2b72b0ace5c73b08d2a6350a1d556f555c0ee485cc91758c67642e038dc233a05542155419152235885594646b225e39278e5614238d03a6615a5992b8c9ae33ac2d2b0c4b2949d2c4b5563d55903b8a173846754384a9505c78a9630b1ae15b550b⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified15 : prism1RevModes.m356.check models[11]! input15 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix021111.fits (by decide +kernel)

def input16 : Chunk := ⟨0,
      wordBlock 18 56 0xa99b2b936b0c6ee66cc6ccb28adcec234a98d426750a1d442b554c0eb385d6319e54a80e2e038b81538648e1a4508555149545915c235885594a365691ad897894a14238c32630d28e83a540e9508e6615a599296e4ae426c255ca227290eca5274b12d2d4b54a4d558c3b8a173846754384a9505c78a9630b1ae15b550b⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified16 : prism1RevModes.m338.check models[11]! input16 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix021111.fits (by decide +kernel)

def groups : List ChunkGroup := [⟨prism1RevModes.m6896,[input0]⟩,⟨prism1RevModes.m2522,[input1]⟩,⟨prism1RevModes.m578,[input2]⟩,⟨prism1RevModes.m6734,[input3]⟩,⟨prism1RevModes.m416,[input4]⟩,⟨prism1RevModes.m6680,[input5]⟩,⟨prism1RevModes.m362,[input6]⟩,⟨prism1RevModes.m200,[input7]⟩,⟨prism1RevModes.m7052,[input8]⟩,⟨prism1RevModes.m6890,[input9]⟩,⟨prism1RevModes.m1058,[input10]⟩,⟨prism1RevModes.m572,[input11]⟩,⟨prism1RevModes.m410,[input12]⟩,⟨prism1RevModes.m6836,[input13]⟩,⟨prism1RevModes.m518,[input14]⟩,⟨prism1RevModes.m356,[input15]⟩,⟨prism1RevModes.m338,[input16]⟩]

theorem checked : groups.all (fun g => g.check models[11]!) = true := by
  simp [groups,ChunkGroup.check,verified0,verified1,verified2,verified3,verified4,verified5,verified6,verified7,verified8,verified9,verified10,verified11,verified12,verified13,verified14,verified15,verified16]

theorem span6896 : prism1RevModes.m6896.Span models[11]! 0 1 :=
  (ModeRow.Span.leaf input0 verified0)

theorem span2522 : prism1RevModes.m2522.Span models[11]! 0 1 :=
  (ModeRow.Span.leaf input1 verified1)

theorem span578 : prism1RevModes.m578.Span models[11]! 0 1 :=
  (ModeRow.Span.leaf input2 verified2)

theorem span6734 : prism1RevModes.m6734.Span models[11]! 0 1 :=
  (ModeRow.Span.leaf input3 verified3)

theorem span416 : prism1RevModes.m416.Span models[11]! 0 1 :=
  (ModeRow.Span.leaf input4 verified4)

theorem span6680 : prism1RevModes.m6680.Span models[11]! 0 1 :=
  (ModeRow.Span.leaf input5 verified5)

theorem span362 : prism1RevModes.m362.Span models[11]! 0 1 :=
  (ModeRow.Span.leaf input6 verified6)

theorem span200 : prism1RevModes.m200.Span models[11]! 0 1 :=
  (ModeRow.Span.leaf input7 verified7)

theorem span7052 : prism1RevModes.m7052.Span models[11]! 0 1 :=
  (ModeRow.Span.leaf input8 verified8)

theorem span6890 : prism1RevModes.m6890.Span models[11]! 0 1 :=
  (ModeRow.Span.leaf input9 verified9)

theorem span1058 : prism1RevModes.m1058.Span models[11]! 0 1 :=
  (ModeRow.Span.leaf input10 verified10)

theorem span572 : prism1RevModes.m572.Span models[11]! 0 1 :=
  (ModeRow.Span.leaf input11 verified11)

theorem span410 : prism1RevModes.m410.Span models[11]! 0 1 :=
  (ModeRow.Span.leaf input12 verified12)

theorem span6836 : prism1RevModes.m6836.Span models[11]! 0 1 :=
  (ModeRow.Span.leaf input13 verified13)

theorem span518 : prism1RevModes.m518.Span models[11]! 0 1 :=
  (ModeRow.Span.leaf input14 verified14)

theorem span356 : prism1RevModes.m356.Span models[11]! 0 1 :=
  (ModeRow.Span.leaf input15 verified15)

theorem span338 : prism1RevModes.m338.Span models[11]! 0 1 :=
  (ModeRow.Span.leaf input16 verified16)

end Seven.GateBits.prism1RevRows7
