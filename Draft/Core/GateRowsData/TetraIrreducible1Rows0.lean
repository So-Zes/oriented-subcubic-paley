module

public import Draft.Core.GateComputedColumn
public import Draft.Core.GateRankedSpan
public import Draft.Core.GateRowsData.TetraIrreducible1Modes
public import Draft.Core.GateRowsData.TetraPrefixLists

@[expose] public section

/-! # Scalar-representative centre-word blocks -/

namespace Seven.GateBits.TetraIrreducible1Rows0

def input0 : Chunk := ⟨0,
      wordBlock 12 60 0x23031431c3963a642846147154d5656616aa81888a8aa8cb8d3a71b14c8ad1c3a05486727918d0accb19cacd6268ea63d150f615b1ad23642d67681bb1bcad3a45496897928d2a64ac9d12d6467168a796a61acbb1ccaad14d65 ++
      wordBlock 12 39 0xf115c1aa3103943a246054c5615ad6366887aa8888ca8d18d695ba1ba60af1c2dd10d5c0ce1631953644c9712795992a89acec64d630cb165196⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h0 : TetraIrreducible1Modes.m341.check models[0]! input0=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input1 : Chunk := ⟨0,
      wordBlock 12 60 0xc64cd2d152312f13613a142a4ca54a5aa68b74b81c8d495c994a65ba5cd6d160f10f215915c1aa1ac3a23a554b54c6887948d18d6a60acad10d61795aced630f615b1ad23642d67681bb1bcad3a45496897928d2a64ac9d12d64 ++
      wordBlock 12 40 0x3634ce664995b12c890760ad11b3103943a04605485615ad6366728888ca8d095ba1baf1b19c2dcacd5c0ce1631953644c968e712749992a63a89ba4⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h1 : TetraIrreducible1Modes.m347.check models[0]! input1=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input2 : Chunk := ⟨0,
      wordBlock 12 30 0x6b6a5cb13c8dca5d2d0f615b1ad3a654d67167668968e7917968d3a63a64acbaccb1bb1ccaacadd12d15d62d65⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h2 : TetraIrreducible1Modes.m368.check models[0]! input2=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input3 : Chunk := ⟨1,
      wordBlock 12 40 0x19e1aa31c3646526aa6b67a27aa8aa8d6992a5cb0cb13c8dca5d1cd2dd4dd5c0f63a654d67668e7927968d3a63a64acbaccb1bb1ccaacadd15d64d65⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h3 : TetraIrreducible1Modes.m368.check models[0]! input3=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input4 : Chunk := ⟨3,
      wordBlock 12 38 0x4715ad6666b67a67aa8aaa5ca71af1b09ba4ca5cd2d1cd4cd52d5c1ad3a43a654967167668968e7927968d2a64ac9accb1ccaacadd12d62d64⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h4 : TetraIrreducible1Modes.m368.check models[0]! input4=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input5 : Chunk := ⟨7,
      wordBlock 12 34 0x712a8bad3af1b13ba3d2dd4dd5c0f50f615b15e1ab1ad3a43a642d54954d79279681b8d28d3acbaccb1bcaacadd12d15d64d65⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h5 : TetraIrreducible1Modes.m368.check models[0]! input5=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input6 : Chunk := ⟨8,
      wordBlock 12 37 0x3966366aa6b681295b993ad3ba3c2ac8cca4d1cd2dd4cd4dd5c0f615b15e1ab2363a43a654d68e7968d28d3acbaccb1ccaacadd15d64d65⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h6 : TetraIrreducible1Modes.m368.check models[0]! input6=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input7 : Chunk := ⟨9,
      wordBlock 12 32 0x8311754316b18d6a1ba8cad3af1ca4d2dd4dd5c0f50f615e1ad3a654954d68979179681b8d3ac9acbb1ccadd15d64d65⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h7 : TetraIrreducible1Modes.m368.check models[0]! input7=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input8 : Chunk := ⟨10,
      wordBlock 12 38 0x5ad6366b671181281e8d1a89aceaf1b09b11c2aca4d1cd2ad4dd55d5c0f50f615e1ad2363a654954d68968e7917968d2ac9b1ccaad12d64d65⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h8 : TetraIrreducible1Modes.m368.check models[0]! input8=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input9 : Chunk := ⟨11,
      wordBlock 12 33 0x79581e89b993a1bad3af1ba3c2dd2d0f50f615b1ab1ad23642d54d68968e79281b8d28d3ac9acbb1bcaacadd12d15d62d65⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h9 : TetraIrreducible1Modes.m368.check models[0]! input9=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input10 : Chunk := ⟨12,
      wordBlock 12 34 0x54c7128d6a1ba8cad3ae4af1ba3c8cca2ca4d1cd2ad4cd5c0f615b15e1ab3a43a654968979681b8d3acbaccb1ccaad12d62d64⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h10 : TetraIrreducible1Modes.m368.check models[0]! input10=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input11 : Chunk := ⟨13,
      wordBlock 12 41 0x3a55655ad6aa6b17127957aa8aa993a1ba8cad3ba3c2ac2dca4d2dd4dd5c0f515b1ab1ad42d54954d68979281b8d28d3acbb1bb1ccaacadd12d15d64d65⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h11 : TetraIrreducible1Modes.m368.check models[0]! input11=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input12 : Chunk := ⟨21,
      wordBlock 12 35 0x8aa993a66a71a8bb13ba4c8dca2d1cd2ad2dd4dd5515b15e1ab2363a43a642d54954d67167679681bb1bb1ccaacadd12d15d62d65⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h12 : TetraIrreducible1Modes.m368.check models[0]! input12=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input13 : Chunk := ⟨22,
      wordBlock 12 50 0x15c33642b4755655ad67568c68d7167a681e82a82b992993a1ba1ca5ca8cb13ba3ba4c64c8cc8dca4ca5d1cd2dd4dd5c1ab1ad2363a43a642d54d79279681ba64b1bb1ccadd12d15d64d65⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h13 : TetraIrreducible1Modes.m368.check models[0]! input13=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input14 : Chunk := ⟨23,
      wordBlock 12 42 0x88d1a540d43168c74e81381e82ba1ca71a8cba4c2dc8cc8dca4ca5d1cd2dd4cd4dd55d5c15b15e1ad2363a442d54954d67167681ba63a64b1ccadd15d64d65⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h14 : TetraIrreducible1Modes.m368.check models[0]! input14=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input15 : Chunk := ⟨24,
      wordBlock 12 45 0x31c40d46d4716367aa81e82a8aa992a66a71a89a8cb09b0cb11c2dc65c8cca2ca4d1cd2ad4cd4dd52d55d5c15e2363a642d54954d671676689792796b1ccaad12d64d65⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h15 : TetraIrreducible1Modes.m368.check models[0]! input15=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input16 : Chunk := ⟨25,
      wordBlock 12 47 0x85311b1a647163668d6aa7127167aa81281381e82a89b8aa992a1ba5ba71b0bb13c2ac8dca2ca5d2ad2dd4dd5215b2363a654954d67179279681ba63b1bcaacadd12d15d62d65⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h16 : TetraIrreducible1Modes.m368.check models[0]! input16=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input17 : Chunk := ⟨26,
      wordBlock 12 39 0x47154c78e81e82b8aa993a1ca5ba71a89a8cb13ba3ba4c8cca4d1cd2ad4cd52d5c15b1ab2363a43a654967168979681ba63b1bb1ccaad12d62d64⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h17 : TetraIrreducible1Modes.m368.check models[0]! input17=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input18 : Chunk := ⟨27,
      wordBlock 12 57 0x312835b8c1651a531c3644755655ad6756aa6b171171274979588b89b8aa8ab95ba1ca5ca8cb0bb13ba4c2dc65c8dca4ca5d1cd2ad2dd4cd4dd52d55d5c15b1ad3a442d54954d689a64b1bb1ccaacadd12d15d64d65⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h18 : TetraIrreducible1Modes.m368.check models[0]! input18=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input19 : Chunk := ⟨49,
      wordBlock 12 45 0x39646d54b5655ad6b671674a88a89b8cb8d695ba5ca8bae4b14c64c8aca5cd4d1cd2cd2dd4ad52d550f615b1ad3a667668a68e796a63a64acbaccb1bb1ccadd14d15d65⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h19 : TetraIrreducible1Modes.m368.check models[0]! input19=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input20 : Chunk := ⟨50,
      wordBlock 12 41 0x15c19e31e3a84705a878e88a8a88d6992a5cae4b14c8ad2dd4cd55d5c0f63a03a654867267668a68e792796a63a64acbaccb1bb1ccaccadd14d15d64d65⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h20 : TetraIrreducible1Modes.m368.check models[0]! input20=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input21 : Chunk := ⟨51,
      wordBlock 12 47 0x99515c3303643963a546d4704c85605655ad66668c6b67a68888a88c88f0a5bb0cb14c8cca5d1cd2dd4cd55d5c1ad3a654867668e7968d0a63acbb1bb1ccaccadd14d15d64d65⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h21 : TetraIrreducible1Modes.m368.check models[0]! input21=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input22 : Chunk := ⟨52,
      wordBlock 12 47 0x3643ac4604705a85ad6666b674a7a688888a8a88ca8f2992a5ca60ba4c8aca5cd2d1cd2cd4ad4cd52d54d5c1ad3a43a667267668a68e7927968d2a64accb1ccaccadd12d14d64⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h22 : TetraIrreducible1Modes.m368.check models[0]! input22=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input23 : Chunk := ⟨53,
      wordBlock 12 48 0xad0cb19e1a63103963a85655a86b26b671274a7a688a89b8a88c88cb8f095b990992a5bb0bc8aca5d2dd4ad52d5515b3a03a667267668a68e7927968d0a63acbb1bcadd12d15d65⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h23 : TetraIrreducible1Modes.m368.check models[0]! input23=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input24 : Chunk := ⟨54,
      wordBlock 12 50 0xf21ac3363ac4604684704c86666b274a78a88a8ca8cb8f2992a5ba5ca8cb0bb14ba4c8ac8cca4cd2d2cd4ad4cd52d5c0f63a467267668a7928d08d2a63a64acbaccb1bb1ccacd12d14d64⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h24 : TetraIrreducible1Modes.m368.check models[0]! input24=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input25 : Chunk := ⟨55,
      wordBlock 12 48 0xb100f21651ac31c3303603643943ac5656b288b8a88ca8f295b992b0bb14ba4c8ac8cca5d1cd2dd4ad4cd54d55d5c15b3a454867268a7928d2a64accb1bb1ccaccadd14d15d64d65⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h25 : TetraIrreducible1Modes.m368.check models[0]! input25=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input26 : Chunk := ⟨56,
      wordBlock 12 39 0xaf254b5ad74a74e83288a89b8ca95ba1ba8bad4ba3ba4c8ad2dd4cd5c0f615b15e1ad3a43a642d68a79279681b8d2acbaccb1bcadd12d15d64d65⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h26 : TetraIrreducible1Modes.m368.check models[0]! input26=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input27 : Chunk := ⟨57,
      wordBlock 12 39 0x74e81e82883088a8caad4b14ba3ba4ca5cd2d2cd2dd4cd5c0f615b15e2302363a43a642854868a68e7968d08d2acbaccb1ccaccadd14d15d64d65⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h27 : TetraIrreducible1Modes.m368.check models[0]! input27=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input28 : Chunk := ⟨58,
      wordBlock 12 32 0x8288888a88c88d5a1ba8cb0cb14c8cca5cd5d2cd4c0f615e1ad2303a642854879681b8d0acbb1ccaccadd14d15d64d65⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h28 : TetraIrreducible1Modes.m368.check models[0]! input28=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input29 : Chunk := ⟨59,
      wordBlock 12 36 0x5ad74a74e81e83088888a8a88caa8cacaaceb14ca4d4ad4cd55d5c0f615e1ad2302363a642868a68e7968d08d2b1ccacd12d14d64d65⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h29 : TetraIrreducible1Modes.m368.check models[0]! input29=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

theorem span341 : TetraIrreducible1Modes.m341.Ranked models[0]! TetraPrefixes.p0 0 1 :=
  (ModeRow.Ranked.leaf (j:=0) (ids:=TetraPrefixes.p0) input0 (by decide +kernel) h0)

theorem span347 : TetraIrreducible1Modes.m347.Ranked models[0]! TetraPrefixes.p0 0 1 :=
  (ModeRow.Ranked.leaf (j:=0) (ids:=TetraPrefixes.p0) input1 (by decide +kernel) h1)

theorem span368 : TetraIrreducible1Modes.m368.Ranked models[0]! TetraPrefixes.p22 0 28 :=
  (((((ModeRow.Ranked.leaf (j:=0) (ids:=TetraPrefixes.p22) input2 (by decide +kernel) h2).append ((ModeRow.Ranked.leaf (j:=1) (ids:=TetraPrefixes.p22) input3 (by decide +kernel) h3).append (ModeRow.Ranked.leaf (j:=2) (ids:=TetraPrefixes.p22) input4 (by decide +kernel) h4))).append (((ModeRow.Ranked.leaf (j:=3) (ids:=TetraPrefixes.p22) input5 (by decide +kernel) h5).append (ModeRow.Ranked.leaf (j:=4) (ids:=TetraPrefixes.p22) input6 (by decide +kernel) h6)).append ((ModeRow.Ranked.leaf (j:=5) (ids:=TetraPrefixes.p22) input7 (by decide +kernel) h7).append (ModeRow.Ranked.leaf (j:=6) (ids:=TetraPrefixes.p22) input8 (by decide +kernel) h8)))).append (((ModeRow.Ranked.leaf (j:=7) (ids:=TetraPrefixes.p22) input9 (by decide +kernel) h9).append ((ModeRow.Ranked.leaf (j:=8) (ids:=TetraPrefixes.p22) input10 (by decide +kernel) h10).append (ModeRow.Ranked.leaf (j:=9) (ids:=TetraPrefixes.p22) input11 (by decide +kernel) h11))).append (((ModeRow.Ranked.leaf (j:=10) (ids:=TetraPrefixes.p22) input12 (by decide +kernel) h12).append (ModeRow.Ranked.leaf (j:=11) (ids:=TetraPrefixes.p22) input13 (by decide +kernel) h13)).append ((ModeRow.Ranked.leaf (j:=12) (ids:=TetraPrefixes.p22) input14 (by decide +kernel) h14).append (ModeRow.Ranked.leaf (j:=13) (ids:=TetraPrefixes.p22) input15 (by decide +kernel) h15))))).append ((((ModeRow.Ranked.leaf (j:=14) (ids:=TetraPrefixes.p22) input16 (by decide +kernel) h16).append ((ModeRow.Ranked.leaf (j:=15) (ids:=TetraPrefixes.p22) input17 (by decide +kernel) h17).append (ModeRow.Ranked.leaf (j:=16) (ids:=TetraPrefixes.p22) input18 (by decide +kernel) h18))).append (((ModeRow.Ranked.leaf (j:=17) (ids:=TetraPrefixes.p22) input19 (by decide +kernel) h19).append (ModeRow.Ranked.leaf (j:=18) (ids:=TetraPrefixes.p22) input20 (by decide +kernel) h20)).append ((ModeRow.Ranked.leaf (j:=19) (ids:=TetraPrefixes.p22) input21 (by decide +kernel) h21).append (ModeRow.Ranked.leaf (j:=20) (ids:=TetraPrefixes.p22) input22 (by decide +kernel) h22)))).append (((ModeRow.Ranked.leaf (j:=21) (ids:=TetraPrefixes.p22) input23 (by decide +kernel) h23).append ((ModeRow.Ranked.leaf (j:=22) (ids:=TetraPrefixes.p22) input24 (by decide +kernel) h24).append (ModeRow.Ranked.leaf (j:=23) (ids:=TetraPrefixes.p22) input25 (by decide +kernel) h25))).append (((ModeRow.Ranked.leaf (j:=24) (ids:=TetraPrefixes.p22) input26 (by decide +kernel) h26).append (ModeRow.Ranked.leaf (j:=25) (ids:=TetraPrefixes.p22) input27 (by decide +kernel) h27)).append ((ModeRow.Ranked.leaf (j:=26) (ids:=TetraPrefixes.p22) input28 (by decide +kernel) h28).append (ModeRow.Ranked.leaf (j:=27) (ids:=TetraPrefixes.p22) input29 (by decide +kernel) h29))))))


end Seven.GateBits.TetraIrreducible1Rows0
