module

public import Draft.Core.GateComputedColumn
public import Draft.Core.GateRankedSpan
public import Draft.Core.GateRowsData.TetraIrreducible1Modes
public import Draft.Core.GateRowsData.TetraPrefixLists

@[expose] public section

/-! # Scalar-representative centre-word blocks -/

namespace Seven.GateBits.TetraIrreducible1Rows1

def input0 : Chunk := ⟨60,
      wordBlock 12 39 0x2f63a55ad71274a78a79581e83088a89b8ca95b992a1bacaba3d2dd4ad520f615b1ad23023642842d68a68e79281b8d08d2acbb1bcadd12d15d65⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h0 : TetraIrreducible1Modes.m368.check models[0]! input0=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input1 : Chunk := ⟨61,
      wordBlock 12 41 0x54b54c54e74a74e82883088a8a88c895ba1bad4b14ba4c8ac8cca4d2cd4ad4cd5cd630f615b15e2303a43a642868a79681b8d0acbaccb1ccacd12d14d64⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h1 : TetraIrreducible1Modes.m368.check models[0]! input1=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input2 : Chunk := ⟨62,
      wordBlock 12 48 0xaf21653303643a33a55655ad6326b271279583289b8ca992a1ba8cacaae3b14ba3c2dc8ac8cca4ca5d2dd4ad4cd5c15b1ad42d54868a79281b8d2acbb1bb1ccaccadd14d15d64d65⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h2 : TetraIrreducible1Modes.m368.check models[0]! input2=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input3 : Chunk := ⟨63,
      wordBlock 12 40 0xf242c54b54e5ad74a8cb95b992a1ca5cb14c2cc64d1cd2cd4ad4cd5c0f615b15e1ad2363a43a667679279681b8d2a63a64acbaccb1bb1cd14d64d65⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h3 : TetraIrreducible1Modes.m368.check models[0]! input3=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input4 : Chunk := ⟨64,
      wordBlock 12 34 0x54e5a85ad8d695ba1cc64d1cd54d5cd630f615b15e1ad2302363a43a642842d67679279681ba63a64acbaccb1bb1cd14d15d64⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h4 : TetraIrreducible1Modes.m368.check models[0]! input4=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input5 : Chunk := ⟨65,
      wordBlock 12 41 0x54e5655a85ad67074e78e7a68288308c88cb8d5990a1ca5bb0bb0cb14ba4cd5d1cd2dd550f615e1ad2303a43a642842d7968d0a63acbb1bb1cd14d15d65⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h5 : TetraIrreducible1Modes.m368.check models[0]! input5=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input6 : Chunk := ⟨66,
      wordBlock 12 36 0x31e54e5ad7a681e8288308328ca8f2990992a5cc64cd5d1cd2cd550f615e1ad2302363a03a64286727927968d2a64accb1cd12d14d65⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h6 : TetraIrreducible1Modes.m368.check models[0]! input6=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input7 : Chunk := ⟨67,
      wordBlock 12 43 0xa1e22854b5ad63263667071674a78e81e8288308328ca8cb8f295b990992a5bacaba3cd2d10d4ad5215b1ad2302363a03a64287927968d08d2a63acbb1bd12d65⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h7 : TetraIrreducible1Modes.m368.check models[0]! input7=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input8 : Chunk := ⟨68,
      wordBlock 12 42 0x42c54b54e79481e8ca8cb8f295ba1ca5cb0cb14ba4c2cc64d1cd2cd4cd5cd630f615b15e2363a43a667267679681b8d08d2a63a64acbaccb1bb1cd12d14d64⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h8 : TetraIrreducible1Modes.m368.check models[0]! input8=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input9 : Chunk := ⟨69,
      wordBlock 12 40 0xf233054b5655ad79582883095b990992a1ca5cae3b0cba4c64cd4cd5d1cd2dd4ad5215b1ad2303a03a442842d6727928d2a64acbaccb1cd14d15d65⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h9 : TetraIrreducible1Modes.m368.check models[0]! input9=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input10 : Chunk := ⟨70,
      wordBlock 12 42 0x46d54b54e74a7947a688a88b89b95ba1ca66a8bb14ba3ba4c2cc2dc8aca5d1cd2cd2dd4ad52d5515b15e2363a43a642d67668a79681bb1bb1ccadd14d15d65⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h10 : TetraIrreducible1Modes.m368.check models[0]! input10=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input11 : Chunk := ⟨71,
      wordBlock 12 46 0x3364705ad67068868c78e7a681e8308888a8992a1ca5ca60a8cb14ba3ba4c65c8cca5d1cd4cd5c1ad2302363a43a642842d54879279681ba64b1bb1ccaccadd14d15d64d65⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h11 : TetraIrreducible1Modes.m368.check models[0]! input11=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input12 : Chunk := ⟨72,
      wordBlock 12 38 0x68c7907958a8990a1ca8cb14ba4c8cca4ca5d2dd4cd54d55d5c15b15e1ad2302363a03a442842d54867681ba63a64b1ccaccadd14d15d64d65⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h12 : TetraIrreducible1Modes.m368.check models[0]! input12=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input13 : Chunk := ⟨73,
      wordBlock 12 45 0x33046d54e5a874a7a681e82883083288a990992a66a8cb0cb14c2dc65c8aca4d1cd2cd4ad4cd54d55d5c15e2302363a03a642842d67668a792796b1ccacd12d14d64d65⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h13 : TetraIrreducible1Modes.m368.check models[0]! input13=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input14 : Chunk := ⟨74,
      wordBlock 12 47 0x14b2283363604705655a863267071674a78e7a681281e82883083288a95b992a1ba5ba8bb0bc8aca5d2dd4ad5215b2302363a03a642854868a79279681ba63b1bcadd12d15d65⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h14 : TetraIrreducible1Modes.m368.check models[0]! input14=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input15 : Chunk := ⟨75,
      wordBlock 12 47 0x1ac22c33636447067074a78e7a682883088a95ba1ca5ba8cb14ba3ba4c2cc8ac8cca4d2cd4ad4cd52d54d5cd6315b2302363a43a642854868a79681ba63b1bb1ccacd12d14d64⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h15 : TetraIrreducible1Modes.m368.check models[0]! input15=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input16 : Chunk := ⟨76,
      wordBlock 12 44 0x4705ad67079583088a88b8a8990a1ca5ca60a8cb14ba4c2dc8ac8cca4ca5d1cd2dd4cd54d55d5c15b1ad2303a03a442842d54868aa64b1bb1ccaccadd14d15d64d65⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h16 : TetraIrreducible1Modes.m368.check models[0]! input16=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input17 : Chunk := ⟨77,
      wordBlock 12 48 0xa5e1ac2262f63963ac46d54b54e5ad6366b674a78a81e8cb95b992a66ad4ae4ba4c2dc65ca5d4ad4cd54d55d5c0f615b15e1ad2363a43a642d67668e7927968d2acbacccadd64d65⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h17 : TetraIrreducible1Modes.m368.check models[0]! input17=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input18 : Chunk := ⟨78,
      wordBlock 12 41 0x19e2f688a8a88d695b992a1ca5ca60ba4c2cc2dc64c65c8aca8d4cd54d55d5c0f615b15e2303a43a642842d54867267668a68e792796a64acbaccd64d65⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h18 : TetraIrreducible1Modes.m368.check models[0]! input18=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input19 : Chunk := ⟨79,
      wordBlock 12 39 0x2f63963a54085655ad8308d58d695ba1ca5cacec2cc64ca5d4cd54d55d5c0f615b15e1ad2302363a642842d54867668e79681ba63a64cadd64d65⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h19 : TetraIrreducible1Modes.m368.check models[0]! input19=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input20 : Chunk := ⟨80,
      wordBlock 12 41 0x2f654e5a863665278a88888a8a88d58d6990992a5ca60a8caceba4c2dc65c8aca5cd5d550f615e1ad2363a43a642d67267668a68e792796a64caccadd65⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h20 : TetraIrreducible1Modes.m368.check models[0]! input20=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input21 : Chunk := ⟨81,
      wordBlock 12 35 0x6567a683088a8ca8cb8f295ba1ba5bacaba3c8acd2cd5d4ad5215b1ad2303a03a642854867267668a68e79279681b8d2a63acbd65⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h21 : TetraIrreducible1Modes.m368.check models[0]! input21=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input22 : Chunk := ⟨82,
      wordBlock 12 39 0x54e74e78e82888a8cb8d695ba1ba5ca8cae4ba4c8ac8cca4d4cd54d5cd630f615b15e2303a43a642854867268a79279681ba63a64acbacccacd64⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h22 : TetraIrreducible1Modes.m368.check models[0]! input22=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input23 : Chunk := ⟨83,
      wordBlock 12 38 0x47079581082888a8ca95b992a60a8cba3ba4c2dc65c8ac8cca4d4ad4cd54d55d5c15b1ad2303a442842d54867268a7928d2a64acbcacd64d65⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h23 : TetraIrreducible1Modes.m368.check models[0]! input23=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input24 : Chunk := ⟨84,
      wordBlock 12 44 0x1ac2263363ac46546d5ad7947a683288a89b8cba1ca66acaae3b14ba4c2cc2dc65c8aca5cd2cd5d1cd2c1ad2363a43a642d67668a68e79681b8d2acbb1bb1ccadd14⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h24 : TetraIrreducible1Modes.m368.check models[0]! input24=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input25 : Chunk := ⟨85,
      wordBlock 12 34 0x8caa66ac8acaaceb14ba3ba4c2dc8aca8cd2d1c0f61ad2302363a43a642842d67267668a68e79279681b8d08d2b1bb1cd14d15⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h25 : TetraIrreducible1Modes.m368.check models[0]! input25=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input26 : Chunk := ⟨86,
      wordBlock 12 41 0x31c3304304654c85a85ad6667947a683088889b8a88cba1ca66ae3b0cb14ba4c2dc65ca5d1c1ad2303a43a642842d67668e79681b8d0acbb1ccadd14d15⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h26 : TetraIrreducible1Modes.m368.check models[0]! input26=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input27 : Chunk := ⟨87,
      wordBlock 12 36 0x83088888a8ca992a5ca60acaaceb1eba4c65c8ac8cca5cd2d100f61ad2302363a43a642867267668a68e7927968d08d2a64caccadd12⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h27 : TetraIrreducible1Modes.m368.check models[0]! input27=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input28 : Chunk := ⟨88,
      wordBlock 12 38 0x5a883288a89b8a88cb8f08f2a60a66a8bacab1ec2dc8aca5cd2cd5d100f62302363a03a642842d67267668a68e79279681b8d08d2acbcadd12⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h28 : TetraIrreducible1Modes.m368.check models[0]! input28=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input29 : Chunk := ⟨89,
      wordBlock 12 51 0x5ac0cb1ac22622c31431c3363ac43071678e7a682888a89b8a88c88cba1ba1ca5ca8cae3b14ba3ba4c2cc64c8ac8cca4d1cd2c2302363a43a642867268a79279681b8d0a64acbb1bb1ccacd14⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h29 : TetraIrreducible1Modes.m368.check models[0]! input29=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

theorem span368 : TetraIrreducible1Modes.m368.Ranked models[0]! TetraPrefixes.p22 28 58 :=
  (((((ModeRow.Ranked.leaf (j:=28) (ids:=TetraPrefixes.p22) input0 (by decide +kernel) h0).append ((ModeRow.Ranked.leaf (j:=29) (ids:=TetraPrefixes.p22) input1 (by decide +kernel) h1).append (ModeRow.Ranked.leaf (j:=30) (ids:=TetraPrefixes.p22) input2 (by decide +kernel) h2))).append (((ModeRow.Ranked.leaf (j:=31) (ids:=TetraPrefixes.p22) input3 (by decide +kernel) h3).append (ModeRow.Ranked.leaf (j:=32) (ids:=TetraPrefixes.p22) input4 (by decide +kernel) h4)).append ((ModeRow.Ranked.leaf (j:=33) (ids:=TetraPrefixes.p22) input5 (by decide +kernel) h5).append (ModeRow.Ranked.leaf (j:=34) (ids:=TetraPrefixes.p22) input6 (by decide +kernel) h6)))).append ((((ModeRow.Ranked.leaf (j:=35) (ids:=TetraPrefixes.p22) input7 (by decide +kernel) h7).append (ModeRow.Ranked.leaf (j:=36) (ids:=TetraPrefixes.p22) input8 (by decide +kernel) h8)).append ((ModeRow.Ranked.leaf (j:=37) (ids:=TetraPrefixes.p22) input9 (by decide +kernel) h9).append (ModeRow.Ranked.leaf (j:=38) (ids:=TetraPrefixes.p22) input10 (by decide +kernel) h10))).append (((ModeRow.Ranked.leaf (j:=39) (ids:=TetraPrefixes.p22) input11 (by decide +kernel) h11).append (ModeRow.Ranked.leaf (j:=40) (ids:=TetraPrefixes.p22) input12 (by decide +kernel) h12)).append ((ModeRow.Ranked.leaf (j:=41) (ids:=TetraPrefixes.p22) input13 (by decide +kernel) h13).append (ModeRow.Ranked.leaf (j:=42) (ids:=TetraPrefixes.p22) input14 (by decide +kernel) h14))))).append ((((ModeRow.Ranked.leaf (j:=43) (ids:=TetraPrefixes.p22) input15 (by decide +kernel) h15).append ((ModeRow.Ranked.leaf (j:=44) (ids:=TetraPrefixes.p22) input16 (by decide +kernel) h16).append (ModeRow.Ranked.leaf (j:=45) (ids:=TetraPrefixes.p22) input17 (by decide +kernel) h17))).append (((ModeRow.Ranked.leaf (j:=46) (ids:=TetraPrefixes.p22) input18 (by decide +kernel) h18).append (ModeRow.Ranked.leaf (j:=47) (ids:=TetraPrefixes.p22) input19 (by decide +kernel) h19)).append ((ModeRow.Ranked.leaf (j:=48) (ids:=TetraPrefixes.p22) input20 (by decide +kernel) h20).append (ModeRow.Ranked.leaf (j:=49) (ids:=TetraPrefixes.p22) input21 (by decide +kernel) h21)))).append ((((ModeRow.Ranked.leaf (j:=50) (ids:=TetraPrefixes.p22) input22 (by decide +kernel) h22).append (ModeRow.Ranked.leaf (j:=51) (ids:=TetraPrefixes.p22) input23 (by decide +kernel) h23)).append ((ModeRow.Ranked.leaf (j:=52) (ids:=TetraPrefixes.p22) input24 (by decide +kernel) h24).append (ModeRow.Ranked.leaf (j:=53) (ids:=TetraPrefixes.p22) input25 (by decide +kernel) h25))).append (((ModeRow.Ranked.leaf (j:=54) (ids:=TetraPrefixes.p22) input26 (by decide +kernel) h26).append (ModeRow.Ranked.leaf (j:=55) (ids:=TetraPrefixes.p22) input27 (by decide +kernel) h27)).append ((ModeRow.Ranked.leaf (j:=56) (ids:=TetraPrefixes.p22) input28 (by decide +kernel) h28).append (ModeRow.Ranked.leaf (j:=57) (ids:=TetraPrefixes.p22) input29 (by decide +kernel) h29))))))


end Seven.GateBits.TetraIrreducible1Rows1
