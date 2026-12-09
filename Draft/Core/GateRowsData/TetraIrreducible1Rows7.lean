module

public import Draft.Core.GateComputedColumn
public import Draft.Core.GateRankedSpan
public import Draft.Core.GateRowsData.TetraIrreducible1Modes
public import Draft.Core.GateRowsData.TetraPrefixLists

@[expose] public section

/-! # Scalar-representative centre-word blocks -/

namespace Seven.GateBits.TetraIrreducible1Rows7

def input0 : Chunk := ⟨18,
      wordBlock 12 60 0xd632882c82ce30830e3484154d051555059565e71e8608a08e09609639a3c32c72cf2d320ce0d614b1631951a31a531031631e46047056066683288888b8a88c88ca8f08f20f615b1ad42d54867267679281b8d08d2b1bd12d15 ++
      wordBlock 12 8 0x360632a60a66ba3ca8cd2d2d⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h0 : TetraIrreducible1Modes.m446.check models[0]! input0=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input1 : Chunk := ⟨19,
      wordBlock 12 60 0xa8bb0bc64ca8d102882cc30834c34e38c51055065e75e8238638a08a3a2ca6caecbaccf2d7214b14e16316621c21e22c3103943ac56066688888b8a88ca8f2ad4d4ad4cd5c15b15e2363a454867679281b8d2a63a64accb1bd64 ++
      wordBlock 12 14 0x40e45641b41e43647611b1ac33042c54e656688a5c⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h1 : TetraIrreducible1Modes.m446.check models[0]! input1=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input2 : Chunk := ⟨20,
      wordBlock 12 60 0xa8cb0bd2dd5428c2cc34c38c4504555155958238608a09a09a3a6caacaecbacc32cf2d32d721951a31a53903943a83ac4604654708328888a88ca8f2ad4c8cd4ad4cd5c1ad3a03a442d79281b8d2a64accb1bcaccadd12d15d64 ++
      wordBlock 12 10 0xad3645ad63268c71274a795a5ca60⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h2 : TetraIrreducible1Modes.m446.check models[0]! input2=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input3 : Chunk := ⟨21,
      wordBlock 12 60 0x38838c4554d051055059565e71e8608e09639a0a6caacbacc72cf2d320ce0d614b1631951a531031631e3903943a83ac46046547056066688888b8a88c88ca8f08f2c8c0f615b1ad3a03a45486726768d08d2a64b1bcaccadd12 ++
      wordBlock 12 15 0x4f0af23605ad68889ba5caced10d60d6328828c2ce348⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h3 : TetraIrreducible1Modes.m446.check models[0]! input3=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input4 : Chunk := ⟨22,
      wordBlock 12 60 0x95b992ae4b0bba4c2dca5d1028828e2ce30834834c38c4154d551055061e69e8a08a3963aecbaccf2d720ce0d50d614b16321e3103943ac56088888b8a88ca8f2ad4d4ad4cd5c0f615b2363a442d54868e7928d2accb1bcadd64 ++
      wordBlock 12 23 0xaa8b28d301a441e43655c5706a67a4af2af6d5b11b1ac3303646366b674a78a81e89b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h4 : TetraIrreducible1Modes.m446.check models[0]! input4=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input5 : Chunk := ⟨23,
      wordBlock 12 60 0x2ce30830e34c38c4504d051051559565e71e8238608e09a3aecbacc32c72cf2d32d720ce0d61951a31a531031631e3943ac4604706668328c88ca8f08f2ad4d4ad4cd5c0f61ad3a442d67267679281b8d08d2accb1bd12d15d64 ++
      wordBlock 12 16 0xaf6b12d1b0f223233636463274a78aa1ba60a66b0bc2dd2d⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h5 : TetraIrreducible1Modes.m446.check models[0]! input5=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input6 : Chunk := ⟨24,
      wordBlock 12 60 0xa5ca8bb0bba3c64ca8d6328830834e41551559561e65e75e8638a08a39609639a3a2ca6cc32d3214b14e1631661951a31a521c21e22c31056066683288888b8a8d4cd5c15b15e1ad23642d54867679281ba63a64b1bd12d15d64 ++
      wordBlock 12 8 0x41b41c11b19b3a35ad68895b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h6 : TetraIrreducible1Modes.m446.check models[0]! input6=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input7 : Chunk := ⟨25,
      wordBlock 12 60 0x34c34e38c45559561e65e75e8238609639a0a2ca6caacaecbaccf2d7214b14e1661951a521c21e22c3903943a83ac4604654706668888a88ca8f2ad4c8cd4ad4cd5c15b15e1ad2363a03a467679281b8d2a63a64acccaccadd64 ++
      wordBlock 12 10 0xc9c42c63668868ca1ba1cd54d632cc⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h7 : TetraIrreducible1Modes.m446.check models[0]! input7=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input8 : Chunk := ⟨26,
      wordBlock 12 60 0xba4c2dc65ca5cd5d2d20e28c2ce38c4554d551559059561e69e8238608a09a09a3a6caacbacc32d320ce0d50d61951a31a521e3903943a83ac4604654708328888a8c8c0f61ad2363a03a442d68e79281ba64b1bcaccadd12d15 ++
      wordBlock 12 14 0x22d7a4af60ed5ad68c7958d5a5ca60a8caceb0bba3⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h8 : TetraIrreducible1Modes.m446.check models[0]! input8=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input9 : Chunk := ⟨27,
      wordBlock 12 60 0x20c28e30830e34c34e4504d551061e69e71e75e8238608638e0a2ca6cc72cf2d320ce0d50d614b14e16316621c21e22c31031631e4604706668c88ca8f08f2d4cd5c0f615b15e23642d67267668e81b8d08d2a63a64cadd12d64 ++
      wordBlock 12 13 0x8adb122f054b54e6b671681eacaaceb1ec2dd63⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h9 : TetraIrreducible1Modes.m446.check models[0]! input9=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input10 : Chunk := ⟨42,
      wordBlock 12 60 0x34e4d14d551559561a69971a79a8229a2a29a2ca6caa9ae9c74cb5cf5d32d35d740cd0ce0d50d614e19521c22c4194314356a97a27aa82a832a74ad1af1c8dd1ad4cd5c0f50f623423642967668968e79281aa64ac9d12d15d64 ++
      wordBlock 12 21 0x89988d88e1761aa2f654e74e7958d58d6a5ca89aceb1ac64ca9cd5d2a20e2ce⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h10 : TetraIrreducible1Modes.m446.check models[0]! input10=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input11 : Chunk := ⟨43,
      wordBlock 12 60 0x38838c4504554d051059059565a71a8628e2a2ca6caacbacc34c75cb4cb5cf2d32d740ce0d614e19521c22c3103163903943ac4704756628888c88ca8f08f2a74c8cc8dd1ad4cd5c0f62342363a46726768d08d2a64cacd12d64 ++
      wordBlock 12 22 0xf217633642c4c854e63668874e990a5cac8ba4c62d10d2a2882ce30830e34c34e⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h11 : TetraIrreducible1Modes.m446.check models[0]! input11=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input12 : Chunk := ⟨44,
      wordBlock 12 60 0x455510550551590595619699719759a29a6caa9aacae9b29bacc35c74c75cb4cb5cf50cd0ce0d50d61953103903943ac4194314354704755595616a9888a74ad1af1b11c8cc8d0f50f62363a442954854968968ea64ac9b19cac ++
      wordBlock 12 18 0x1ac6707497958198d58d6a5cae1cd5d10d6120e28e2ce34838c415⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h12 : TetraIrreducible1Modes.m446.check models[0]! input12=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input13 : Chunk := ⟨45,
      wordBlock 12 60 0xaa9bacc72cb5cf5d32d72d740cd0ce0d50d63103163943ac4194354705595616626a97a17a27a97aa8c88ca8f08f2ad1ad4af1af4c8dd1ad4ad4cd5ad5c0f50f62363a442954967267668968e7917928d08d2ac9accd12d62d64 ++
      wordBlock 12 18 0xca9d2a28e30830e34c38c41545051059175a79a8628e29629a2a29⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h13 : TetraIrreducible1Modes.m446.check models[0]! input13=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input14 : Chunk := ⟨46,
      wordBlock 12 60 0x30e3484154d051555159561a65a69971971a75979a8628e29a2aa9b29c32c35c72cf2d32d350ce0d61953103164354705595616626a97a27aa82a8328888c88ca8f08f2b11d1a0f654854967267668979281a8d08d2b19d12d15 ++
      wordBlock 12 19 0x870a76b310761592354c86b1a62ac8b09c2aca9d2ad612882c82ce308⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h14 : TetraIrreducible1Modes.m446.check models[0]! input14=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input15 : Chunk := ⟨47,
      wordBlock 12 60 0x79a8e29629a2a2ca6caa9ae9aecb29ba9bacc34c74cf2cf4d72d7414e21c22c3103943ac5595616a97a17a27a97aa8888ca8f2a74ad1ad4af1af4b11d4ad4cd5ad5c2342363a45485496766897917928d2a64ac9accb19d62d64 ++
      wordBlock 12 19 0x3304c95a96746886b1a5cc64ca9d112cc30834c34e4d151159171975a⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h15 : TetraIrreducible1Modes.m446.check models[0]! input15=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input16 : Chunk := ⟨48,
      wordBlock 12 60 0x9629a2aacae9aecba9bacc32c74c75cb4cb5cf4d35d72d741953903943ac4354704755595617a17a27a97aa82a8328888ca8f2a74ad1ad4af1af4c8cc8dd1ad4ad4cd5ad5c3a454979179281a8d2a64ac9acccacd12d15d62d64 ++
      wordBlock 12 20 0x15a2f45a9632675a5ca8cc2ad2a28828c34c51555159561a71a75a79a822⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h16 : TetraIrreducible1Modes.m446.check models[0]! input16=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input17 : Chunk := ⟨49,
      wordBlock 12 60 0x30e34838838c4d051051155059565a6997598628e2a6caa9aacb29bacc75cb5cf2d320ce0d61953103163903943ac4704755595616626a98888c88ca8f08f2a74b11c8cc8dd1a0f63a45485496726766898d08d2a64b19cacd12 ++
      wordBlock 12 17 0xb310f22f63364c86886b1990a5cac8d10d2ad6128828c2c82ce⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h17 : TetraIrreducible1Modes.m446.check models[0]! input17=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input18 : Chunk := ⟨50,
      wordBlock 12 60 0x8e29629a2a29aa9aecb29bacc35cb5cf4d72d740cd0ce0d50d63103943ac4194314355595616a97a17a27a97aa8888ca8f2ad1ad4af1af4b11c8dd4ad4cd5ad5c0f50f62363a442954854968968e7917928d2ac9accb19d62d64 ++
      wordBlock 12 20 0x1ac5a9ae4ba4ca9d10d1128e34c4154d14d551055059171975975a79979a⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h18 : TetraIrreducible1Modes.m446.check models[0]! input18=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input19 : Chunk := ⟨51,
      wordBlock 12 60 0x9a2aecba9bacc32c35c72cf2cf4d32d35d72d740ce0d61953103163943ac4354705595616627a17a27a97aa82a8328c88ca8f08f2ad1ad4af1af4d1ad4ad4cd5ad5c0f63a454967267679179281a8d08d2ac9accd12d15d62d64 ++
      wordBlock 12 20 0x2355a978ab1ac2ac62d2a30e34c41545051559565a71a75975a79a862962⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h19 : TetraIrreducible1Modes.m446.check models[0]! input19=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input20 : Chunk := ⟨52,
      wordBlock 12 60 0xc64ca9d2a28830834c34e41551155159561a69971971a75979a8229a2a2ca6caa9b29c35c74d32d35d7414e19521c22c3104355595616a97a27aa82a832888a74b11d1ad4cd5c23423654854967668979281aa64b19d12d15d64 ++
      wordBlock 12 23 0x19a1153924768a98b0b31c88c8915915c1761aa2243303a242c6746b174e795a5cb09⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h20 : TetraIrreducible1Modes.m446.check models[0]! input20=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input21 : Chunk := ⟨53,
      wordBlock 12 60 0x9629a2a2caacae9aecba9bacc34c74c75cb4cb5cf2cf4d72d7414e19521c22c3903943ac4704755595617a17a27a97aa8888ca8f2a74ad1ad4af1af4c8cc8dd4ad4cd5ad5c2342363a45496767917928d2a64ac9acccacd62d64 ++
      wordBlock 12 14 0x636688a5cd5420e28834c34e4d155175975a79a8e2⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h21 : TetraIrreducible1Modes.m446.check models[0]! input21=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input22 : Chunk := ⟨54,
      wordBlock 12 60 0x61961a69971a79a8229a2a29a6caa9aacae9bacc35c74c75cb4cb5cf5d32d350cd0ce0d50d61953903943ac4194314354704756a97a27aa82a832888a74ad1af1c8cc8dd1a0f50f62363a442968968e79281aa64ac9cacd12d15 ++
      wordBlock 12 15 0x1aa4cd8d18d5a5ca8cae1ca4cd5d2a2ce455515590595⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h22 : TetraIrreducible1Modes.m446.check models[0]! input22=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input23 : Chunk := ⟨55,
      wordBlock 12 60 0x34e45051061965a69971a8628e2a29a2caa9ae9c72c74cb5cf5d32d740cd0ce0d50d614e21c22c3103164194314354706626a98c88ca8f08f2a74ad1af1c8dd1ad4cd5c0f50f623423642967267668968e8d08d2a64ac9d12d64 ++
      wordBlock 12 25 0x8998368a9b10b1615c1762242f654e71674e819aceae1b1ac62c64ca9d10d2a28e2c82ce30e⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h23 : TetraIrreducible1Modes.m446.check models[0]! input23=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

theorem span446 : TetraIrreducible1Modes.m446.Ranked models[0]! TetraPrefixes.p21 10 34 :=
  (((((ModeRow.Ranked.leaf (j:=10) (ids:=TetraPrefixes.p21) input0 (by decide +kernel) h0).append ((ModeRow.Ranked.leaf (j:=11) (ids:=TetraPrefixes.p21) input1 (by decide +kernel) h1).append (ModeRow.Ranked.leaf (j:=12) (ids:=TetraPrefixes.p21) input2 (by decide +kernel) h2))).append ((ModeRow.Ranked.leaf (j:=13) (ids:=TetraPrefixes.p21) input3 (by decide +kernel) h3).append ((ModeRow.Ranked.leaf (j:=14) (ids:=TetraPrefixes.p21) input4 (by decide +kernel) h4).append (ModeRow.Ranked.leaf (j:=15) (ids:=TetraPrefixes.p21) input5 (by decide +kernel) h5)))).append (((ModeRow.Ranked.leaf (j:=16) (ids:=TetraPrefixes.p21) input6 (by decide +kernel) h6).append ((ModeRow.Ranked.leaf (j:=17) (ids:=TetraPrefixes.p21) input7 (by decide +kernel) h7).append (ModeRow.Ranked.leaf (j:=18) (ids:=TetraPrefixes.p21) input8 (by decide +kernel) h8))).append ((ModeRow.Ranked.leaf (j:=19) (ids:=TetraPrefixes.p21) input9 (by decide +kernel) h9).append ((ModeRow.Ranked.leaf (j:=20) (ids:=TetraPrefixes.p21) input10 (by decide +kernel) h10).append (ModeRow.Ranked.leaf (j:=21) (ids:=TetraPrefixes.p21) input11 (by decide +kernel) h11))))).append ((((ModeRow.Ranked.leaf (j:=22) (ids:=TetraPrefixes.p21) input12 (by decide +kernel) h12).append ((ModeRow.Ranked.leaf (j:=23) (ids:=TetraPrefixes.p21) input13 (by decide +kernel) h13).append (ModeRow.Ranked.leaf (j:=24) (ids:=TetraPrefixes.p21) input14 (by decide +kernel) h14))).append ((ModeRow.Ranked.leaf (j:=25) (ids:=TetraPrefixes.p21) input15 (by decide +kernel) h15).append ((ModeRow.Ranked.leaf (j:=26) (ids:=TetraPrefixes.p21) input16 (by decide +kernel) h16).append (ModeRow.Ranked.leaf (j:=27) (ids:=TetraPrefixes.p21) input17 (by decide +kernel) h17)))).append (((ModeRow.Ranked.leaf (j:=28) (ids:=TetraPrefixes.p21) input18 (by decide +kernel) h18).append ((ModeRow.Ranked.leaf (j:=29) (ids:=TetraPrefixes.p21) input19 (by decide +kernel) h19).append (ModeRow.Ranked.leaf (j:=30) (ids:=TetraPrefixes.p21) input20 (by decide +kernel) h20))).append ((ModeRow.Ranked.leaf (j:=31) (ids:=TetraPrefixes.p21) input21 (by decide +kernel) h21).append ((ModeRow.Ranked.leaf (j:=32) (ids:=TetraPrefixes.p21) input22 (by decide +kernel) h22).append (ModeRow.Ranked.leaf (j:=33) (ids:=TetraPrefixes.p21) input23 (by decide +kernel) h23))))))


end Seven.GateBits.TetraIrreducible1Rows7
