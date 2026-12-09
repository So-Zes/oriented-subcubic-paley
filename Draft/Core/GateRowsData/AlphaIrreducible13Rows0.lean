module

public import Draft.Core.GateComputedColumn
public import Draft.Core.GateRowsData.Suffix21211
public import Draft.Core.GateRankedSpan
public import Draft.Core.GateRowsData.AlphaIrreducible13Modes
public import Draft.Core.GateRowsData.AlphaPrefixLists

@[expose] public section

/-! # Scalar-representative centre-word blocks -/

namespace Seven.GateBits.AlphaIrreducible13Rows0

def input0 : Chunk := ⟨0,
      wordBlock 15 60 0xa23d5322a82dc62ba2b82af0af6286c60d8d83347674e28505e59338a8185acae209d30c23095975106e8a6304cd1450b4a8015ad2c6c5c48d0d9b1b374898d933b27495036b0b56323076615ac6b5c203992751308da1404c2d995b334a87b511ba9935402e3260adc2b78a031b26712 ++
      wordBlock 15 60 0x5200a44948dad925b5ad6b5c89395b78c9090213b44c996b731926b24da4a03740da97b5489ab5b5c4aec9601bc05b899317b695bd51250a4a8295a92e225e44d8c9ba34c6499c93a7281a5086a5696162d6260eac6adc21b8837320e98dd463ba384690a1a17a4a199599335683ad0f5 ++
      wordBlock 15 46 0x1eb25792d5925234c0d1a8c44689c45489b15e72b4f189eca42668853318a8d5d6caae2383d717a6a8cd6c260611184428290a5221481a9107b59091a13056f2d6b2c2ba66a5073aa038474a4014ad2dec6648d44a364⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h0 : AlphaIrreducible13Modes.m1136.check models[1]! input0=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input1 : Chunk := ⟨0,
      wordBlock 15 43 0x6e893a64cd130366648d449ac9406c88d91b227125324b4496c9402d81ed10b6264ca6496c931926b24d9228525414b191ba34e9ca06a11a428694333354ad696362e24686d31b295b5ac908da50dcc2d⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h1 : AlphaIrreducible13Modes.m1138.check models[1]! input1=true := by
  apply ModeRow.check_shared (columns := Suffix21211.fits)
  all_goals decide +kernel

def input2 : Chunk := ⟨1,
      wordBlock 15 45 0x1880285656b0cc81a8c4e9930ae6311480303676b511b23644e24a4014892cd25a24b6b6056c24084c90d925324b6498c85c5942142f04ce49d39421ac62846930b0a8015ad2c6c686cdd2281b85010bda50dccd2⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h2 : AlphaIrreducible13Modes.m1138.check models[1]! input2=true := by
  apply ModeRow.check_shared (columns := Suffix21211.fits)
  all_goals decide +kernel

def input3 : Chunk := ⟨3,
      wordBlock 15 41 0x1886290a56b0d0f4c6229126648d44a3644e24a4014892d12805b0902216c4c99ac90bc0a1495a92f226865339295a58c50bd25664cd52a0058d8dd226364cec9d254202c2d5ac908da17b4cd2⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h3 : AlphaIrreducible13Modes.m1138.check models[1]! input3=true := by
  apply ModeRow.check_shared (columns := Suffix21211.fits)
  all_goals decide +kernel

def input4 : Chunk := ⟨7,
      wordBlock 15 51 0x66551b1c4ce295266411b029035234b58e123427489912b3a6314d9529005224c8d9a893b4876b50ada7125200a4496692d125b5b02b607b424084c91202256c6d294c92d6e5d24c642a025c594ac1b19951932b0ad69712374899d93a4c280⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h4 : AlphaIrreducible13Modes.m1138.check models[1]! input4=true := by
  apply ModeRow.check_shared (columns := Suffix21211.fits)
  all_goals decide +kernel

def input5 : Chunk := ⟨8,
      wordBlock 15 39 0x11332267271199a25200a449992351288d91b2279251a4a401669402d885b13265b2274a52b056a4bc89b195ac50bd25664cd5285a5400b1b1b1b374898d93a4a95b585b08da616ccd2⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h5 : AlphaIrreducible13Modes.m1138.check models[1]! input5=true := by
  apply ModeRow.check_shared (columns := Suffix21211.fits)
  all_goals decide +kernel

def input6 : Chunk := ⟨10,
      wordBlock 15 44 0x888d10acdd14232848d30acc0d999235126d911b227125200a4494c92d125b2500da1324a6496b72d926324d642a02a560b889b1937469d3940d2843585908d0a8015ad2c6c686d31b2749846d0a0250dcc2d⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h6 : AlphaIrreducible13Modes.m1138.check models[1]! input6=true := by
  apply ModeRow.check_shared (columns := Suffix21211.fits)
  all_goals decide +kernel

def input7 : Chunk := ⟨14,
      wordBlock 15 40 0x78c8f6b697b56f6ae2572b6ed6e4add2b7aa2758deb5b732753371b331ab7086e98e87ad505ba2b857b143668e60ecc2b58d6b99274c8ea2683b50f6a2375326e3260adc237856f1b26712⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h7 : AlphaIrreducible13Modes.m1138.check models[1]! input7=true := by
  apply ModeRow.check_shared (columns := Suffix21211.fits)
  all_goals decide +kernel

def input8 : Chunk := ⟨15,
      wordBlock 15 43 0x144698adb5ad7b48f6b68d6d2f6aded5c4ac695912c4ed8bdb28066d2d2b7ad6f5b23842a0e7719738b30757086e641d31ba8ca0eb447aa22d4c8b8c5847b0af630660ed5402e6960adc2b78a031b26712⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h8 : AlphaIrreducible13Modes.m1138.check models[1]! input8=true := by
  apply ModeRow.check_shared (columns := Suffix21211.fits)
  all_goals decide +kernel

def input9 : Chunk := ⟨17,
      wordBlock 15 43 0xc6b1cad399174c4f689ed66285d6b2d225a56bd927b494bdaa44d6c9aded5c4ac895c2db95b769307b6276cc6d9b4b5a4d0f5a23d5322e31611ec50cc1d9856b8407324ea26a64d500c15b8c031b26689⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h9 : AlphaIrreducible13Modes.m1138.check models[1]! input9=true := by
  apply ModeRow.check_shared (columns := Suffix21211.fits)
  all_goals decide +kernel

def input10 : Chunk := ⟨21,
      wordBlock 15 44 0x62b6d225cadbda47b5b46b6ad6d6f6ae25634ac895da4c1ed9b4b489695bd693ad6dc213a8bb8cb8a1338b30ab7106e641d46511ea88b5322e316306c6c19c4583b30ad7080e991d44d11ba8815403056e280⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h10 : AlphaIrreducible13Modes.m1138.check models[1]! input10=true := by
  apply ModeRow.check_shared (columns := Suffix21211.fits)
  all_goals decide +kernel

def input11 : Chunk := ⟨22,
      wordBlock 15 46 0x18d4b1ac72b4e645d473da27b597442e88b15b6912e56ddadbd927b494bdaa44d4adada55bdae16e500cda5ac6f5a4eb5bd6c953370573883a1eb82af1436360cd1d9c45856b8807324ea25dd250f6a2375326e696364⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h11 : AlphaIrreducible13Modes.m1138.check models[1]! input11=true := by
  apply ModeRow.check_shared (columns := Suffix21211.fits)
  all_goals decide +kernel

def input12 : Chunk := ⟨24,
      wordBlock 15 46 0x288cd11aaa075c4581b3c647b5b46b6ad6d712b22570b72a4e636d101a40348de95bd693ad6f5b2511d6356e10dc41ba6377475417055e15ec6c19c4583b31ad7100e649d323a89a2375402e325d12c2378a031b26689⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h12 : AlphaIrreducible13Modes.m1138.check models[1]! input12=true := by
  apply ModeRow.check_shared (columns := Suffix21211.fits)
  all_goals decide +kernel

def input13 : Chunk := ⟨0,
      wordBlock 15 60 0xa0e9511aa675503ba2182a708d6285c6078d8f388674c2a0456a8d0e9ba54c669d2d4ae2c2e6150e651d46bba5943b30ba66b5070a231532ae335cd6c6c250b4b1b1a1b36366e9131b27495036b0b583b31ad7080e649d323a89846d0a0250dcc2d99a543da88dd4c9ba2582b70ade364 ++
      wordBlock 15 60 0x7224ed6dec93da47b5b02b607b424084c90d92216c4c98d9329926324d649b2546b6a44d5adad935bdab89591bbb4976b707b6264c5ed92b733b66f6d225a56f5a4eb5bd6c8540cb881795343c98d533a295958c0b58d83a30a9708ce215ccaba88774508d6142c2f295112b3a615cca9 ++
      wordBlock 15 31 0xe571e3355aaae278bc754694855206f6b212356f2d6b25200a44974930366648d449b4942b688d91b226c94e24a40148929925a24b6496d6b15b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h13 : AlphaIrreducible13Modes.m1140.check models[1]! input13=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input14 : Chunk := ⟨0,
      wordBlock 15 46 0xa549585303488d148d294384e90b1a214999234486a24ed6a03646c898254892d925b5b00b6244c4c996b72d926094c6428525414dd1a74e5034a10e1434a1999aa56b4b1b1712343698d933b295b85ed2b26616ccad⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h14 : AlphaIrreducible13Modes.m1144.check models[1]! input14=true := by
  apply ModeRow.check_shared (columns := Suffix21211.fits)
  all_goals decide +kernel

def input15 : Chunk := ⟨1,
      wordBlock 15 48 0x33206a31488291a84c112166314ce29b2a5200a569580344880d91b228d25200a4495adac525a24b6b612042c096b72d925d24c649ac86871339274e5086b0b25464c2c99585400ad6963634366e9131b295b846d0bda50dccd2⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h15 : AlphaIrreducible13Modes.m1144.check models[1]! input15=true := by
  apply ModeRow.check_shared (columns := Suffix21211.fits)
  all_goals decide +kernel

def input16 : Chunk := ⟨3,
      wordBlock 15 41 0x19823738521660acc62295a6648d44a3644c12a40148929525a2500b616044c98ded3390b8b2842285256a4d0ca67252b4b18a50ccacc2a0058d8dd226364e92a101616ad64846d0bda616ccd2⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h16 : AlphaIrreducible13Modes.m1144.check models[1]! input16=true := by
  apply ModeRow.check_shared (columns := Suffix21211.fits)
  all_goals decide +kernel

def input17 : Chunk := ⟨7,
      wordBlock 15 60 0x290a5220a5496ce33206a31388a9035220a4694a82d95848d098213a448889912d8e6314ce2290052b4b9b1a8936b676b537b28d25200a44948da94056b6b4496d22dad815b090213b44898ded299254dcc649b4936b4a8095a885e05c453394a8c2b5a6c6cdd227495080a56e17b4cd2⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h17 : AlphaIrreducible13Modes.m1144.check models[1]! input17=true := by
  apply ModeRow.check_shared (columns := Suffix21211.fits)
  all_goals decide +kernel

def input18 : Chunk := ⟨8,
      wordBlock 15 50 0x22609a8b37390898a4426d152210b1a60a9480295a6648d449b89406c8d91304a6f65200a46d4a92cd25b24b692016c4c98ded2b9267215014e952a2ca1495a92e226c656b1428685e92b3266a95002c6c6e913a4a95b585b08da616ccad⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h18 : AlphaIrreducible13Modes.m1144.check models[1]! input18=true := by
  apply ModeRow.check_shared (columns := Suffix21211.fits)
  all_goals decide +kernel

def input19 : Chunk := ⟨10,
      wordBlock 15 46 0x1488402b848d09d25064c2229006648d121a8946c8a4014892dad84ed12265a4cb5b982531926b24dad95165414b191b19374698c9421ac2c846850b4a8015ad2e245e48d0da6364cec9d254adac64846d0a0250dcc2d⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h19 : AlphaIrreducible13Modes.m1144.check models[1]! input19=true := by
  apply ModeRow.check_shared (columns := Suffix21211.fits)
  all_goals decide +kernel

def input20 : Chunk := ⟨14,
      wordBlock 15 44 0x7b2af68ab6756d1d699ad8dcadbc64a91356b6b895c2dc25b899317b6676d237a56f544b0ae732741cdc21bba3a1eb5416e6add15c2bd8a1983b31ad7324e991d44d0f6a2375326e3260adc237856f1b26689⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h20 : AlphaIrreducible13Modes.m1144.check models[1]! input20=true := by
  apply ModeRow.check_shared (columns := Suffix21211.fits)
  all_goals decide +kernel

def input21 : Chunk := ⟨15,
      wordBlock 15 41 0x3d95ad9d646b48d6b4cd6c6e449cadbc647b494bdaa36d5adada55c4b15262f6cda5a56d83ab99074c6ea3288f5445b8c5847b183674e615ac6b5c203ba4a0ed43daa805cd2c15b856f1406364⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h21 : AlphaIrreducible13Modes.m1144.check models[1]! input21=true := by
  apply ModeRow.check_shared (columns := Suffix21211.fits)
  all_goals decide +kernel

def input22 : Chunk := ⟨17,
      wordBlock 15 48 0x60dce161cad3c627b595422b6756d1c1eb898348d6b4cd6b2c0d9c893b647b494bdaa44d6d2ae256403016e2f6cda5aa275a4bba1c15d43d688f54c8b8c5847b143630660ecc2b5c203992a0ed43daa2054c9aa01744b1b26689⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h22 : AlphaIrreducible13Modes.m1144.check models[1]! input22=true := by
  apply ModeRow.check_shared (columns := Suffix21211.fits)
  all_goals decide +kernel

def input23 : Chunk := ⟨21,
      wordBlock 15 40 0x7b2b5b3b5b1b91272b6f191ed25509ab5b5b4b15262f6d2b7aa275a4b842aa02e20dcc83a8ca88b5322e3160abc23d8c1b1b0671160ecc6b5c203ba4a0ed43da88dd500b9a5856f1406749⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h23 : AlphaIrreducible13Modes.m1144.check models[1]! input23=true := by
  apply ModeRow.check_shared (columns := Suffix21211.fits)
  all_goals decide +kernel

def input24 : Chunk := ⟨22,
      wordBlock 15 51 0xe541eb139407ac8d2a5c88399a7b5952a6b6756d1b22184af15064a9d6c6c2d9cadbb5b76c8ee25ed25509ada5769311b62b6c5ed98db4adea89d6935336a80e74a71077357055e286ce22c2b5c403992a1ed446ea64d500c237856f1406300⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h24 : AlphaIrreducible13Modes.m1144.check models[1]! input24=true := by
  apply ModeRow.check_shared (columns := Suffix21211.fits)
  all_goals decide +kernel

def input25 : Chunk := ⟨24,
      wordBlock 15 48 0xab0b5e4a899bd957b4544d68d5e2a0d699ad8dcadbc64a06d50b6a84d5adae2584b711b6264cc6d9ddb4adea89d692ea2d855b843aa0b82af0af6360ce239d3983b31ad7100e649d325076a2375402e325d12c237856f1406364⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h25 : AlphaIrreducible13Modes.m1144.check models[1]! input25=true := by
  apply ModeRow.check_shared (columns := Suffix21211.fits)
  all_goals decide +kernel

def input26 : Chunk := ⟨0,
      wordBlock 15 41 0x1585341ca50e1634c239b445224ba49912406c81d91b226c95224b4496c92dad805b09921b2448994c92d90a171795343c98d56b1cace985650b4ad69b1b37489d2540da95b846d0bda656ccd2⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h26 : AlphaIrreducible13Modes.m1146.check models[1]! input26=true := by
  apply ModeRow.check_shared (columns := Suffix21211.fits)
  all_goals decide +kernel

def input27 : Chunk := ⟨1,
      wordBlock 15 46 0xd071a23446a8d8d488291a85c53180a4019923b5a8d9146929005224a64a12046d298c935926d24ca82b585c4140f284658c108d6142c2f2943d2b38a1695002b5a58d8bc91a1b36366e9131b2676508108da17b4c2d⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h27 : AlphaIrreducible13Modes.m1146.check models[1]! input27=true := by
  apply ModeRow.check_shared (columns := Suffix21211.fits)
  all_goals decide +kernel

def input28 : Chunk := ⟨3,
      wordBlock 15 43 0x607948842602e926648d44a6c95200a4496892d92805b10b637b4a6498c935926c92d612c6a5c40bca9ba24c6a99d13a6281e508d0bca654ccd1285a56b4b1b1ba44cec9d25632423685010bda544cac9⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h28 : AlphaIrreducible13Modes.m1146.check models[1]! input28=true := by
  apply ModeRow.check_shared (columns := Suffix21211.fits)
  all_goals decide +kernel

def input29 : Chunk := ⟨7,
      wordBlock 15 42 0xd44291098c05200cc91a8946c8a349480291256930902264c6d298c935926d2142b2a0656b0b88281e52b308d6142c2f2285a56b4b1b179234366c6d31b26765036a1014adac2d846d0a0217b4c2d⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h29 : AlphaIrreducible13Modes.m1146.check models[1]! input29=true := by
  apply ModeRow.check_shared (columns := Suffix21211.fits)
  all_goals decide +kernel

theorem span1136 : AlphaIrreducible13Modes.m1136.Ranked models[1]! AlphaPrefixes.p0 0 1 :=
  (ModeRow.Ranked.leaf (j:=0) (ids:=AlphaPrefixes.p0) input0 (by decide +kernel) h0)

theorem span1138 : AlphaIrreducible13Modes.m1138.Ranked models[1]! AlphaPrefixes.p31 0 12 :=
  ((((ModeRow.Ranked.leaf (j:=0) (ids:=AlphaPrefixes.p31) input1 (by decide +kernel) h1).append ((ModeRow.Ranked.leaf (j:=1) (ids:=AlphaPrefixes.p31) input2 (by decide +kernel) h2).append (ModeRow.Ranked.leaf (j:=2) (ids:=AlphaPrefixes.p31) input3 (by decide +kernel) h3))).append ((ModeRow.Ranked.leaf (j:=3) (ids:=AlphaPrefixes.p31) input4 (by decide +kernel) h4).append ((ModeRow.Ranked.leaf (j:=4) (ids:=AlphaPrefixes.p31) input5 (by decide +kernel) h5).append (ModeRow.Ranked.leaf (j:=5) (ids:=AlphaPrefixes.p31) input6 (by decide +kernel) h6)))).append (((ModeRow.Ranked.leaf (j:=6) (ids:=AlphaPrefixes.p31) input7 (by decide +kernel) h7).append ((ModeRow.Ranked.leaf (j:=7) (ids:=AlphaPrefixes.p31) input8 (by decide +kernel) h8).append (ModeRow.Ranked.leaf (j:=8) (ids:=AlphaPrefixes.p31) input9 (by decide +kernel) h9))).append ((ModeRow.Ranked.leaf (j:=9) (ids:=AlphaPrefixes.p31) input10 (by decide +kernel) h10).append ((ModeRow.Ranked.leaf (j:=10) (ids:=AlphaPrefixes.p31) input11 (by decide +kernel) h11).append (ModeRow.Ranked.leaf (j:=11) (ids:=AlphaPrefixes.p31) input12 (by decide +kernel) h12)))))

theorem span1140 : AlphaIrreducible13Modes.m1140.Ranked models[1]! AlphaPrefixes.p0 0 1 :=
  (ModeRow.Ranked.leaf (j:=0) (ids:=AlphaPrefixes.p0) input13 (by decide +kernel) h13)

theorem span1144 : AlphaIrreducible13Modes.m1144.Ranked models[1]! AlphaPrefixes.p31 0 12 :=
  ((((ModeRow.Ranked.leaf (j:=0) (ids:=AlphaPrefixes.p31) input14 (by decide +kernel) h14).append ((ModeRow.Ranked.leaf (j:=1) (ids:=AlphaPrefixes.p31) input15 (by decide +kernel) h15).append (ModeRow.Ranked.leaf (j:=2) (ids:=AlphaPrefixes.p31) input16 (by decide +kernel) h16))).append ((ModeRow.Ranked.leaf (j:=3) (ids:=AlphaPrefixes.p31) input17 (by decide +kernel) h17).append ((ModeRow.Ranked.leaf (j:=4) (ids:=AlphaPrefixes.p31) input18 (by decide +kernel) h18).append (ModeRow.Ranked.leaf (j:=5) (ids:=AlphaPrefixes.p31) input19 (by decide +kernel) h19)))).append (((ModeRow.Ranked.leaf (j:=6) (ids:=AlphaPrefixes.p31) input20 (by decide +kernel) h20).append ((ModeRow.Ranked.leaf (j:=7) (ids:=AlphaPrefixes.p31) input21 (by decide +kernel) h21).append (ModeRow.Ranked.leaf (j:=8) (ids:=AlphaPrefixes.p31) input22 (by decide +kernel) h22))).append ((ModeRow.Ranked.leaf (j:=9) (ids:=AlphaPrefixes.p31) input23 (by decide +kernel) h23).append ((ModeRow.Ranked.leaf (j:=10) (ids:=AlphaPrefixes.p31) input24 (by decide +kernel) h24).append (ModeRow.Ranked.leaf (j:=11) (ids:=AlphaPrefixes.p31) input25 (by decide +kernel) h25)))))

theorem span1146 : AlphaIrreducible13Modes.m1146.Ranked models[1]! AlphaPrefixes.p31 0 4 :=
  (((ModeRow.Ranked.leaf (j:=0) (ids:=AlphaPrefixes.p31) input26 (by decide +kernel) h26).append (ModeRow.Ranked.leaf (j:=1) (ids:=AlphaPrefixes.p31) input27 (by decide +kernel) h27)).append ((ModeRow.Ranked.leaf (j:=2) (ids:=AlphaPrefixes.p31) input28 (by decide +kernel) h28).append (ModeRow.Ranked.leaf (j:=3) (ids:=AlphaPrefixes.p31) input29 (by decide +kernel) h29)))


end Seven.GateBits.AlphaIrreducible13Rows0
