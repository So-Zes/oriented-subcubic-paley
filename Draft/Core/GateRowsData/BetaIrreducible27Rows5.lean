module

public import Draft.Core.GateRowsData.Suffix211111
public import Draft.Core.GateRankedSpan
public import Draft.Core.GateRowsData.BetaIrreducible27Modes
public import Draft.Core.GateRowsData.BetaPrefixLists

@[expose] public section

/-! # Scalar-representative centre-word blocks -/

namespace Seven.GateBits.BetaIrreducible27Rows5

def input0 : Chunk := ⟨15,
      wordBlock 18 60 0x559d1575155dc558135650d5d5458911674a59d31681a5a06d681d5a10168425a569695b5ad31b0ad6c2b9b1ad6c999b4816d2a5b8426e201b9826ee89bba4741cdd27476101d8807620dd99377651e09d78675e48579235e8407a215ea5c7ae72b0eeac91ab266ad102b500ad406bceab41d2d0f1b44ced274b5102d913b846ee4cdb9416e6ca ++
      wordBlock 18 26 0x6ce89b5a974e11d9917a169ea8b7ae6ad0f4b49c2d2f6b4c0ed6d6b8176e302b9322e4cc4c9993b614f0a93c2d4f5853d62540cd5244558c55636⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h0 : BetaIrreducible27Modes.m2281.check models[3]! input0=true := by
  apply ModeRow.check_shared (columns := Suffix211111.fits)
  all_goals decide +kernel

def input1 : Chunk := ⟨17,
      wordBlock 18 60 0x14e10554115bc458d11650c59531664c5d941932464cd19614658d1a308695b1a608699a1ad72302e8c89a32808cb1a34a98ea863ae18f0aa3c2d8f3aa5033948ce5234948da528094a1252f494bda56d195bc65cd197352601d98a02648d99b2a6a1b9a8726a899aa326aca9ab32b06eac3bab440ad406b902af4aad074b5102d500b9112e902 ++
      wordBlock 18 24 0x99a366a88ac4aab506ae402d674b59dadd10b8172e05db9322e70aba462e91b0cb9833660d3a435a90d6b439820ed8452f614d105374⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h1 : BetaIrreducible27Modes.m2281.check models[3]! input1=true := by
  apply ModeRow.check_shared (columns := Suffix211111.fits)
  all_goals decide +kernel

def input2 : Chunk := ⟨21,
      wordBlock 18 60 0x76101d88076205d8837664ddd9478675e24479215e48d7a201e8857a669ea5cac1bab0eeac99ab440ad11ab4e9ad402b902af18abc64af38ad073b41d2d0f1b43dad274b5102d444b5402d6d1b640edcd1b744ee11bb8476e440b9336e500b9416e6cacc2b73280cca1b3300ccc0b3366cd2073b61d44cf5173d4c035374d846b6280d8c036b4c ++
      wordBlock 18 24 0xb933352b0d5c435716d5dd36688d9a336918da56f6b1bdad6db0a96c2b5b1ad6c999b4a96e119b8806e609ba666ee85bba2741d9d274⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h2 : BetaIrreducible27Modes.m2281.check models[3]! input2=true := by
  apply ModeRow.check_shared (columns := Suffix211111.fits)
  all_goals decide +kernel

def input3 : Chunk := ⟨22,
      wordBlock 18 60 0x1952465851963466ca1a308695b1a6086b5c8c0ba32268ca0232868cb1a32e68d20634a98ea863ae18f0aa3c2d8f2a63cad8f38a3cea948ce5234948da528094bd252f695b465cd197352601d98a12648d99b2a6a1b9a8726a8c9ab2b30a9cca1b3300ccc0b3306ccd9b5133d45cf5280d4a135374d520756b1d5c4b5903d8277611ad9217674a ++
      wordBlock 18 35 0x2640d9a86a6a88cca173362cd21752b0d4ad35503d5c435716d5dd35910d92236500d9a236918da46c34c10d3a435410d6b439820ed8452f614e1054c11550458d11650c59531664c5d9418e1064cd⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h3 : BetaIrreducible27Modes.m2281.check models[3]! input3=true := by
  apply ModeRow.check_shared (columns := Suffix211111.fits)
  all_goals decide +kernel

def input4 : Chunk := ⟨24,
      wordBlock 18 60 0x35400d63635c44d7943640cdd9438074e50039c28e78a3a86cea1c3ac68eb1b3ae30eb9c4c0b932664e10138424e1193b614f0a93c2d4f1915033549d15631558d95674559d957515604d594357551601d58911681a5a10168425a56b30a9cc2b73286ccc1b3366cd2073b61d44cf5284d4dd35712d640f5913d8277611ad846f615bd8a03648d ++
      wordBlock 18 30 0x35e41394038674e78d3ac61306e4f1813c655654568455a563312eccd8b34add4ac35306d856b6480d95336b4b2c0b8b4292d400b5a92d6b4b9022ee84bba22f6a8d033⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h4 : BetaIrreducible27Modes.m2281.check models[3]! input4=true := by
  apply ModeRow.check_shared (columns := Suffix211111.fits)
  all_goals decide +kernel

def input5 : Chunk := ⟨0,
      wordBlock 18 60 0x31b28c70a31cc8c78a3282ccb0b32d2d165645b59181b4607918504644119584656d1c54475511d94498c52636499d927714a06d28584a46129584b1952da5518c94636519c9467651b29474951d294c2b530b54daa8686e1a1e86d721c2c870b61cac872b61cd28735222368898222a088bda2a998ab862b598b2962da5909c242f092d2e4cea ++
      wordBlock 18 52 0x31a20c68946469195a470ad1d10474492d60518d5474851d3a1a9c889d222f488d822a1e8a9822a648b3964ac892b3a4cab936b4942e252a09528256a095ac256b496d625c409716268789b1b26d709b9c298c4a63529bc4aa192a86cab192ac6caba12ae90c42d31220c508314a0c5ad318c8c636⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h5 : BetaIrreducible27Modes.m823.check models[3]! input5=true := by
  apply ModeRow.check_shared (columns := Suffix211111.fits)
  all_goals decide +kernel

def input6 : Chunk := ⟨1,
      wordBlock 18 60 0x51d25474a530ad4c2d536a9902e64179906e642b590ae646b1985066161991066641999266971a01d680d5a09d68675a8986a461aa606aa85ab596ae85aba4702adc1ab706b5ca8872a25ca8b72d2e901ea40ba906ea43ba911ba52a29528a71529c6ca734a9cd4a744a9d94a81d6a076a83d6a0f6a846eac60ab192ada5b03cac133b1326c508 ++
      wordBlock 18 41 0x1473046469470a6a865c1737282e9cada81d2a19dab396c48db1336c52bb32b51656460791850461611910465611c2d471511c6c475511d94476b12631498d52636499c126764a06d281d4a4612c254b1812c644b6954632519c946ca⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h6 : BetaIrreducible27Modes.m823.check models[3]! input6=true := by
  apply ModeRow.check_shared (columns := Suffix211111.fits)
  all_goals decide +kernel

def input7 : Chunk := ⟨3,
      wordBlock 18 60 0x115204549116a045ad8686e1a1c86d721c2c872b21cad8734a1cd487652223688a8222b08a8662a1b8aa662aa18ab862b618b2962da5908ce4236909c242b090bca42f69282e4a8892a2e4b4b930b64ca8936aa901ea40ba905ea41ba90eea446e911ea52a29528a71529d94a8076a075a81daa0f1a846eac60ab696c02bb01cec4a8b1422cd2a ++
      wordBlock 18 49 0x23a3053b819950899022660a674427611224448d112a444ce86e721cec88bd691aca8466a135a8676ace5b02aec48db12b6c50bb14ac14a8056b418d00634818d60644019580656c199006648226008bc022f608d80236408e8023a408e9429180a560427010bc842f61122044c9⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h7 : BetaIrreducible27Modes.m823.check models[3]! input7=true := by
  apply ModeRow.check_shared (columns := Suffix211111.fits)
  all_goals decide +kernel

def input8 : Chunk := ⟨7,
      wordBlock 18 60 0x68675a8986a461aa606a991aa996aa85ab596ad85aba16ae91c02b700cdc073701d9c0ab702b5c1aa706adc1ad72a2dcb4ba407a905ea43ba9468a71529c6ca734a9cd4a74429d94a76b2a01da81d6a076a83c6a0f6a846eac64ab696c02bb00cec0f2b1322c4c9b1422cd2ac40bb111ec456f115cc5b5b1710c5c4b209dc8a8322b0c8d934688 ++
      wordBlock 18 37 0x1aa196aa81ca0ba40ae9d13a7456ace5b10aec4cdb14aecdadc427b1616c5d5b2235c8a9722b5c8d9b2676c9bdb4035d0bc34370d18cb4676d1a3746c9d1dc9902e66141985866641999268075a035681d5a09d⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h8 : BetaIrreducible27Modes.m823.check models[3]! input8=true := by
  apply ModeRow.check_shared (columns := Suffix211111.fits)
  all_goals decide +kernel

def input9 : Chunk := ⟨8,
      wordBlock 18 60 0x1152045491152c45a8116b61a1b868721a1e870b21c2d872b21cad8734a1cd487652223688982227088bda2a198a86e2a998ab862b618b2962da5909c24a0b92a224a8b92b2a4b4b930aa4ca8932b7101ec40bb10adc42bb111bc4573115ec5c4b1716c8077209dc84772270c8a8322b0c8d9326b1c9dc7402bd02af4173d09c3470ad1d27474a ++
      wordBlock 18 30 0x109d845ab86a73102bc42af10eec83d72676d01cf4676056b418d00635819100646019580656c19900664822f008bd8236408e9023a50a460295b109c042f010bc844c9⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h9 : BetaIrreducible27Modes.m823.check models[3]! input9=true := by
  apply ModeRow.check_shared (columns := Suffix211111.fits)
  all_goals decide +kernel

theorem span2281 : BetaIrreducible27Modes.m2281.Ranked models[3]! BetaPrefixes.p33 7 12 :=
  (((ModeRow.Ranked.leaf (j:=7) (ids:=BetaPrefixes.p33) input0 (by decide +kernel) h0).append (ModeRow.Ranked.leaf (j:=8) (ids:=BetaPrefixes.p33) input1 (by decide +kernel) h1)).append ((ModeRow.Ranked.leaf (j:=9) (ids:=BetaPrefixes.p33) input2 (by decide +kernel) h2).append ((ModeRow.Ranked.leaf (j:=10) (ids:=BetaPrefixes.p33) input3 (by decide +kernel) h3).append (ModeRow.Ranked.leaf (j:=11) (ids:=BetaPrefixes.p33) input4 (by decide +kernel) h4))))

theorem span823 : BetaIrreducible27Modes.m823.Ranked models[3]! BetaPrefixes.p33 0 5 :=
  (((ModeRow.Ranked.leaf (j:=0) (ids:=BetaPrefixes.p33) input5 (by decide +kernel) h5).append (ModeRow.Ranked.leaf (j:=1) (ids:=BetaPrefixes.p33) input6 (by decide +kernel) h6)).append ((ModeRow.Ranked.leaf (j:=2) (ids:=BetaPrefixes.p33) input7 (by decide +kernel) h7).append ((ModeRow.Ranked.leaf (j:=3) (ids:=BetaPrefixes.p33) input8 (by decide +kernel) h8).append (ModeRow.Ranked.leaf (j:=4) (ids:=BetaPrefixes.p33) input9 (by decide +kernel) h9))))


end Seven.GateBits.BetaIrreducible27Rows5
