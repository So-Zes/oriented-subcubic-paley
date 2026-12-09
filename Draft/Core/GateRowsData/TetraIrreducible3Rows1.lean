module

public import Draft.Core.GateComputedColumn
public import Draft.Core.GateRankedSpan
public import Draft.Core.GateRowsData.TetraIrreducible3Modes
public import Draft.Core.GateRowsData.TetraPrefixLists

@[expose] public section

/-! # Scalar-representative centre-word blocks -/

namespace Seven.GateBits.TetraIrreducible3Rows1

def input0 : Chunk := ⟨73,
      wordBlock 12 55 0x15a3346516a982883089ab18b1eca9d1ad55d5a01a02927548cb5ab66d90da0da807511e3665a871174a74e95a990a8c15e2303a03a642842954d68a81881aa61d14d6201e0352664a991091891ab4cb61da2⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h0 : TetraIrreducible3Modes.m610.check models[0]! input0=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input1 : Chunk := ⟨74,
      wordBlock 12 54 0x66167068d78e790b1ab1ecabd1ad4dd5a01a2634abb48b4ab58b5ada0da80ab11e3605a874a95895a9902303a03a642842954854d68a81881aa61a63d15d6201e02b26027048d91091391891ab61b63da2⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h1 : TetraIrreducible3Modes.m610.check models[0]! input1=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input2 : Chunk := ⟨75,
      wordBlock 12 55 0x4706616706a978e7947a6b1ab1ec8cca9d6002903426348cb48b58b5ad93da3dab11e36071174a95895a993a8cba31ab2302343a642842954868a818a61a63d14d6201e02b2602704a991391ab4cb61b63d94⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h2 : TetraIrreducible3Modes.m610.check models[0]! input2=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input3 : Chunk := ⟨76,
      wordBlock 12 58 0x1953944186746a979479588a8a88abb14b1aca8cabd1a034b58b5ada0da80750ab3605a871174a95895a990a8c2302343a042854854d68a818d14d15d6203526027027448848d4a84a991091391891ab4cb61b63d94d95⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h3 : TetraIrreducible3Modes.m610.check models[0]! input3=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input4 : Chunk := ⟨0,
      wordBlock 12 60 0xb19cacd152a951a703763874a85b95c46cce0ce1631956466a9a74b03c85d1a0740a911a2853634ce50384699501e02b0352604886d16f2910b4cb59da2dac303446674795885aceb1aca9d632462744854a96ce90391ab63d95 ++
      wordBlock 12 59 0x1591ac68c790a62ac8d11d6005e0b512b31a3954745636858a98cea46d0301902c03224526226327548348c48e4ab6c86d06f590691191591eb48b5eb60d90da0dab0f515e1ab2343063a042944554867268e81a8838d0a63⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h4 : TetraIrreducible3Modes.m615.check models[0]! input4=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input5 : Chunk := ⟨0,
      wordBlock 12 60 0xc2ccd5d6301902c03224326327328148648e4ae5026336d56f574b84490591591da1db4eb5eba5c2ecd6da3dab0f515e1ab68ea63d1501d01e02b02e0330352442464814856736ce6d16d6902903b1db4bb4cb63caed95da2da5 ++
      wordBlock 12 44 0x3955639ab773b9dcee22c4198322f55ab95e6437abaf5b05c86d5e2353053a33a542b42c42e44354b54c54e63274e79581981d81e8818858868d18d58d6a19aceba3⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h5 : TetraIrreducible3Modes.m616.check models[0]! input5=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input6 : Chunk := ⟨1,
      wordBlock 12 60 0x8d6a62a8caceb1ec2cc62c65d6302c24326226326527227327548448c4ac50263374b84490691691eb4eb5eba5c2ecd615e306445672a63cac01e02b02e0332442464424856736ce6d66f2884902a65b4bb4cb63d16d95da5dac ++
      wordBlock 12 28 0x14b0ac2f250699582c88c8aca5dd5e0750f21ac2332843023a542b42c42e44354b54c54e68c79581e885⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h6 : TetraIrreducible3Modes.m616.check models[0]! input6=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input7 : Chunk := ⟨3,
      wordBlock 12 60 0x81e8428818858868d18d58d6a19a62aceb1ec62cd501924226227228148648e4ae5026cc6d56f590691691ea1db62c2ecd6d910f530667268e791accd6201d01e02e0352464424814856ce6d16d66f2902b4cb59caed16da2dac ++
      wordBlock 12 27 0x835c563acd02991a8e2193915628ccad5af5c8ed06d1e0ae11e1591ac2353a242e44654c71681981d⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h7 : TetraIrreducible3Modes.m616.check models[0]! input7=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input8 : Chunk := ⟨7,
      wordBlock 12 60 0x68c7117167958d6a62a8ba8caceb1ec62c65cabd11d6326226527227528148b48c4ab4ac50274b84491191691991eba5cd6306445672883b19cac24424630144248148568b6ce6d66f2884902903a65b4bb59b63d16d95da5dac ++
      wordBlock 12 30 0x14b19d1a5681a44d020720ac1192f23634ce5ac9599953194726838aca45d060750ab0f211e1591ac3a554b675⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h8 : TetraIrreducible3Modes.m616.check models[0]! input8=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input9 : Chunk := ⟨8,
      wordBlock 12 60 0x71181d81e8858868d18d58d6a8bacecabcd5d11d6301928148648b48e4ab4ae6cc6d56f574b901911919a1db62c2ecd6d910f568e791883accb19d6201d01e02e03530148148568b6ce6d16d66f2903b4bb4cb59b63caeda2dac ++
      wordBlock 12 22 0x1192f22f55ac3916836b38ccad5af50ae0f21591ac2352863033a242e50154b54c⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h9 : TetraIrreducible3Modes.m616.check models[0]! input9=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input10 : Chunk := ⟨10,
      wordBlock 12 60 0x81d81e881a8bc2ccabd11d6302c03226327328148348b4ab50263374b84490591191591991da1db4eb5eba5c2eda3dab15e1ab883a63b19d1501d01e02b02e03303524424630148167368b902903b1db4bb4cb59b63d95da2da5 ++
      wordBlock 12 23 0x66e5596465ab95e3113197abb15d5e2353a542b42c42e44344654c54e63271174e795⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h10 : TetraIrreducible3Modes.m616.check models[0]! input10=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input11 : Chunk := ⟨14,
      wordBlock 12 60 0x54e67468d74e81e8d18d5993a66b1aba3ca9cd5d13d6301a02903426348e6cd6d56f5713915a8db4eb5eb66c66d93da3dab0f515e1ab23442968e81aa63d1501e02b03526627448d4a96ce6d179391391aacdb4cb63d66d95da2 ++
      wordBlock 12 19 0x666b13c8d2f55ab95e22941a7ab834af5b0dca6d5e2353a23a342b54c⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h11 : TetraIrreducible3Modes.m616.check models[0]! input11=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input12 : Chunk := ⟨15,
      wordBlock 12 60 0xa62a66a8cac8acaaceb18b1ab1ec62ca8d10d630340700a811826227548c4ca6c86d06f091e994a8db4eb5eb66c66d90da0da815e2343a08d0a6301e02b0f01a826026627027448848d4a86ca6ce91091891ab4cb63d66d94d95 ++
      wordBlock 12 40 0x56385aa5ab10c55c2614e16322631e4758a8c8d11a634995a1eba0c2b462663834d1ed4ed5e07511e36642b54e5a867467568c68d74e79479581ea60⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h12 : TetraIrreducible3Modes.m616.check models[0]! input12=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input13 : Chunk := ⟨17,
      wordBlock 12 60 0xb1eba1c62ca9cd4cd5d10d6102907011826236148e4ca6c86d46d56f06f46f591e994a8db4ab5ab62c66d91da1da90f542968e7918d0accd6201e0350f02602662703a148d4a954a6ca6ce6d18d491091891aacdb4cb61d94da2 ++
      wordBlock 12 24 0xd5a6350d039146255a562ca6d1e15a1a92352f43a267068d74a79481ea60a62a66b18b1a⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h13 : TetraIrreducible3Modes.m616.check models[0]! input13=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input14 : Chunk := ⟨21,
      wordBlock 12 60 0xa8cacaaceb1ab1ec62ca9cabd11d13d61d630700a811826227536148c4ab4ca6c86d06f071391191e994a8db48b58b60c66d90da0da83a05488d00f01581a826026627027448848d4a84a96ca6ce91091391891ab61b63d94d95 ++
      wordBlock 12 24 0xce163195662666b11b13c8cc8d0740a911a0750ab11e67467568c68d711794795a62a66⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h14 : TetraIrreducible3Modes.m616.check models[0]! input14=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input15 : Chunk := ⟨22,
      wordBlock 12 60 0xca8ca9cabd10d11d13d60d61d630290a81183614ab4ca6d46d56f46f5713911994a8db48b4ab58b5ab60d91da1da90f542954868e791accd6201e0351583a148848d4a84a954a6ca6ce6d18d4910913918acdb4cb61b63d94da2 ++
      wordBlock 12 26 0xaa32a9c291482293113913a95626ab8cc8f40f41a92352f43a268868d74a79481e8d595ab18ba1⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h15 : TetraIrreducible3Modes.m616.check models[0]! input15=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input16 : Chunk := ⟨24,
      wordBlock 12 60 0x81e958993a66b18b1aba3ca8ca9cabd10d11d13d60d61d630340a81182633614ab713911b48b4eb58b5eb60c66d93da3dab15e1ab23454881aa63d1501e02b0351582662744884a84a979391091391891ab4cb61b63d66d95da2 ++
      wordBlock 12 28 0x888635a1aa1e14831140a41a6536636ab7ab814b0db15d4ed5e2353a23a342b54c54e67468871174e795⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h16 : TetraIrreducible3Modes.m616.check models[0]! input16=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input17 : Chunk := ⟨0,
      wordBlock 12 60 0x1d02e0332062442462602662702743203b440544848148548848d4a84a95696ca6d66f27b28038908da90290391091391891aad9b4bb59b61d6cd94da5dac01e02b0350de16b1b564e6916ce6d1a4cb23b4cb63c95d22d95da2 ++
      wordBlock 12 60 0x4758ab611a0cc2222638440d5416568138c2b0bca571174ea8cba3c62cd500e01502304e09512325e2de4b55b592b96bb51d8c0ce0f515e1631951ab21e43568e7917a282ba63accad1d15d6205e0b512b60e751a23b8cc15ce2 ++
      wordBlock 12 7 0x3945618ca2b052885831e⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h17 : TetraIrreducible3Modes.m625.check models[0]! input17=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input18 : Chunk := ⟨0,
      wordBlock 12 60 0x48548848d4a84a95696ca6d66f27b28038908da90290391091391891aad9b4bb59b61d6cd94da5dac3223233b544c44e56b64c7b58918958deadeb22c91d6b01e02b0350de16b1b564e6916ce6d1a4cb23b4cb63c95d22d95da2 ++
      wordBlock 12 60 0x2b05288580da1691b47b4adad693304688986356b5a1ea5ec2bd2b25e2de4b55b592b96b0ce16319521e2353a242b43554c7a281e82b8d1ad1d4c60e751a23b8cc15ce201d02e0332062442462602662702743203b4405448481⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h18 : TetraIrreducible3Modes.m631.check models[0]! input18=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input19 : Chunk := ⟨0,
      wordBlock 12 60 0xaced15d6301d02e03324424626026627027448148548848d4a84a96ca6d66f290290391091391891ab4bb59b61d94da5dac0ce16319521e4357a282bad1d4c2ce34c4d159561e9639a2a2bc3501e02b0356ce6d1b4cb63d95da2 ++
      wordBlock 12 40 0x31e4758ab28851071a860aa9bacc74cf228c28e2cc4d551151559171e75e8628639629a3aabbabc75cf50f515e1ab2353a242b54c68e79581e8d1a63⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h19 : TetraIrreducible3Modes.m661.check models[0]! input19=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input20 : Chunk := ⟨0,
      wordBlock 12 60 0x932b43d85303446674795885aceb1aca9d6301e02b0352604886d16f2910b4cb59da2dac0c614318565e699a6cb2bcb5d320ce1631956466a9a74b03c85d1a0460851032ce59571a963aa9c742462744854a96ce90391ab63d95 ++
      wordBlock 12 47 0x28828c28e3484d051051151559061a75975e8608628639609a09a29a3a2ba2cbabbacc34c35cf2cf515e1ab2343063a042944554868e81a8838d0a63d1525e26c4994b56c692b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h20 : TetraIrreducible3Modes.m687.check models[0]! input20=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input21 : Chunk := ⟨0,
      wordBlock 12 60 0xad1b03c2cc85d05d1dd4c04608508610310528e2ce34c34e4d14d551559561961e75e8639639a29a3a2ba2cbabc32c35cf50f515e1ab68ea63d1501d01e02b02e0330352442464814856ce6d16d6902903b4bb4cb63d95da2da5 ++
      wordBlock 12 32 0xee17319d35e4f59ab20c26327341148e4ae6f582291591db5edab0730ae11d22e41d6326866ae7a2832833a19a44a73⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h21 : TetraIrreducible3Modes.m688.check models[0]! input21=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input22 : Chunk := ⟨1,
      wordBlock 12 60 0x8338438f2a43a44a73a8cc2cc62c65c84c85c8cd02d4c04504608510628c2ce34c34e59561e71e75e862863963a2ba2caacbacc72c75cf215e306445672a63cac01e02b02e0332442464856ce6d66f2902b4bb4cb63d95da5dac ++
      wordBlock 12 22 0x68c885b1e26545591691ea6bb5ecb50ce0d614b19522c31631e3ac47566271682b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h22 : TetraIrreducible3Modes.m688.check models[0]! input22=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input23 : Chunk := ⟨3,
      wordBlock 12 60 0x4355596466ae7167a28f2a19ad1c62c85cd5d02d4c04608508610628e2cc2ce34c4d14d559161961e71e7598629629a2bacc35c72cf2cf50f530667268e791accd6201d01e02e0352464814856ce6d16d66f2902b4cb59da2dac ++
      wordBlock 12 25 0x5418198d18d5b1eca5a81c4226241548e4ae5516f5916aecb62cb5d9111e21e22e31e3ac41d⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h23 : TetraIrreducible3Modes.m688.check models[0]! input23=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input24 : Chunk := ⟨7,
      wordBlock 12 60 0x68171171688b8ab8f2a44a8ba8cb01b03b11c62c65c84c85c8cd0204504608308510310628c2ce51159571971e759862963aabaacbacc72c75cf2306445672883b19cac2442464814856ce6d66f2902903b4bb59b63d95da5dac ++
      wordBlock 12 28 0x27238c4ac55165e8e291191991eb2bcb50750ab0ce0d611e14b1631951a531631e3ac465475559642662⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h24 : TetraIrreducible3Modes.m688.check models[0]! input24=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input25 : Chunk := ⟨8,
      wordBlock 12 60 0x7117a288b8ab8f2a19a8bb01b03b11c85cd5d4c08508610328e2cc2ce34c4d14d551159161961e7197599629639a2aabbacc35cf2cf50f568e791883accb19d6201d01e02e0354814856ce6d16d66f2903b4bb4cb59b63da2dac ++
      wordBlock 12 14 0x3a22d64f50c68a3d7221e3ac41941d4355596866ae⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h25 : TetraIrreducible3Modes.m688.check models[0]! input25=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input26 : Chunk := ⟨10,
      wordBlock 12 60 0x8aba73a8bb01b03b11ba3c2cd02d05d1dd4c04304608310310534c34e51151559561e71975975e8639639a29a3a2ba2caabbabc32c3515e1ab883a63b19d1501d01e02b02e033035244246481902903b4bb4cb59b63d95da2da5 ++
      wordBlock 12 36 0xd593a5d1135e20e2632734ab551911919b5ed35dab0730ab1631951a522c22e41d43550555963264668171174e7a282b83283384388b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h26 : TetraIrreducible3Modes.m688.check models[0]! input26=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input27 : Chunk := ⟨14,
      wordBlock 12 60 0xce1661956666a97a2a74ad1b13c8dd1ad4c28e2ce34c34e4d14d551559561a61e71a75e8639639a29a3a29a2baa9babc34c35c74cf50f515e1ab23442968e81aa63d1501e02b03526627448d4a96ce6d191391ab4cb63d95da2 ++
      wordBlock 12 3 0x6f5b5edab⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h27 : TetraIrreducible3Modes.m688.check models[0]! input27=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input28 : Chunk := ⟨15,
      wordBlock 12 60 0x66266674e82b8888a88ca8f0a74a8cc62c8cc8dd1ad4c28828c2c82ce34c34e4d051059059561e71a71e75e8628639639a0a2bc34c74c7515e2343a08d0a6301e02b26026627027448848d4a86ca6ce91091891ab4cb63d94d95 ++
      wordBlock 12 35 0x67568dd1008d5a0a34cca03445565a65e6d06f0a6bb5ecb4cb5d74da0da807511e14e16316619521e31031e3663943a84754c85a8⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h28 : TetraIrreducible3Modes.m688.check models[0]! input28=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input29 : Chunk := ⟨17,
      wordBlock 12 60 0x7a17a27a98f095aad4af4ba1c8dcd5d1ad4ad4cd5a28e2cc2ce34c4d14d551059161e71a71e75a8608629629a2a29aa9ba9c35cf4cf50f542968e7918d0accd6201e03526026627048d4a96ca6ce6d191091891ab4cb61d94da2 ++
      wordBlock 12 19 0xb1ab1eca908e0296d06f58e0da911e21e2f43103944355615a96666a9⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h29 : TetraIrreducible3Modes.m688.check models[0]! input29=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

theorem span610 : TetraIrreducible3Modes.m610.Ranked models[0]! TetraPrefixes.p12 30 34 :=
  (((ModeRow.Ranked.leaf (j:=30) (ids:=TetraPrefixes.p12) input0 (by decide +kernel) h0).append (ModeRow.Ranked.leaf (j:=31) (ids:=TetraPrefixes.p12) input1 (by decide +kernel) h1)).append ((ModeRow.Ranked.leaf (j:=32) (ids:=TetraPrefixes.p12) input2 (by decide +kernel) h2).append (ModeRow.Ranked.leaf (j:=33) (ids:=TetraPrefixes.p12) input3 (by decide +kernel) h3)))

theorem span615 : TetraIrreducible3Modes.m615.Ranked models[0]! TetraPrefixes.p0 0 1 :=
  (ModeRow.Ranked.leaf (j:=0) (ids:=TetraPrefixes.p0) input4 (by decide +kernel) h4)

theorem span616 : TetraIrreducible3Modes.m616.Ranked models[0]! TetraPrefixes.p11 0 12 :=
  ((((ModeRow.Ranked.leaf (j:=0) (ids:=TetraPrefixes.p11) input5 (by decide +kernel) h5).append ((ModeRow.Ranked.leaf (j:=1) (ids:=TetraPrefixes.p11) input6 (by decide +kernel) h6).append (ModeRow.Ranked.leaf (j:=2) (ids:=TetraPrefixes.p11) input7 (by decide +kernel) h7))).append ((ModeRow.Ranked.leaf (j:=3) (ids:=TetraPrefixes.p11) input8 (by decide +kernel) h8).append ((ModeRow.Ranked.leaf (j:=4) (ids:=TetraPrefixes.p11) input9 (by decide +kernel) h9).append (ModeRow.Ranked.leaf (j:=5) (ids:=TetraPrefixes.p11) input10 (by decide +kernel) h10)))).append (((ModeRow.Ranked.leaf (j:=6) (ids:=TetraPrefixes.p11) input11 (by decide +kernel) h11).append ((ModeRow.Ranked.leaf (j:=7) (ids:=TetraPrefixes.p11) input12 (by decide +kernel) h12).append (ModeRow.Ranked.leaf (j:=8) (ids:=TetraPrefixes.p11) input13 (by decide +kernel) h13))).append ((ModeRow.Ranked.leaf (j:=9) (ids:=TetraPrefixes.p11) input14 (by decide +kernel) h14).append ((ModeRow.Ranked.leaf (j:=10) (ids:=TetraPrefixes.p11) input15 (by decide +kernel) h15).append (ModeRow.Ranked.leaf (j:=11) (ids:=TetraPrefixes.p11) input16 (by decide +kernel) h16)))))

theorem span625 : TetraIrreducible3Modes.m625.Ranked models[0]! TetraPrefixes.p0 0 1 :=
  (ModeRow.Ranked.leaf (j:=0) (ids:=TetraPrefixes.p0) input17 (by decide +kernel) h17)

theorem span631 : TetraIrreducible3Modes.m631.Ranked models[0]! TetraPrefixes.p0 0 1 :=
  (ModeRow.Ranked.leaf (j:=0) (ids:=TetraPrefixes.p0) input18 (by decide +kernel) h18)

theorem span661 : TetraIrreducible3Modes.m661.Ranked models[0]! TetraPrefixes.p0 0 1 :=
  (ModeRow.Ranked.leaf (j:=0) (ids:=TetraPrefixes.p0) input19 (by decide +kernel) h19)

theorem span687 : TetraIrreducible3Modes.m687.Ranked models[0]! TetraPrefixes.p0 0 1 :=
  (ModeRow.Ranked.leaf (j:=0) (ids:=TetraPrefixes.p0) input20 (by decide +kernel) h20)

theorem span688 : TetraIrreducible3Modes.m688.Ranked models[0]! TetraPrefixes.p11 0 9 :=
  ((((ModeRow.Ranked.leaf (j:=0) (ids:=TetraPrefixes.p11) input21 (by decide +kernel) h21).append (ModeRow.Ranked.leaf (j:=1) (ids:=TetraPrefixes.p11) input22 (by decide +kernel) h22)).append ((ModeRow.Ranked.leaf (j:=2) (ids:=TetraPrefixes.p11) input23 (by decide +kernel) h23).append (ModeRow.Ranked.leaf (j:=3) (ids:=TetraPrefixes.p11) input24 (by decide +kernel) h24))).append (((ModeRow.Ranked.leaf (j:=4) (ids:=TetraPrefixes.p11) input25 (by decide +kernel) h25).append (ModeRow.Ranked.leaf (j:=5) (ids:=TetraPrefixes.p11) input26 (by decide +kernel) h26)).append ((ModeRow.Ranked.leaf (j:=6) (ids:=TetraPrefixes.p11) input27 (by decide +kernel) h27).append ((ModeRow.Ranked.leaf (j:=7) (ids:=TetraPrefixes.p11) input28 (by decide +kernel) h28).append (ModeRow.Ranked.leaf (j:=8) (ids:=TetraPrefixes.p11) input29 (by decide +kernel) h29)))))


end Seven.GateBits.TetraIrreducible3Rows1
