module

public import Draft.Core.GateRowsData.Suffix011112
public import Draft.Core.GateRowsData.Suffix01112
public import Draft.Core.GateRowsData.Suffix011121
public import Draft.Core.GateRowsData.Suffix011211
public import Draft.Core.GateRowsData.Suffix01122
public import Draft.Core.GateRowsData.Suffix01212
public import Draft.Core.GateRowsData.Suffix01221
public import Draft.Core.GateRowsData.Suffix021111
public import Draft.Core.GateRowsData.Suffix02121
public import Draft.Core.GateRowsData.Suffix02211
public import Draft.Core.GateRowsData.Suffix0222
public import Draft.Core.GateRowsData.Suffix111111
public import Draft.Core.GateRowsData.cubeModes
public import Draft.Core.GateBlockSpan

@[expose] public section

/-! # Checked boundary blocks for the cube elementary gate -/

namespace Seven.GateBits.cubeRows1

def input0 : Chunk := ⟨0,
      wordBlock 24 43 0x2d5b0b35a78d35e78d4e0d134f481351e78d535654535794535d545a06565a36565a381662289d622a58729a6676081d76089d76281d86bae686bd61875d54948ca594e22594e3a5988ae69a9a669a9ae69ab2269abae6a1146ea11ca8a11d28ab4d13b9040db9046eb910eec0c333c0c670c0c6b0c5a68dcc8173cc8226ccc333⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified0 : cubeModes.m27378.check models[7]! input0 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix021111.fits (by decide +kernel)

def input1 : Chunk := ⟨0,
      wordBlock 24 42 0x4e0d134f581351e78d535654535794535d545a08d65a365662289d622b18629a66729a6676019d76081676089d76289d86bae686bca186bd61875d549483a594e22594eca5988a669a92269aba669abae6a1146ea11ca8a34d13b900eeb9040db910eeb9146ec0c333c0c670c0c6b0c1a68dcc8173cc8226ccc173ccc333⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified1 : cubeModes.m23004.check models[7]! input1 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix021111.fits (by decide +kernel)

def input2 : Chunk := ⟨0,
      wordBlock 24 23 0x76289d86bae6875d54a11ca8b910eeb9146ec0c670c5a68dccc17306346e11533329e68d2d5ae135054b4e08d6535d135a378a706b0a9883a5a86ca562c813a3440bc1a225⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified2 : cubeModes.m179010.check models[7]! input2 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix02121.fits (by decide +kernel)

def input3 : Chunk := ⟨0,
      wordBlock 24 29 0x535d5462289d76289d86bae686bca1875d54988ae69ab2269abae6ab4d13b9040db910eeb9146ec0c670c5a68d06346e08e89d11533329e68d2d5ae135054b4e08d65a378a706b0a86ba6694ed549883a562c813c1a225⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified3 : cubeModes.m60912.check models[7]! input3 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix02121.fits (by decide +kernel)

def input4 : Chunk := ⟨0,
      wordBlock 24 27 0x9abae6a11ca8b9142eb9146ec0c333c1a68dc5a68dcc8226cc8333ccc173ccc23306246808c8981113302d0ae62d5ae135054b4e08d6535d135a078d706b0a86ba66948d539883a5a83ca1629816a3240d⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified4 : cubeModes.m21546.check models[7]! input4 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix02121.fits (by decide +kernel)

def input5 : Chunk := ⟨0,
      wordBlock 24 26 0x76289d9a9a66a11ca8ab4d13b9146ec0c670c5a68dcc8333ccc33306346e29e68d2d0ae62d5ae135054b4e08d6535d135a378a706b0a948d5394ed549883a5a83ca1c4365662c813a3440bc1a225⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified5 : cubeModes.m8424.check models[7]! input5 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix02121.fits (by decide +kernel)

def input6 : Chunk := ⟨0,
      wordBlock 24 27 0x35a48d35e48d4e09134f4913535d945a36ca705b4b705b6176002e76201d86bb61948da59882669a92669ab266a114a8a86d94a86da5b9002ec0c270c436cacc801dccc0332ab6d651eda562c913875b4b⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified6 : cubeModes.m197478.check models[7]! input6 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix02211.fits (by decide +kernel)

def input7 : Chunk := ⟨0,
      wordBlock 24 24 0x2d5b6135048d35e48d4e09134f59135a36ca622918705b4b76002e86bb61948da594ed949a9266a114a8a86d94b9002ec436caccc0332ab6d651eda562c913875b4ba3248dc19266⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified7 : cubeModes.m79380.check models[7]! input7 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix02211.fits (by decide +kernel)

def input8 : Chunk := ⟨0,
      wordBlock 24 16 0x3557944e3d6151eda553478a62c913875b4b98eacaa3248d0514a810c2702ebb6159e6ca620913975d94a1048dc08266⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified8 : cubeModes.m40014.check models[7]! input8 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix0222.fits (by decide +kernel)

def input9 : Chunk := ⟨0,
      wordBlock 24 25 0x4e09134f49134f5913535d945a36ca622918705b6176002e76201d86bb6194ed949882669a92669ab266a114a8a86d94b9002eb9102ec0c270c436cacc801d2ab6d651eda562c913a3248d⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified9 : cubeModes.m26892.check models[7]! input9 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix02211.fits (by decide +kernel)

def input10 : Chunk := ⟨0,
      wordBlock 24 24 0x2d5b6135e48d4e09134f4913535d945a36ca622918705b4b76002e76201d94ed949882669a9266a86da5b90033c0c270c436d6cc80332ab6d651eda562c913875b4ba3248dc19266⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified10 : cubeModes.m21060.check models[7]! input10 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix02211.fits (by decide +kernel)

def input11 : Chunk := ⟨0,
      wordBlock 24 43 0x59b22659bd2a624468624ca872d8137403a586d23386d333976a5c98946e989ca8a12330a12670a1289dab640db808d6c0946ec09a5cc09b1804b8d606554b08b8d60963a51163a512554b2d4b182d842e35842e36a6b14dcd2a4f081d5a167094aca89b1a5c05289d0a433310946e3526b14e4d2a740816989a5cb8040dcc0226⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified11 : cubeModes.m35748.check models[7]! input11 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011121.fits (by decide +kernel)

def input12 : Chunk := ⟨0,
      wordBlock 24 24 0x53689d72d81386d333ab640dc5b22606346e08e89d1153332ab6b12ac6b03526b14e4d2a519d2851ed2a629816740816872a58875a5c989a5ca3440bb8040dc19226c1a225cc0226⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified12 : cubeModes.m73656.check models[7]! input12 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix01221.fits (by decide +kernel)

def input13 : Chunk := ⟨0,
      wordBlock 24 27 0x352b1853681d72d813989ca8ab640dc5b22605289d06346e08c89808e89d0a433310946e1113301153332ac6b03526b14e4d2a519d2862981662c813740816872a58989a5ca3240db8040dc1a225cc0226⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified13 : cubeModes.m16794.check models[7]! input13 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix01212.fits (by decide +kernel)

def input14 : Chunk := ⟨0,
      wordBlock 24 37 0x72c953975b9c98eceaa2046eab258dc592e6c696b00488d604c89805089d06054b0903a50953330a033312054b12246812346e291b182d1b1835942e3696b04dad284ded2a5226705b281d94cca896c2339ac2339b4a5805189810c4683556b14e3d2a74581398ea5cb8640dcc3226⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified14 : cubeModes.m105246.check models[7]! input14 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011121.fits (by decide +kernel)

def input15 : Chunk := ⟨0,
      wordBlock 24 43 0x352a1d53685c53695c59bc2e59bc6e59bcee72d85472d95472d994809d2886d2b186d2f186d373976a1d976a9d976b9dab650aab658dc5b2a1c5b2e604b8d606554b08b8d60963a51163a512146e12554b2d4b182d842e35842e4f081d52167084aca89a823305289d0a433310946e3526b14e4d2a740816989a5cb8040dcc0226⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified15 : cubeModes.m210222.check models[7]! input15 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011211.fits (by decide +kernel)

def input16 : Chunk := ⟨0,
      wordBlock 24 40 0xc5a2e1cc554b2eb77159ecea72c953975b9cab258dc0846ec592e60488d60888d60903a51103a512054b12346e291b183696b036c6b04d9d284e2d2876981676b81684cca898ca589ac2339b2a58bb440bbb540bcd9226cda225cde2250518980a233010c4683556b14e3d2a74581398ea5cb8640dcc3226⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified16 : cubeModes.m48384.check models[7]! input16 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011112.fits (by decide +kernel)

def input17 : Chunk := ⟨0,
      wordBlock 24 43 0x59bc2e59bc6e624ca872d85472d95486d2b186d2f197640d976a1d976a9d976b9d9ad233a12670ab650aab658db808d6c0946ec5b2a1c5b2e6c5b36106554b08b8d60963a51163a512554b294b1835842e36a6b14f081d5216705a16705b081d84aca894aca805289d0a433310946e3526b14e4d2a740816989a5cb8040dcc0226⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified17 : cubeModes.m35262.check models[7]! input17 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011121.fits (by decide +kernel)

def input18 : Chunk := ⟨0,
      wordBlock 24 41 0x622a70629a7062cb33729194729a707461a576018d76082e76218d7628a886baf1872c9d875d5c94839d97221d97239d98821d9a9a709abaf1a11c98a11d18a32d18a34c98a830e6a8318aa860caa861a5ab4d18b830e6b91470c0c318c0c6a8c196a8c1a668c1a6a8c43161c450e1c5a6a8cc821dccc153ccc318⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified18 : cubeModes.m86292.check models[7]! input18 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input19 : Chunk := ⟨1,
      wordBlock 24 44 0x4e083351e78451ed445356445996446228b1629a4462c8b062cb02729a4474680d74688d76083376088d76280d86bac286bc8186bd41872d41875ac1875c81875d4494822e94e3aa972c8198822e9a9a44a32458a32c81b83426b83466b90466b91426c0c32ac19328c19644c1a328c1a681c5a681cc5213cc5313cc8313ccc213ccc32a⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified19 : cubeModes.m86292.check models[7]! input19 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input20 : Chunk := ⟨0,
      wordBlock 24 21 0xab64cac5b2e6c5b36108b8d60943330963a51163a512554b2d4b1836a6b14dcd2a94aca89682339b1a5c05289d0a433310946e4e4d2a740816b8040dcc0226⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified20 : cubeModes.m14121.check models[7]! input20 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix01112.fits (by decide +kernel)

def input21 : Chunk := ⟨0,
      wordBlock 24 45 0x72d85472d95472d9947808d6809a5c809b18809ca886d2b186d3338ed233976a1d976a5c976b9d989b18989c2e989ca8989ceeab650aab658dac040dac054bb8054bc5b226c5b2e6c5b36104a89d06554b08b8d60943330963a51163a512146e294b182d842e36a6b14dcd2a5216705b081d7688169b1a5c05289d0a43333526b14e4d2a740816⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified21 : cubeModes.m191268.check models[7]! input21 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011121.fits (by decide +kernel)

def input22 : Chunk := ⟨0,
      wordBlock 24 43 0x86d2b186d2f186d33386d373976a1d976a5c976b9d989c2e989cee99b226a24468a24ca8ab64caab650aab658db9b46ec12670c5b2e6c5b361c6d6b1ced23304a89d06554b08b8d60943330963a51163a512146e12554b36a6b14dcd2a5b081d7688169b1a5ccd822605289d0a433310946e3526b14e4d2a740816b8040dcc0226⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified22 : cubeModes.m73170.check models[7]! input22 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011121.fits (by decide +kernel)

def input23 : Chunk := ⟨0,
      wordBlock 24 43 0x4e463353699d59bc2e59bcee59bd2a72d85472d95472d9947408d686d2f186d33386d373976a1d976a5c976b9d989ca89ad233ab650aab658db8054bc5b2a1c5b2e604a89d06554b08b8d60943330963a535842e5216705a167084aca894aca89a8233bb040d05289d0a433310946e3526b14e4d2a740816989a5cb8040dcc0226⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified23 : cubeModes.m33804.check models[7]! input23 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011121.fits (by decide +kernel)

def input24 : Chunk := ⟨0,
      wordBlock 24 41 0x5a08ee6228a8629a7062cb33705161729194729a707461a576082e7628a886baf1872c9d875d5c94ec9d97239d98821d9a9a709abaf1a11470a11d18a32c9da32d18a34c98a830e6a861a5ab418aab4d18b830e6b91470c0c318c0c6a8c1966ec196a8c1a668c1a6a8c450e1c5a161c5a6a8cc821dccc153ccc318⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified24 : cubeModes.m29430.check models[7]! input24 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input25 : Chunk := ⟨1,
      wordBlock 24 42 0x2d55612ecb024e083351978451e644535644535784535d445996445a08335a38f16228b16298b0629a4462c8b062cb02729a4474688d76280d7628b186bac286bc8186bd41872ac1872c81875ac1875d4494822e94e3aa9abac2a32458a32c81a34458a34d02ab4d02b83466b91426c19644c1a328c1a681c5a681ccc32a⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified25 : cubeModes.m29430.check models[7]! input25 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input26 : Chunk := ⟨0,
      wordBlock 24 43 0x59bcee59bd2a72d85472d99486d2b186d2f186d37397640d976a9d976b9d989c6ea12670a1289dab64caab658dc09898c5b226c5b2e6cc054b06554b08b8d60943330963a51163a512554b2d4b182d842e36a6b14dcd2a5216705b081d84aca89682339a82339b1a5c05289d0a433310946e4e4d2a740816989a5cb8040dcc0226⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified26 : cubeModes.m16308.check models[7]! input26 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011112.fits (by decide +kernel)

def input27 : Chunk := ⟨0,
      wordBlock 24 35 0x3507734e0cee746954988b9db8358acc52e12d56b12d5a5c35a4684f4898599d285a36b15a3d2a7058137298d694ea5c94ed2a972a589a9330a8640dab454bc43226c5a3a506246808c8981113302ab6b12ac6b051ed2a629816872a58875a5ca3240da3440bc1a225⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified27 : cubeModes.m67338.check models[7]! input27 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011211.fits (by decide +kernel)

def input28 : Chunk := ⟨0,
      wordBlock 24 25 0x352670352b184e467053689d72d81386d333989b18989ca8ab640db8054bc5b226cc03a505289d06346e08e89d0a433310946e1153332ab6b12ac6b0519d2851ed2a629816872a58a3440b⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified28 : cubeModes.m14850.check models[7]! input28 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix01122.fits (by decide +kernel)

def input29 : Chunk := ⟨0,
      wordBlock 24 21 0x976b9d989ceeab658dc5b2e62ab6f12d5b5c3526b135a4a84e4d2a4f491851edaa5a36f162c913740816875b5c94edaa989a5ca3248db8040dc19266cc0226⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified29 : cubeModes.m33318.check models[7]! input29 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix01221.fits (by decide +kernel)

def groups : List ChunkGroup := [⟨cubeModes.m27378,[input0]⟩,⟨cubeModes.m23004,[input1]⟩,⟨cubeModes.m179010,[input2]⟩,⟨cubeModes.m60912,[input3]⟩,⟨cubeModes.m21546,[input4]⟩,⟨cubeModes.m8424,[input5]⟩,⟨cubeModes.m197478,[input6]⟩,⟨cubeModes.m79380,[input7]⟩,⟨cubeModes.m40014,[input8]⟩,⟨cubeModes.m26892,[input9]⟩,⟨cubeModes.m21060,[input10]⟩,⟨cubeModes.m35748,[input11]⟩,⟨cubeModes.m73656,[input12]⟩,⟨cubeModes.m16794,[input13]⟩,⟨cubeModes.m105246,[input14]⟩,⟨cubeModes.m210222,[input15]⟩,⟨cubeModes.m48384,[input16]⟩,⟨cubeModes.m35262,[input17]⟩,⟨cubeModes.m86292,[input18]⟩,⟨cubeModes.m86292,[input19]⟩,⟨cubeModes.m14121,[input20]⟩,⟨cubeModes.m191268,[input21]⟩,⟨cubeModes.m73170,[input22]⟩,⟨cubeModes.m33804,[input23]⟩,⟨cubeModes.m29430,[input24]⟩,⟨cubeModes.m29430,[input25]⟩,⟨cubeModes.m16308,[input26]⟩,⟨cubeModes.m67338,[input27]⟩,⟨cubeModes.m14850,[input28]⟩,⟨cubeModes.m33318,[input29]⟩]

theorem checked : groups.all (fun g => g.check models[7]!) = true := by
  simp [groups,ChunkGroup.check,verified0,verified1,verified2,verified3,verified4,verified5,verified6,verified7,verified8,verified9,verified10,verified11,verified12,verified13,verified14,verified15,verified16,verified17,verified18,verified19,verified20,verified21,verified22,verified23,verified24,verified25,verified26,verified27,verified28,verified29]

theorem span27378 : cubeModes.m27378.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input0 verified0)

theorem span23004 : cubeModes.m23004.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input1 verified1)

theorem span179010 : cubeModes.m179010.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input2 verified2)

theorem span60912 : cubeModes.m60912.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input3 verified3)

theorem span21546 : cubeModes.m21546.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input4 verified4)

theorem span8424 : cubeModes.m8424.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input5 verified5)

theorem span197478 : cubeModes.m197478.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input6 verified6)

theorem span79380 : cubeModes.m79380.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input7 verified7)

theorem span40014 : cubeModes.m40014.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input8 verified8)

theorem span26892 : cubeModes.m26892.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input9 verified9)

theorem span21060 : cubeModes.m21060.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input10 verified10)

theorem span35748 : cubeModes.m35748.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input11 verified11)

theorem span73656 : cubeModes.m73656.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input12 verified12)

theorem span16794 : cubeModes.m16794.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input13 verified13)

theorem span105246 : cubeModes.m105246.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input14 verified14)

theorem span210222 : cubeModes.m210222.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input15 verified15)

theorem span48384 : cubeModes.m48384.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input16 verified16)

theorem span35262 : cubeModes.m35262.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input17 verified17)

theorem span86292 : cubeModes.m86292.Span models[7]! 0 2 :=
  ((ModeRow.Span.leaf input18 verified18).append (ModeRow.Span.leaf input19 verified19))

theorem span14121 : cubeModes.m14121.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input20 verified20)

theorem span191268 : cubeModes.m191268.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input21 verified21)

theorem span73170 : cubeModes.m73170.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input22 verified22)

theorem span33804 : cubeModes.m33804.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input23 verified23)

theorem span29430 : cubeModes.m29430.Span models[7]! 0 2 :=
  ((ModeRow.Span.leaf input24 verified24).append (ModeRow.Span.leaf input25 verified25))

theorem span16308 : cubeModes.m16308.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input26 verified26)

theorem span67338 : cubeModes.m67338.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input27 verified27)

theorem span14850 : cubeModes.m14850.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input28 verified28)

theorem span33318 : cubeModes.m33318.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input29 verified29)

end Seven.GateBits.cubeRows1
