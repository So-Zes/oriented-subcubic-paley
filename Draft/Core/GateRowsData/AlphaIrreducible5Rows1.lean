module

public import Draft.Core.GateRowsData.Suffix21112
public import Draft.Core.GateRowsData.Suffix31112
public import Draft.Core.GateRankedSpan
public import Draft.Core.GateRowsData.AlphaIrreducible5Modes
public import Draft.Core.GateRowsData.AlphaPrefixLists

@[expose] public section

/-! # Scalar-representative centre-word blocks -/

namespace Seven.GateBits.AlphaIrreducible5Rows1

def input0 : Chunk := ⟨73,
      wordBlock 15 54 0x33d55408b84570aae466671635d51a6e2add2cc6218cd31b366a9cd659cca8a75545aa9b5566ea65d55bab586bb1c8678ecf2d9e8981ab81a7220e469cad3a197632ed31dacd01ea06b50a6ed1601ec06b891b31930757320ea32a22e11ec2bd9c46eb163a0⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h0 : AlphaIrreducible5Modes.m605.check models[1]! input0=true := by
  apply ModeRow.check_shared (columns := Suffix21112.fits)
  all_goals decide +kernel

def input1 : Chunk := ⟨74,
      wordBlock 15 57 0x3b4ba91b708ae156270cc23994585aba8b7547418ea20d460a8d382d708ae163cd659c3b399674aa2eb5516aacdd55bab586bb1c36390cf1d9e5b3d1301e6056c479c0d39107234e569d0cbb5976c7407a855d429c03d80af31938437106e98ea82dd15c23d5522eb163a0⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h1 : AlphaIrreducible5Modes.m605.check models[1]! input1=true := by
  apply ModeRow.check_shared (columns := Suffix21112.fits)
  all_goals decide +kernel

def input2 : Chunk := ⟨75,
      wordBlock 15 58 0x1c39d471a8117653318b073710541cea20d460a8d35466e8a5d1ac5098ab31ba66a9cd659c3b399674acec59dca8b1d559aac1868f1c363a6c7599e3b3cb301e6056c479c81b91a72b4e865da63b5976c7407aa14dc2cb959807b11a31ab74c6ea31dd1e306ce235522eb161ab⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h2 : AlphaIrreducible5Modes.m605.check models[1]! input2=true := by
  apply ModeRow.check_shared (columns := Suffix21112.fits)
  all_goals decide +kernel

def input3 : Chunk := ⟨76,
      wordBlock 15 60 0x7418e87280ed408a85156a2e0ab85074e95182a845519b8ab71b2e8d611dc2578ab3182668acd539acb399674acea39dca8aed163aab35582ea65d55bab586571c863ac606ae40dc88391a72b4ec65da63b63a06b42aea42d4a9b859765711a30ab7106e642a82dd15c1579c46aa463a0 ++
      wordBlock 15 4 0xc31aed473813818⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h3 : AlphaIrreducible5Modes.m605.check models[1]! input3=true := by
  apply ModeRow.check_shared (columns := Suffix21112.fits)
  all_goals decide +kernel

def input4 : Chunk := ⟨0,
      wordBlock 15 48 0x34cc69d1354ac859a273468b6716d12dea6d38daf26f551aaa46968aad955b44b6ae13a4a6396bd2d8e631cd639b4736aca1495052c6a5c54bca9ba34e9ca10d615ac6384690a1a5474ace98573354a231a634d1ca216181cd15⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h4 : AlphaIrreducible5Modes.m607.check models[1]! input4=true := by
  apply ModeRow.check_shared (columns := Suffix31112.fits)
  all_goals decide +kernel

def input5 : Chunk := ⟨1,
      wordBlock 15 54 0x165294f553350eacd1a294685aa5110a36147434866918d3a431586350cca58194852a985b38ba71a8e359c6d78db1a91a59aab4556cac26384e90d8e1d14b4c969d2d7a5b1cd9528585414d0f1ba34c64a06940f284652bd0a1617aca8e98589a394434303⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h5 : AlphaIrreducible5Modes.m607.check models[1]! input5=true := by
  apply ModeRow.check_shared (columns := Suffix31112.fits)
  all_goals decide +kernel

def input6 : Chunk := ⟨3,
      wordBlock 15 53 0x170d2f545198b2a1666299ab6aa1b315852e0a6e693ba2946858d308a6749a744d0a9a3618143329a3452a4a67154e2da25b54b7aa6ce4daa9bd538aa79559a32d325d114292a0a5c54d0c9ba24e98a079423295e84650a1a50cca1a288c9a394432ca9⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h6 : AlphaIrreducible5Modes.m607.check models[1]! input6=true := by
  apply ModeRow.check_shared (columns := Suffix31112.fits)
  all_goals decide +kernel

def input7 : Chunk := ⟨7,
      wordBlock 15 49 0x1666594b2c4ca7aa9ab86cd0dd0ac19585528d0b16163146328d851d1454c31586350cc8aa6168e2d9ca34548d2cd55b2b09d21d14b6397473654a15942c2a0656acb191ba34c64a079423295e846b0a1617a944334c69a394434305⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h7 : AlphaIrreducible5Modes.m607.check models[1]! input7=true := by
  apply ModeRow.check_shared (columns := Suffix31112.fits)
  all_goals decide +kernel

def input8 : Chunk := ⟨8,
      wordBlock 15 52 0x96e85c34a66a6f15356568cb829b9a99d269d1342a68d5102a26668d14ce2a9c5a38b6716d14daa9bd538aa79551a2b68a531cb4c96c72e88a1595032a0a56acb1a16352e2a6864dd1a6744e989d39421ac29943330b0a2194462ce8698d3474b1a⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h8 : AlphaIrreducible5Modes.m607.check models[1]! input8=true := by
  apply ModeRow.check_shared (columns := Suffix31112.fits)
  all_goals decide +kernel

def input9 : Chunk := ⟨10,
      wordBlock 15 53 0x4aa695cc53a547ac366858c6998d3a28995152b216682cd139a346a38d671b4e36bc6d8d468a8d55206a45548d29955b44b68d6d5ca63969d2d7a5b1cba398c7358e6cacda29b5650a4a8195ab3432a10d615ac6384690a1a5474cd52886698d442c303⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h9 : AlphaIrreducible5Modes.m607.check models[1]! input9=true := by
  apply ModeRow.check_shared (columns := Suffix31112.fits)
  all_goals decide +kernel

def input10 : Chunk := ⟨14,
      wordBlock 15 58 0xbc2ccea9a050eb25ae4da52b0a5c18b871a34371898394392c2358d70ab215a42c694386998d3a268d4d6ab2165834d1a2d9c5d38d461ace36bc6d8d367291a532b09d2531cb4c969d2d7a5b1cd639b2a5418bca9a1e363c99d53a7284358c708d261594462cea698d442c306⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h10 : AlphaIrreducible5Modes.m607.check models[1]! input10=true := by
  apply ModeRow.check_shared (columns := Suffix31112.fits)
  all_goals decide +kernel

def input11 : Chunk := ⟨15,
      wordBlock 15 48 0x85093380b282ca82d905b40d461ace36986d8d37928d05234a6416caada05b5909d61b1c3a094c72d3a5af4b6398c136426d6142c2b585c40d0f1b1e4ce49d3940f284652bcb0b1630423485e5287a5464c2c288a9a221834d10⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h11 : AlphaIrreducible5Modes.m607.check models[1]! input11=true := by
  apply ModeRow.check_shared (columns := Suffix31112.fits)
  all_goals decide +kernel

def input12 : Chunk := ⟨16,
      wordBlock 15 54 0x16d2cb4b4c1cb195636428499c09a1535aa888590ab281654431096112c60a44148c29905530aa716ce2e9c6d8d36728d05220a6416682d105b40b6b213a4a6396c731826c84da09b585418ad617954cea9d39421ac2c58c108d25644cac99a05118b3a9a60⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h12 : AlphaIrreducible5Modes.m607.check models[1]! input12=true := by
  apply ModeRow.check_shared (columns := Suffix31112.fits)
  all_goals decide +kernel

def input13 : Chunk := ⟨17,
      wordBlock 15 48 0x36b92d713ba294695c49a1535626b586050c7a68d14ce2d185b20b6816f22e9c9b4137927104f2aa3414882990848d098213943a0969936b0a8316342e206c693a7281e52bcb0b163142f2951932b0a2294462ce869893444306⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h13 : AlphaIrreducible5Modes.m607.check models[1]! input13=true := by
  apply ModeRow.check_shared (columns := Suffix31112.fits)
  all_goals decide +kernel

def input14 : Chunk := ⟨18,
      wordBlock 15 56 0x36610d98b8717323710a51a16342d085e13388b382c8586350c7a1994b0896213468b4416ce2da05bc8ba71a8835906d8d36726d04e20a3414832990532ab65613943a096c7318e6b1cd952e206e81339274e503ca1154af2c2b58c50bca544144334c0698d442c306⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h14 : AlphaIrreducible5Modes.m607.check models[1]! input14=true := by
  apply ModeRow.check_shared (columns := Suffix31112.fits)
  all_goals decide +kernel

def input15 : Chunk := ⟨19,
      wordBlock 15 48 0x95e05680b991b104ee92b8a5791a744d589ad25834b0e96213468a64168c35106b38da71b5e36c69bc946829105320b6b2121c24684c70d8e5a74b5e9b5850acb1a1b1a363c6e8133a274c5086b18a50f4a889958510cd31c306⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h15 : AlphaIrreducible5Modes.m607.check models[1]! input15=true := by
  apply ModeRow.check_shared (columns := Suffix31112.fits)
  all_goals decide +kernel

def input16 : Chunk := ⟨20,
      wordBlock 15 53 0x2c989a045420ac41a344ee8b08d63642d085e12b8a5794cc8288869d13562c8859510c40a4414c82de46d31379291a532ab4416c82da05b59091613aca629699358e6cacda09b5850b0ad626724e98a1156162c6258c70a165464cac34c4a21658d4d10⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h16 : AlphaIrreducible5Modes.m607.check models[1]! input16=true := by
  apply ModeRow.check_shared (columns := Suffix31112.fits)
  all_goals decide +kernel

def input17 : Chunk := ⟨21,
      wordBlock 15 47 0x10a126702ca8863d2c60a42954c2d105b38b791a8836c69b3937928d05220a46948f2d955b40b6b213aca6396c731826d04dac285856b0b8817904ce49d39421a95e585908d2142c2f295112b226564cd0288669821834d10⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h17 : AlphaIrreducible5Modes.m607.check models[1]! input17=true := by
  apply ModeRow.check_shared (columns := Suffix31112.fits)
  all_goals decide +kernel

def input18 : Chunk := ⟨22,
      wordBlock 15 54 0x257827164e649e3146415082b4056a0b9917ac4ee8b1b251a4aa095a13389342a6ac4d6b2c4268d148529905538b4616ce2de46b20da61b634de49e5546829105320b6b2531cb4c96c72e826d6142b2a0c98d133aa74e58592a225464cac288c59d0d314b1a⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h18 : AlphaIrreducible5Modes.m607.check models[1]! input18=true := by
  apply ModeRow.check_shared (columns := Suffix31112.fits)
  all_goals decide +kernel

def input19 : Chunk := ⟨23,
      wordBlock 15 51 0x5eb14a342f095953388b281a744d693468b4416c82d9c5bc8ba71b4c4d9c9bc946829065220a4794c82dac848d098213943a09699318e6cacdac2c685c40d8d26724e9ca079423295e5856b0b16312c635ac70bca5464cac34c49a31442c306⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h19 : AlphaIrreducible5Modes.m607.check models[1]! input19=true := by
  apply ModeRow.check_shared (columns := Suffix31112.fits)
  all_goals decide +kernel

def input20 : Chunk := ⟨24,
      wordBlock 15 60 0x51513408d681b5c87592d70a8415a02b5068d0d88285a5846b1ae14242ac85690b1a50e4aa095c051ad642cb0696112c40a4414c835106a30d671b4e36bca34148d2990532ab656121ca6094c72d3a5af4b639ac73654a159a1e363c6e81421ac2b58c4b18e11a4a8c9856510cd304306 ++
      wordBlock 15 4 0x2a6053a216b4af0⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h20 : AlphaIrreducible5Modes.m607.check models[1]! input20=true := by
  apply ModeRow.check_shared (columns := Suffix31112.fits)
  all_goals decide +kernel

def input21 : Chunk := ⟨25,
      wordBlock 15 49 0x1794360d0a121684ce2288869d16502ca8960c5220a6416f2359c6d30da71b5e36c69bc96882d905b40b6b213ac3638741298e5a74b5e9b2136566d6142c2b5858d1339274c5858b1816314234850b2a326564cd034c49a321834b1a⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h21 : AlphaIrreducible5Modes.m607.check models[1]! input21=true := by
  apply ModeRow.check_shared (columns := Suffix31112.fits)
  all_goals decide +kernel

def input22 : Chunk := ⟨26,
      wordBlock 15 53 0x294b9a04a3ca1ba14342e1c98394a1ac5558d90a1216842e085e051d0b2aa68d59510c40a44148c29585320aa616ce2e9c9b3948d299559a0b6416caada05b59098213a42758741318a6b1cd909b585418ad626754e9ca10d631c234985732b1442cd10⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h22 : AlphaIrreducible5Modes.m607.check models[1]! input22=true := by
  apply ModeRow.check_shared (columns := Suffix31112.fits)
  all_goals decide +kernel

def input23 : Chunk := ⟨27,
      wordBlock 15 51 0x5198b871a3484570a1215642e234cc9a1535ac30286352c18a4296882d905bc8ba71a8c359c6d30db1a6c84de49c413caa8d05220a642131427284e90e825a64b5e96c65418b881790343c6c79339281e52bd0bca5461445288c698d3444306⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h23 : AlphaIrreducible5Modes.m607.check models[1]! input23=true := by
  apply ModeRow.check_shared (columns := Suffix31112.fits)
  all_goals decide +kernel

def input24 : Chunk := ⟨42,
      wordBlock 15 60 0x2d1a6d714cd4b5c2e1c98a53232815503aa10942d2872582b0b1a5074c1534bc9a19346a6a94d6ab2165834d1a290a52a4b4716ce2daa5bd4d471acc36989b39368a6f54f22a3556d142469699358a6d114292a0c56a4b1a9791343c6c794ad2c62850d0bd25474ace99aa51193472885 ++
      wordBlock 15 7 0x10d525ce152e2b4251b8a4694c5⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h24 : AlphaIrreducible5Modes.m607.check models[1]! input24=true := by
  apply ModeRow.check_shared (columns := Suffix31112.fits)
  all_goals decide +kernel

def input25 : Chunk := ⟨43,
      wordBlock 15 58 0xaa2294236b8b650b8b17322f446c193b1284258a05918b381a4634cca27a1994b0e290a5530b4716c82d9c5b40b791a8e35986d3136426ce4de4a44148d2cd55b59091a131427286c50e8a6304dac2e206878d8f2672503ca1194ad2c60850b0bd217aa68e510d0c1a58f4d10⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h25 : AlphaIrreducible5Modes.m607.check models[1]! input25=true := by
  apply ModeRow.check_shared (columns := Suffix31112.fits)
  all_goals decide +kernel

def input26 : Chunk := ⟨44,
      wordBlock 15 56 0x2a88568668c291853530dd25b09b99374298a54282c505a99305667016464d0ca20544ca8a9963052a4aa6168e2d9c5b54b7a9ac836b29b3937aa8d15220a6456d64a6096b336b0a1495062b5256b0d0ca6355032a5656304235850b0bd250ccac899a051193474d10⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h26 : AlphaIrreducible5Modes.m607.check models[1]! input26=true := by
  apply ModeRow.check_shared (columns := Suffix31112.fits)
  all_goals decide +kernel

def input27 : Chunk := ⟨45,
      wordBlock 15 45 0x16ce2dea6d64dad26f451a0b3456c8ada25b5309ca5accb5a96c52e8a6b14d919b4536b0a1495062b5258d4b881a1936346e8931aa6724e98a0794232c62850d0bca50ccacc985332a4a231a624d1cb2a61834b1a⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h27 : AlphaIrreducible5Modes.m607.check models[1]! input27=true := by
  apply ModeRow.check_shared (columns := Suffix31112.fits)
  all_goals decide +kernel

def input28 : Chunk := ⟨46,
      wordBlock 15 49 0x4b6197426e653a5284250a10bc0b281670511ca2a618f433296313468a54968e2d905b38b681ac836b29b213792710523ca6456d1427286c50e8a5accd629b4450a4ad497103432a079423295a58c50a1a1794cd534c0a2154434306⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h28 : AlphaIrreducible5Modes.m607.check models[1]! input28=true := by
  apply ModeRow.check_shared (columns := Suffix31112.fits)
  all_goals decide +kernel

def input29 : Chunk := ⟨47,
      wordBlock 15 51 0x5dd0d231a7251332c3a58816cc2da25bc8b7a174c351c6b30da61b5a36c49b3137929105322b3456c8ada25b59091a5314b4c96b52d8a5d14c629ac536466d14dac285256a4d0f26725032a565631428685e9287a5474ace985269821834b1a⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h29 : AlphaIrreducible5Modes.m607.check models[1]! input29=true := by
  apply ModeRow.check_shared (columns := Suffix31112.fits)
  all_goals decide +kernel

theorem span605 : AlphaIrreducible5Modes.m605.Ranked models[1]! AlphaPrefixes.p32 30 34 :=
  (((ModeRow.Ranked.leaf (j:=30) (ids:=AlphaPrefixes.p32) input0 (by decide +kernel) h0).append (ModeRow.Ranked.leaf (j:=31) (ids:=AlphaPrefixes.p32) input1 (by decide +kernel) h1)).append ((ModeRow.Ranked.leaf (j:=32) (ids:=AlphaPrefixes.p32) input2 (by decide +kernel) h2).append (ModeRow.Ranked.leaf (j:=33) (ids:=AlphaPrefixes.p32) input3 (by decide +kernel) h3)))

theorem span607 : AlphaIrreducible5Modes.m607.Ranked models[1]! AlphaPrefixes.p311 0 26 :=
  (((((ModeRow.Ranked.leaf (j:=0) (ids:=AlphaPrefixes.p311) input4 (by decide +kernel) h4).append ((ModeRow.Ranked.leaf (j:=1) (ids:=AlphaPrefixes.p311) input5 (by decide +kernel) h5).append (ModeRow.Ranked.leaf (j:=2) (ids:=AlphaPrefixes.p311) input6 (by decide +kernel) h6))).append ((ModeRow.Ranked.leaf (j:=3) (ids:=AlphaPrefixes.p311) input7 (by decide +kernel) h7).append ((ModeRow.Ranked.leaf (j:=4) (ids:=AlphaPrefixes.p311) input8 (by decide +kernel) h8).append (ModeRow.Ranked.leaf (j:=5) (ids:=AlphaPrefixes.p311) input9 (by decide +kernel) h9)))).append (((ModeRow.Ranked.leaf (j:=6) (ids:=AlphaPrefixes.p311) input10 (by decide +kernel) h10).append ((ModeRow.Ranked.leaf (j:=7) (ids:=AlphaPrefixes.p311) input11 (by decide +kernel) h11).append (ModeRow.Ranked.leaf (j:=8) (ids:=AlphaPrefixes.p311) input12 (by decide +kernel) h12))).append (((ModeRow.Ranked.leaf (j:=9) (ids:=AlphaPrefixes.p311) input13 (by decide +kernel) h13).append (ModeRow.Ranked.leaf (j:=10) (ids:=AlphaPrefixes.p311) input14 (by decide +kernel) h14)).append ((ModeRow.Ranked.leaf (j:=11) (ids:=AlphaPrefixes.p311) input15 (by decide +kernel) h15).append (ModeRow.Ranked.leaf (j:=12) (ids:=AlphaPrefixes.p311) input16 (by decide +kernel) h16))))).append ((((ModeRow.Ranked.leaf (j:=13) (ids:=AlphaPrefixes.p311) input17 (by decide +kernel) h17).append ((ModeRow.Ranked.leaf (j:=14) (ids:=AlphaPrefixes.p311) input18 (by decide +kernel) h18).append (ModeRow.Ranked.leaf (j:=15) (ids:=AlphaPrefixes.p311) input19 (by decide +kernel) h19))).append ((ModeRow.Ranked.leaf (j:=16) (ids:=AlphaPrefixes.p311) input20 (by decide +kernel) h20).append ((ModeRow.Ranked.leaf (j:=17) (ids:=AlphaPrefixes.p311) input21 (by decide +kernel) h21).append (ModeRow.Ranked.leaf (j:=18) (ids:=AlphaPrefixes.p311) input22 (by decide +kernel) h22)))).append (((ModeRow.Ranked.leaf (j:=19) (ids:=AlphaPrefixes.p311) input23 (by decide +kernel) h23).append ((ModeRow.Ranked.leaf (j:=20) (ids:=AlphaPrefixes.p311) input24 (by decide +kernel) h24).append (ModeRow.Ranked.leaf (j:=21) (ids:=AlphaPrefixes.p311) input25 (by decide +kernel) h25))).append (((ModeRow.Ranked.leaf (j:=22) (ids:=AlphaPrefixes.p311) input26 (by decide +kernel) h26).append (ModeRow.Ranked.leaf (j:=23) (ids:=AlphaPrefixes.p311) input27 (by decide +kernel) h27)).append ((ModeRow.Ranked.leaf (j:=24) (ids:=AlphaPrefixes.p311) input28 (by decide +kernel) h28).append (ModeRow.Ranked.leaf (j:=25) (ids:=AlphaPrefixes.p311) input29 (by decide +kernel) h29))))))


end Seven.GateBits.AlphaIrreducible5Rows1
