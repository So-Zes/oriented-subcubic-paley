module

public import Draft.Core.GateComputedColumn
public import Draft.Core.GateRowsData.Suffix21121
public import Draft.Core.GateRowsData.Suffix22111
public import Draft.Core.GateRankedSpan
public import Draft.Core.GateRowsData.AlphaIrreducible10Modes
public import Draft.Core.GateRowsData.AlphaPrefixLists

@[expose] public section

/-! # Scalar-representative centre-word blocks -/

namespace Seven.GateBits.AlphaIrreducible10Rows1

def input0 : Chunk := ⟨8,
      wordBlock 15 37 0x401e89112b8a579191b372480b501b20764ec8a52601b44ad89933224a1595032c6a5e54d8d26354ce89d314acca8899525400ad696362e24686cdd227495080b59250dccd2⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h0 : AlphaIrreducible10Modes.m930.check models[1]! input0=true := by
  apply ModeRow.check_shared (columns := Suffix21121.fits)
  all_goals decide +kernel

def input1 : Chunk := ⟨10,
      wordBlock 15 42 0x14a1a951582b007a01ac0f289112a665504c2399c440d88d6990032246649016a03640ec856d13223645292b56e10dc4808913306ca15950352b2b0ae5444ace2a00686cdd2281b508108da656ccd2⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h1 : AlphaIrreducible10Modes.m930.check models[1]! input1=true := by
  apply ModeRow.check_shared (columns := Suffix21121.fits)
  all_goals decide +kernel

def input2 : Chunk := ⟨14,
      wordBlock 15 44 0xc953a46b5a631a464ecd225a56b5ad795b434a9325276a5ed59dac8de112c2c992b7489691bd2b7ac6f5adba66ba279a3583a30a96358e215ccad074a1e5511aa676159c6078d8d83b30ad7749446ee6960ad⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h2 : AlphaIrreducible10Modes.m930.check models[1]! input2=true := by
  apply ModeRow.check_shared (columns := Suffix21121.fits)
  all_goals decide +kernel

def input3 : Chunk := ⟨15,
      wordBlock 15 46 0x32a6691ad698ce91a56b5ad70ecf2b5ed25064a4c949da97b5464aced5b4ac8962adc6258c6f256eb1bd6b6e99b0ae30746358e11a83a5c60ba218a171b1e688ce20c1d9c2038807324ee9287b511baa0171930ade300⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h3 : AlphaIrreducible10Modes.m930.check models[1]! input3=true := by
  apply ModeRow.check_shared (columns := Suffix21121.fits)
  all_goals decide +kernel

def input4 : Chunk := ⟨17,
      wordBlock 15 45 0x5ce9c541921748d3089695ad6b5c3b3b927b4949da97b5300aced7327044e149c62592b72a4e764d201ad2718130a9708cee8aa2354cec1538567344674c60ecc2b58d6b8807324e991d44d076b8c9744b1406712⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h4 : AlphaIrreducible10Modes.m930.check models[1]! input4=true := by
  apply ModeRow.check_shared (columns := Suffix21121.fits)
  all_goals decide +kernel

def input5 : Chunk := ⟨21,
      wordBlock 15 50 0x1c2f38a9a5e551d2a84552bc56b8c6b4aceb59d6c6ce91a44b5ad70ece225ed23dada4c949da97b5464aa375b4ab7b5912c55b8c4b256e549d225a46f4adeb49d6b6e206a22630274c17182e886688ce20e101c403992751354031406712⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h5 : AlphaIrreducible10Modes.m930.check models[1]! input5=true := by
  apply ModeRow.check_shared (columns := Suffix21121.fits)
  all_goals decide +kernel

def input6 : Chunk := ⟨22,
      wordBlock 15 46 0x1a42bda2b2076442e74e910d699ad65844b480695ad6b5c44bda4ada5646f044e149c95ba20348de95bd637ad25c40d0f17510ee8aa2354ceaa0773470ace74c60ecc2b58d6b8407100e99287b5440b8c9744b3896749⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h6 : AlphaIrreducible10Modes.m930.check models[1]! input6=true := by
  apply ModeRow.check_shared (columns := Suffix21121.fits)
  all_goals decide +kernel

def input7 : Chunk := ⟨24,
      wordBlock 15 41 0x3a5ea48d5183254b8897b5b419286952f6aa378c6f1ade880d225a56f58deb49d6b7744d8d63885732ae981d445074a1e5446aa81e11ac606c1d9856b8407324e99283b511ba9935403056e364⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h7 : AlphaIrreducible10Modes.m930.check models[1]! input7=true := by
  apply ModeRow.check_shared (columns := Suffix21121.fits)
  all_goals decide +kernel

def input8 : Chunk := ⟨0,
      wordBlock 15 60 0xb8d982d7095e374ce645014a8015ad2c6c5c48bc917b234366c6cd919ba44c9c99d93a4a81b5080a56d616ac645ad8c1d9856b1ad636ae101c4038907324e931d323a89846d0a0250dca89959330b664ad076a1bd446ea2054c9aa017192e895d22c15b856f0b5e280c6018d93344e712 ++
      wordBlock 15 60 0x7b48f6b601b40ad81bd03da14842de885b1202244c4ad89932a46602ccdaa09d49da97b5320ada55bdac6958dab237736b04ae123c5218db3244e4adca9395a73916769d121a46f4adeb1bd693ad6ca84160e2e64688cdc6260e4ea2a14160aac6c7334ea6615042c69447305667154e9 ++
      wordBlock 15 14 0xc0d9992340681d90b5a23646c898195b233b46912d2b5c243bb4⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h8 : AlphaIrreducible10Modes.m936.check models[1]! input8=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input9 : Chunk := ⟨0,
      wordBlock 15 60 0x2c6c5c48b8d179234566c6cdd21bac4c3c99d93a4a7595080a1814adac2d586ab19163a2d64608cc1d9856b1ad7080e181cc939a27552ee91dd64280859d0bda544caa9959330b6656d046a1ed440e88dd440a9935346a805510b8c9734ae796085c207856f144634cc6c99a273896759 ++
      wordBlock 15 58 0xcd1202d42b689911a626194c34b1c9acab8627346eeae042c0f6899313465164aab986530d267a52cea5ed5456c8ddc75b9e98d3b256e71ecebda44b48de963d693ad6ca1a9b034c8ca0ad6a631957110e9d210f4ad1990b433aa305d1ac6219aa4a1695002a205654ad6961e⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h9 : AlphaIrreducible10Modes.m946.check models[1]! input9=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input10 : Chunk := ⟨0,
      wordBlock 15 60 0xa8c1746b0b1e6a92a005440aca95ad2c3c58d8b8d179234566c6cdd6261e4cec9d65430295b52c6b0b563a2d6460ecc6b5c3038807324e689d44baa97748eeb214442ce85ed2aa6564cc3599e543da88dd4c9a9a35402a885c74b9e5744b056e15bc5118c031a66364ce259c6b3a4e759 ++
      wordBlock 15 58 0x2a3262adc62464416b1caceba219c435b1b9aaa0cd53c7089910322366400c8d9992334480b5023207642b6890113b234c46c8c9d9a4034896b2ad6b5ed6c01b810b02b607b4480895b1326268d264a59d4bda98056f6b23792b74806912d2c7ad6ca1ab1957110e9d2642d0ce⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h10 : AlphaIrreducible10Modes.m948.check models[1]! input10=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input11 : Chunk := ⟨0,
      wordBlock 15 60 0x2c6c5c48b8d1a2b36366e90dd6261e4e929d6540da84050c0a58d616ac3558c8b1d18233076615ac6b5c2038807324e689d44baa97748eeb211b4280859d0bda544caa9985b30d66694cf2a08d41da87b5103a2375102a64d4d1aa2171d2e695cf2c15b856f140634cc6c99a2738d6759 ++
      wordBlock 15 53 0x11ad334480b503b215b44808d3193b3489695ad655ad6bcad7b48f6b600dc036810b02b607b44808993134693252f6aced5b4ac8de4add225a46f4adeb1b2f4499196a631957110e9d210f4ad1990b433aa305d1ac2c78c43354942d2a005440aca95ad⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h11 : AlphaIrreducible10Modes.m954.check models[1]! input11=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input12 : Chunk := ⟨0,
      wordBlock 15 60 0x4e26a41148a424184c33198a4315ae320c6644cca9a8e448a8d891b1a74d520aa576121c2f38999133a669911e2d1c5b38bcb1acc36386e8503aa2744d9c9d295b1ad155acab656055ca6395972d8e6554cd49b2a5408dd2a74b50890a0666b1b1a4ce92b3a65495a92f22a5696b142f4 ++
      wordBlock 15 6 0xc41a306888a5208a451a8d⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h12 : AlphaIrreducible10Modes.m1061.check models[1]! input12=true := by
  apply ModeRow.check_shared (columns := Suffix22111.fits)
  all_goals decide +kernel

def input13 : Chunk := ⟨1,
      wordBlock 15 60 0x4e9aa4794aead10848709ca26644ce97453182669911e290a5220b4716ce2f2c6640d461b4c3b4489d11b026ce5084a40d48829905a2ab596123426085090e82242ca639597318a6554cd49b4456a8b89a67352b8b19a546ccd62a065418bc81b1e37406e8933a27484e990bd25664cac ++
      wordBlock 15 9 0x199646cb3198a4714ac351c6b393882715⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h13 : AlphaIrreducible10Modes.m1061.check models[1]! input13=true := by
  apply ModeRow.check_shared (columns := Suffix22111.fits)
  all_goals decide +kernel

def input14 : Chunk := ⟨3,
      wordBlock 15 60 0x33226e990aca15a46c4a4462664aca290a5220a8095a82f2c6640d461b1c36986e84ed620754ce29c453a527915084a6415a62b595b5909821d044888de5318a6554cd49ac536566d115aa374aa572140c2f12b585e40bca9b1a4e98a565630428585e52a3a66895a92e22a56a17a4cac ++
      wordBlock 15 12 0x460911062232902888a8d854822914848331988d495ae⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h14 : AlphaIrreducible10Modes.m1061.check models[1]! input14=true := by
  apply ModeRow.check_shared (columns := Suffix22111.fits)
  all_goals decide +kernel

def input15 : Chunk := ⟨7,
      wordBlock 15 60 0x2b5c6654dd32232446a8d8d38aa91552bb0bce215c4ce23565214bcb181a32346d30dd0a0354da29e4568aad655b5903d6565cba399a936566d14dac2b545e4cdd2a6334e96a5716b342f1943b2b3666b142b2a0656b0b8a9a1a374498d54aca95e846508d656716323746a06a17a4cd5 ++
      wordBlock 15 3 0x6a362651483⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h15 : AlphaIrreducible10Modes.m1061.check models[1]! input15=true := by
  apply ModeRow.check_shared (columns := Suffix22111.fits)
  all_goals decide +kernel

def input16 : Chunk := ⟨8,
      wordBlock 15 60 0x88551328c0f1a8e4e9aa4154aec2f389991338a14148529105b38c0d1a8c369885791b026ce5030a34148829585acab6b200f423089912b2e5d1cc2a28545e4cd8ea74b585cb59a6174cd62b5656b0b8a9a1e4e909d3140f2d6384650a1650f4a8899a05414dd1a6324e9ca06a17a4cac ++
      wordBlock 15 1 0x1a8d⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h16 : AlphaIrreducible10Modes.m1061.check models[1]! input16=true := by
  apply ModeRow.check_shared (columns := Suffix22111.fits)
  all_goals decide +kernel

def input17 : Chunk := ⟨9,
      wordBlock 15 60 0x351a6644cca9ba64da09d35482a95d85e710ae2671428290a5220a64179635186c70da6202b46c098c536728d05220b3556cac0f585090bc21b04429890b132236746d12c666e95319a95c5acd0bc666b142b2e205c553a6295952bcb0a5615cace985330ae6684cd12b5268653a74a19 ++
      wordBlock 15 1 0x4428⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h17 : AlphaIrreducible10Modes.m1061.check models[1]! input17=true := by
  apply ModeRow.check_shared (columns := Suffix22111.fits)
  all_goals decide +kernel

def input18 : Chunk := ⟨10,
      wordBlock 15 60 0x89946078cc8999544649d354aec0a9899d2d88a14148829905bc8bcb181a35186c70da61ba142bc9b39388a74a5030a3415a62c2a59aab59600f40f585090bc226446f2985450a8dd2a95c585cb59a178cacd985d3358bcaa74c52b308ca17aca1e951132a66684cd12b529d3940d4cd5 ++
      wordBlock 15 3 0x110a11b0a904⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h18 : AlphaIrreducible10Modes.m1061.check models[1]! input18=true := by
  apply ModeRow.check_shared (columns := Suffix22111.fits)
  all_goals decide +kernel

def input19 : Chunk := ⟨11,
      wordBlock 15 60 0x88546655119223546c48d8d38aa90552bb03ca215c4ce28505214a4414c830346469318a74a51a0b4556b2ad9581570bc2214c4c898553688a8115aa2c665e4cd8e9ba54e96b0ba178ca1d959b3358ad59a1e374498d540ca81e846508d6141ca1e95912b3a615ccd099a26864dd1a81a⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h19 : AlphaIrreducible10Modes.m1061.check models[1]! input19=true := by
  apply ModeRow.check_shared (columns := Suffix22111.fits)
  all_goals decide +kernel

def input20 : Chunk := ⟨12,
      wordBlock 15 60 0x351666511b0a904522856b8c0c9a88374d10ae26644ce8de85220a64174e2f2c6b30d8e202b4c629b45388a74a51a0b6b2015c2848853122226446ce959733526b115022c665e4d319a74b52b908c6140ccd62b586c693a6295e5852b58e5644ace985330aca149ba34e9ca56a17a4acc ++
      wordBlock 15 2 0xc421993⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h20 : AlphaIrreducible10Modes.m1061.check models[1]! input20=true := by
  apply ModeRow.check_shared (columns := Suffix22111.fits)
  all_goals decide +kernel

def input21 : Chunk := ⟨13,
      wordBlock 15 60 0x899466550ad295d81e50bce215948529106068d461b1c369880ad01aa3604e22a40d488295859aab596015c0f586c112a6565cc2a9ac456a8b199793343a6c74dd2a6334e96a57250ecacd2856540cb88171534346e8931aa9595ac0b58e1194235943530acb1917114c64a06a5464cd5 ++
      wordBlock 15 5 0x1993899a5209369c42a⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h21 : AlphaIrreducible10Modes.m1061.check models[1]! input21=true := by
  apply ModeRow.check_shared (columns := Suffix22111.fits)
  all_goals decide +kernel

def input22 : Chunk := ⟨21,
      wordBlock 15 60 0x351a56b8c0c981e46c49c55482a906522aa576119c36388572d3881a94852f2c687103aa2344c62ad8d6b2c0ab848d10a6242cba399553588a8116332f266874d8ea6334e96b0b96334231943b2a3661715032a0c56b0b1a16354c6aa0794acac2b846b30a66159ba34e9cb0b16b14234 ++
      wordBlock 15 6 0xc414441332711166329994⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h22 : AlphaIrreducible10Modes.m1061.check models[1]! input22=true := by
  apply ModeRow.check_shared (columns := Suffix22111.fits)
  all_goals decide +kernel

def input23 : Chunk := ⟨22,
      wordBlock 15 60 0x4f20a5756d1c245885710b0a42948830346640d4623605206a4414ac29905698b65601ac23084c10a121b0448589112e8e6d115022b545e4cdd2a6335088a5716174a1d951b30b8a1595032a0c58d0b1a97102e2a5e40d0d1b1e374098d131aa6754e909d3140f423594352a2211a4c2c ++
      wordBlock 15 4 0x885111166329995⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h23 : AlphaIrreducible10Modes.m1061.check models[1]! input23=true := by
  apply ModeRow.check_shared (columns := Suffix22111.fits)
  all_goals decide +kernel

def input24 : Chunk := ⟨23,
      wordBlock 15 60 0x332aa4161b1c42b98c7358ca4294882e9c66411b0291052b100d6118424684c10a121b04429890b2d8e6ca9633343a6c74dd2a74b52b8b0b96b34a8d985c50acad616352e205e54d0f1ba04c6898d533aa7484e98a079422a84652b2b0a5615ac60846b2a226149429343308d250ccc2c ++
      wordBlock 15 1 0x4c65⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h24 : AlphaIrreducible10Modes.m1061.check models[1]! input24=true := by
  apply ModeRow.check_shared (columns := Suffix22111.fits)
  all_goals decide +kernel

def input25 : Chunk := ⟨24,
      wordBlock 15 60 0x295856b8c0f2232520ca576614111e2a0256a0c0d199035189c453a528185220a6415a62d65806b08c21234284874110a6254cc2a99553588a8115aa52b8b0b96334c2e2a0c58d4b881790343c6e80dd126354cea9d3140ca84652bcb0a611aca1a943d30a4a1496322e226c653192d62 ++
      wordBlock 15 7 0x111062234445290509062154c66⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h25 : AlphaIrreducible10Modes.m1061.check models[1]! input25=true := by
  apply ModeRow.check_shared (columns := Suffix22111.fits)
  all_goals decide +kernel

def input26 : Chunk := ⟨25,
      wordBlock 15 60 0x888310ba130c42a303c9c553a6a95d84c710ae5304b6298c1318ca4295a833208d81318a9035220a5614c82d155acb00ae1184b5999553588ad516332e2698cd3a5ac2e951b30b8a8195062e205c54bc81a1a343c6c78dd01ba24e90a079631c23285070a1650f4c29985650a53194a19⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h26 : AlphaIrreducible10Modes.m1061.check models[1]! input26=true := by
  apply ModeRow.check_shared (columns := Suffix22111.fits)
  all_goals decide +kernel

def input27 : Chunk := ⟨26,
      wordBlock 15 60 0x8051090613095ae303260790aca3635223098e3464b6098c650a0bcb191a34386d3111a23604c629c453a5290352b108c2130428486c110a6254ca6396c732aa6b116332f269d2d6174281985c540cad595ac363498d13a4274c503ca565614ca1e28525c44d0c9ba35086b58a11a4c2c ++
      wordBlock 15 5 0x44413109110ccc99994⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h27 : AlphaIrreducible10Modes.m1061.check models[1]! input27=true := by
  apply ModeRow.check_shared (columns := Suffix22111.fits)
  all_goals decide +kernel

def input28 : Chunk := ⟨27,
      wordBlock 15 60 0x805052acccaa36252bb09162161485291052a4ad4191a33206870d46203540ea89d11b0274a5206a4415acab6358cab596055c23084c1122250e4b6399553588b899a1d374aa1114ae42812858540cb1a16352f206c68dd026344c6a9d213a629595ac108d4a8297113632a56a11a4c2c ++
      wordBlock 15 4 0x848910a2222cc65⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h28 : AlphaIrreducible10Modes.m1061.check models[1]! input28=true := by
  apply ModeRow.check_shared (columns := Suffix22111.fits)
  all_goals decide +kernel

def input29 : Chunk := ⟨49,
      wordBlock 15 58 0x1ed75713d6bbad95ec8d6ccd6c4c1cdcad3a8ba23b56a6b67591ab8cb74530576274c5e98c13254e505ce2d9d2b5b1b844751aee96a815c66b9ad8a07389e74b60e8c6a5c22b846710ce645ccaba8ea1e9446aa2354cca99d540ee31e11ac5078a171b1636360eae20e88f60ab⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h29 : AlphaIrreducible10Modes.m1061.check models[1]! input29=true := by
  apply ModeRow.check_shared (columns := Suffix22111.fits)
  all_goals decide +kernel

theorem span930 : AlphaIrreducible10Modes.m930.Ranked models[1]! AlphaPrefixes.p31 4 12 :=
  ((((ModeRow.Ranked.leaf (j:=4) (ids:=AlphaPrefixes.p31) input0 (by decide +kernel) h0).append (ModeRow.Ranked.leaf (j:=5) (ids:=AlphaPrefixes.p31) input1 (by decide +kernel) h1)).append ((ModeRow.Ranked.leaf (j:=6) (ids:=AlphaPrefixes.p31) input2 (by decide +kernel) h2).append (ModeRow.Ranked.leaf (j:=7) (ids:=AlphaPrefixes.p31) input3 (by decide +kernel) h3))).append (((ModeRow.Ranked.leaf (j:=8) (ids:=AlphaPrefixes.p31) input4 (by decide +kernel) h4).append (ModeRow.Ranked.leaf (j:=9) (ids:=AlphaPrefixes.p31) input5 (by decide +kernel) h5)).append ((ModeRow.Ranked.leaf (j:=10) (ids:=AlphaPrefixes.p31) input6 (by decide +kernel) h6).append (ModeRow.Ranked.leaf (j:=11) (ids:=AlphaPrefixes.p31) input7 (by decide +kernel) h7))))

theorem span936 : AlphaIrreducible10Modes.m936.Ranked models[1]! AlphaPrefixes.p0 0 1 :=
  (ModeRow.Ranked.leaf (j:=0) (ids:=AlphaPrefixes.p0) input8 (by decide +kernel) h8)

theorem span946 : AlphaIrreducible10Modes.m946.Ranked models[1]! AlphaPrefixes.p0 0 1 :=
  (ModeRow.Ranked.leaf (j:=0) (ids:=AlphaPrefixes.p0) input9 (by decide +kernel) h9)

theorem span948 : AlphaIrreducible10Modes.m948.Ranked models[1]! AlphaPrefixes.p0 0 1 :=
  (ModeRow.Ranked.leaf (j:=0) (ids:=AlphaPrefixes.p0) input10 (by decide +kernel) h10)

theorem span954 : AlphaIrreducible10Modes.m954.Ranked models[1]! AlphaPrefixes.p0 0 1 :=
  (ModeRow.Ranked.leaf (j:=0) (ids:=AlphaPrefixes.p0) input11 (by decide +kernel) h11)

theorem span1061 : AlphaIrreducible10Modes.m1061.Ranked models[1]! AlphaPrefixes.p32 0 18 :=
  (((((ModeRow.Ranked.leaf (j:=0) (ids:=AlphaPrefixes.p32) input12 (by decide +kernel) h12).append (ModeRow.Ranked.leaf (j:=1) (ids:=AlphaPrefixes.p32) input13 (by decide +kernel) h13)).append ((ModeRow.Ranked.leaf (j:=2) (ids:=AlphaPrefixes.p32) input14 (by decide +kernel) h14).append (ModeRow.Ranked.leaf (j:=3) (ids:=AlphaPrefixes.p32) input15 (by decide +kernel) h15))).append (((ModeRow.Ranked.leaf (j:=4) (ids:=AlphaPrefixes.p32) input16 (by decide +kernel) h16).append (ModeRow.Ranked.leaf (j:=5) (ids:=AlphaPrefixes.p32) input17 (by decide +kernel) h17)).append ((ModeRow.Ranked.leaf (j:=6) (ids:=AlphaPrefixes.p32) input18 (by decide +kernel) h18).append ((ModeRow.Ranked.leaf (j:=7) (ids:=AlphaPrefixes.p32) input19 (by decide +kernel) h19).append (ModeRow.Ranked.leaf (j:=8) (ids:=AlphaPrefixes.p32) input20 (by decide +kernel) h20))))).append ((((ModeRow.Ranked.leaf (j:=9) (ids:=AlphaPrefixes.p32) input21 (by decide +kernel) h21).append (ModeRow.Ranked.leaf (j:=10) (ids:=AlphaPrefixes.p32) input22 (by decide +kernel) h22)).append ((ModeRow.Ranked.leaf (j:=11) (ids:=AlphaPrefixes.p32) input23 (by decide +kernel) h23).append (ModeRow.Ranked.leaf (j:=12) (ids:=AlphaPrefixes.p32) input24 (by decide +kernel) h24))).append (((ModeRow.Ranked.leaf (j:=13) (ids:=AlphaPrefixes.p32) input25 (by decide +kernel) h25).append (ModeRow.Ranked.leaf (j:=14) (ids:=AlphaPrefixes.p32) input26 (by decide +kernel) h26)).append ((ModeRow.Ranked.leaf (j:=15) (ids:=AlphaPrefixes.p32) input27 (by decide +kernel) h27).append ((ModeRow.Ranked.leaf (j:=16) (ids:=AlphaPrefixes.p32) input28 (by decide +kernel) h28).append (ModeRow.Ranked.leaf (j:=17) (ids:=AlphaPrefixes.p32) input29 (by decide +kernel) h29))))))


end Seven.GateBits.AlphaIrreducible10Rows1
