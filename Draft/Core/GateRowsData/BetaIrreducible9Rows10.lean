module

public import Draft.Core.GateRowsData.Suffix311111
public import Draft.Core.GateRankedSpan
public import Draft.Core.GateRowsData.BetaIrreducible9Modes
public import Draft.Core.GateRowsData.BetaPrefixLists

@[expose] public section

/-! # Scalar-representative centre-word blocks -/

namespace Seven.GateBits.BetaIrreducible9Rows10

def input0 : Chunk := ⟨120,
      wordBlock 18 60 0x6440191806d701d94076b024c90952425ad09bc429180ad842d611122044a81132444ce11b2a101e840ba14a885b5a1a1b86a621b5c880762035883c6263589bc62a1b8aa222a988aa822aa18b2862ca9910ae46f292b27102ec52a316d6c5c4b1754c64631b18c8077209dc82b72635c9a372749c9dc72918d1223454bd1a3747491152e4a88 ++
      wordBlock 18 60 0xc98372858d0274146e054001792076481daa0940025850ad902ba40b5902da4113a445031142c452b1244c4953133484d928520216f6869821aa086e921d92876aa248d8ae922c64900b64035902b640f191326463693347106ec595b16f6c644f2674c99db274cca2032b64d00db4635d18db4676d1dc74880d240f4913d256c14a8053b815ad ++
      wordBlock 18 6 0x6e882508121404cd186e8b1a60⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h0 : BetaIrreducible9Modes.m3252.check models[3]! input0=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input1 : Chunk := ⟨121,
      wordBlock 18 60 0xb5842da5109c0495b12b284daa848da128084bda1b5c870ae1cad880762035888da226088a0222f689bc62a998aa862ac98b0962cad900ae403390ac2468892a264ac9932b64cd2c446f1300c5b5b1754c807720adc89c322a0c8ac32300c8cc32688c9d272771d00cf40add04ab415bd09c34300d1c4347490635842f292b2a4c2bc5c434688 ++
      wordBlock 18 60 0x1344c4d2b846aa1ba2c43ab122604c0013a2073481d9208c002ba40b6b443001244c495312d244d928489a126684b9a161686e721ba4873aa20ad89a222ba48b59241aa92e2a4c13933471266c4a83181ec644f191bc98db274cca0772885cad934636d1dc7491b04bd8191806648199506d701d94076b02260089c022f60a460299d0ad642b61 ++
      wordBlock 18 3 0x1ba20744c4cd1⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h1 : BetaIrreducible9Modes.m3252.check models[3]! input1=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input2 : Chunk := ⟨122,
      wordBlock 18 60 0x634819920665422f608d8c236408e9024c90952429180a6742b610b6944373112a044c91256e102e848da12f686a621b5c870ae201d880d622f68a9822a988aa862ac98b0962c2d900ae42f692b264cadc407b111ac4d9314a8c6443201dc80d7209dc82b72363c8d932918ca5672b61d02b740f2d04cf4173d08cf454b1152e1a1e908ce4a88 ++
      wordBlock 18 56 0x744c2508c48981468073481d92076541daa0922025000ae902dad10ccc450311420450b1244c4cd2133aa12668689a1a6686a821ae686e921d928920224888ae9241aa9304f1236c499b1528c6203191bc88cf2236c89932274c89db2480c9223281dca217289dca4034236d09db4902d244f491b04bd8136404e9014a8⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h2 : BetaIrreducible9Modes.m3252.check models[3]! input2=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input3 : Chunk := ⟨123,
      wordBlock 18 60 0x10bd84373112a045ad12b284b4b840ba128084bda1b5c870b61cd287652222588982228088bda23a589bc62a1b8aa662c258b296423690ac246f292a264ac9c40bb1280c4c0314a8c5c4b1754c85732235c89832285c8a832330c8d8f2364c9d274133d05cf4233d09c342b0d0c0f4333d12a346cad1c4b4749056b023a58687a1ca8908ce4ca8 ++
      wordBlock 18 52 0x135441ba209420274c133444d108ae731226054a016d205e481d10076481daa09400254c0ad702ba4114004508114a0474912b244cd2133aa11ac84a821a2686e921c6090a164b8a933471266c5b4b2225c88cf248dc99d3274c04bd81364052a0179407650227008bd82364096b42b590ad842d61⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h3 : BetaIrreducible9Modes.m3252.check models[3]! input3=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input4 : Chunk := ⟨124,
      wordBlock 18 60 0x96b426f10a56c299d109c044a8113244549116b448d21256e101e840ba1280850ba16d687652201d883c6222588982227088a0223a5898d62c258b0b62c608b282402b900ce4235909c2428090ac24cadc407b102ec446b115bc4a031364c52a316d6c80772235c8c032364c9a372771d00af4033d03cb4133d056f4270d1a374749056b023a5 ++
      wordBlock 18 60 0x89dc7260d051b81d1007648237409304250009530258d10cc044e9114004508114a049131334a126084a8213a485bda1cea876aa20ad8923640a9906aa424090a16468991a3646f191bda4c13c498316f6c644b1913c646f281dca46f4635d18db4771d240f4912d244f491a04d9014a8053b816d60656c1992066541d9408980227008d9024c9 ++
      wordBlock 18 1 0x2508⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h4 : BetaIrreducible9Modes.m3252.check models[3]! input4=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input5 : Chunk := ⟨125,
      wordBlock 18 60 0x89c022f608d9023a4093242549096b4291810dcc44c9113384549116b446ca126484b4b840ba128084bda142e85b5a201d888da227088a0222f6898d62a1e900ae427090a0242b091a23102ec446f1280c4d9316d6c6463201dc8c032363c8d932635c9a372749c9dc72918d02b7411bd05cf4233d0c0b4332d1c434b4b10bca1a1e908cf1710 ++
      wordBlock 18 49 0x130384e13122604998130004e88146e053182300092b424c10ae90430210c0c4333112a444ad1163449108489a12a08689a1a6686e92209d882b6248d892b6268d8a9922b5c8ae9240ad912a6468d91b264a0ec43bb1266c607b223304bd813a4053b815ad06460199206d702260⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h5 : BetaIrreducible9Modes.m3252.check models[3]! input5=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input6 : Chunk := ⟨140,
      wordBlock 18 60 0xd1bdb4913d2c2c96d625e549ba428074a42d296b4a81d2a86cab1b2ae90ada5300ccc5ad318d4ca0b32c2ccb4b336a9102e44571167645b59181d4656d267649d252c254b6954033518d947495256f101ec40bb10adc446b111bc5b5b2035c83c7211bc85732364c9a27268dd02a740add04ab4133d05cf4689d1a374749250b89a1e298d5281d ++
      wordBlock 18 60 0xc489b205cc817899122644c9a26276489daa29a24a78d2ad90ab9c2b094adad31a24c68d31b24c6f132408c9033244d12464499112664654d1992466551cd2474491d1348991226648d91260d4a6752b5c4ad914076505cd437351b2546f1526494d125354f105ec41bb10eec44ab1656c644b1913c81d32266c89db2485c99db289dd03ab40f1 ++
      wordBlock 18 4 0x3204ccc1352609499a⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h6 : BetaIrreducible9Modes.m3252.check models[3]! input6=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input7 : Chunk := ⟨141,
      wordBlock 18 60 0x2ac6caba42b694c033312a0c508314a0c5ad31a20c6f231c28c71031cc8c78a3282d102e45b59184046141185e464611c60474411d644898126364a07929184b0952da5500cd46ca51bc9484052d2f102ec446f14a8c5b5b211bc856f2270c8a972364c99c32688ca4634173d0ac344a8d19c34708d1c434712d2d2c9a1e460792670519c31710 ++
      wordBlock 18 47 0x143435266b1226c81709992268989ca829634a6882ad90ab9c32440cca8336b5126444999136446649215c48d8d23a54a1192b5c505cd4373526494c50c41bb10eec499b1480c85d32485c92372676c9bdb44ad252a096d625e489ba427650a63629cc0a9182a86caa1e⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h7 : BetaIrreducible9Modes.m3252.check models[3]! input7=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

theorem span3252 : BetaIrreducible9Modes.m3252.Ranked models[3]! BetaPrefixes.p331 48 56 :=
  ((((ModeRow.Ranked.leaf (j:=48) (ids:=BetaPrefixes.p331) input0 (by decide +kernel) h0).append (ModeRow.Ranked.leaf (j:=49) (ids:=BetaPrefixes.p331) input1 (by decide +kernel) h1)).append ((ModeRow.Ranked.leaf (j:=50) (ids:=BetaPrefixes.p331) input2 (by decide +kernel) h2).append (ModeRow.Ranked.leaf (j:=51) (ids:=BetaPrefixes.p331) input3 (by decide +kernel) h3))).append (((ModeRow.Ranked.leaf (j:=52) (ids:=BetaPrefixes.p331) input4 (by decide +kernel) h4).append (ModeRow.Ranked.leaf (j:=53) (ids:=BetaPrefixes.p331) input5 (by decide +kernel) h5)).append ((ModeRow.Ranked.leaf (j:=54) (ids:=BetaPrefixes.p331) input6 (by decide +kernel) h6).append (ModeRow.Ranked.leaf (j:=55) (ids:=BetaPrefixes.p331) input7 (by decide +kernel) h7))))


end Seven.GateBits.BetaIrreducible9Rows10
