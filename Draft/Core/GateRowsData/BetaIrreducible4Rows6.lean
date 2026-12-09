module

public import Draft.Core.GateRowsData.Suffix32111
public import Draft.Core.GateRankedSpan
public import Draft.Core.GateRowsData.BetaIrreducible4Modes
public import Draft.Core.GateRowsData.BetaPrefixLists

@[expose] public section

/-! # Scalar-representative centre-word blocks -/

namespace Seven.GateBits.BetaIrreducible4Rows6

def input0 : Chunk := ⟨27,
      wordBlock 18 58 0x459992c0d64199a0256a22119104b5914771530b5902e641d9a01d6a971aa646aa25ab61705cdc850a744aa01dab192c033b1222c4c9b13a6cd1246181265e534c99860728ae90c6ab2d6c103b1142c510458b92c1d5202d482b662a19a546a1c1c870722229056a9162a530461611c546417a90eeb04cd161e49d6528604b0d6cd32⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h0 : BetaIrreducible4Modes.m1116.check models[3]! input0=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input1 : Chunk := ⟨42,
      wordBlock 18 60 0x8b2364a1392dce9016a419a9460a819aad9d052a0199208d902918113261b5c872b61cea889822b59909c24ac9a71929ceaa76529daca8076ac64b122015950a1802963868ae2288ab2d6c51004d70139404e70259d1232848ea123c849738485a121e84aa22ab18b07642a89332a9458a54629c5ca9162a470a93c6905ea54a2c12b90a224a2b ++
      wordBlock 18 5 0x2a08dab236c013049984913⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h1 : BetaIrreducible4Modes.m1116.check models[3]! input1=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input2 : Chunk := ⟨43,
      wordBlock 18 60 0x66a8235c09160457192dceac5c051a0233008e90427010cc0498284a8212f68734a223688a022b598b2b6427090bda4cad9334a90f6a744a9daca817aa0f6ab696c03305140286086eb24aa9a411ac103b114012d604d7013ac096944973126aa12a884b5a2af18b0764a33a435a9c5ca9162a46088a822aa18b296905ea41ba9468a51429510 ++
      wordBlock 18 5 0x24ad1121404913ab6b444d1⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h2 : BetaIrreducible4Modes.m1116.check models[3]! input2=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input3 : Chunk := ⟨44,
      wordBlock 18 60 0xa5182ac9db12c2c4f104e90146808e90291811222128084a8212f686d721cad873aa226088bda42f692d2e911ba54029ceaa76b2a09da9402a508ab192c02bb00cec11bb132428a010c221a6c90b3a9046ab2d6c10304eb025590969448ca123c8494b126aa129888a622af18b2764a33a9182ccca8aa662aa19282e90eea51a22c3590a224cf2 ++
      wordBlock 18 8 0x876aaa40d0668819aa08d70249d122c24af1⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h3 : BetaIrreducible4Modes.m1116.check models[3]! input3=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input4 : Chunk := ⟨45,
      wordBlock 18 60 0x6688238c8b0364af1a711014a80664822e608cc0236408e90258d10cc044a81254e12c6873aa1d54889c22cad8b696427092d2e4cd2a52a29d12a7652a133a9326a4e9ab696c033b1222c4a8056542963868ae2288a411aacb5b040ec45004bb8139409696122e84b5a4a3388ac242b09282e90eeb04ce2c358b2d64288928ae4cf2a5142ccf2 ++
      wordBlock 18 6 0x1244e2ba48b592a40da9236acad⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h4 : BetaIrreducible4Modes.m1116.check models[3]! input4=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input5 : Chunk := ⟨46,
      wordBlock 18 60 0x8e7024700a1c048708b2162c8d92bc6a41dab67415ad0a2602918109c043301152445ad86d721cd288a0222f692a264b4ba40ba9440a734a9d2aa76b2a09da83daa508b046eccd205140430888a2290c6ab1d2c45004b58139c0967448f21252e1216848ba129888a622af18b0762c9da415aa530b042ec12bb04ce4288928ae4cf2a51429510 ++
      wordBlock 18 8 0xb004e1daa92d6c230808d3013280567419aa⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h5 : BetaIrreducible4Modes.m1116.check models[3]! input5=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input6 : Chunk := ⟨47,
      wordBlock 18 60 0xa5182ac9db033acd1a04b98191808e90258d0a46049431254c495b8489a123686d721cd2875521d948898222e68ab2642809286e4b4ba734aa01da81daa09da846eada5b00cec076b046ec4c9b334815950a180430888a229c74b040c12d604d70256184a6222988b0764a339332a90d6a51629518a7172a458a9182a470b11c2ccca8b0d64288 ++
      wordBlock 18 12 0x8764a4b5b0668ac4d1052602470092742870111c24b73a419a90e6⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h6 : BetaIrreducible4Modes.m1116.check models[3]! input6=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input7 : Chunk := ⟨48,
      wordBlock 18 60 0xa9076c0ceb044c14a806348195308b9823a4096b429181152445ad1254c499a84a021cd28755222808ab262c2d8b2b6428092b264cada407a911ba51029c64a734a9d2aa76b2a440ab192aca5ab696c11bb1102c4c9b344828608aaa6904604e7013ac0967425a51252e12168487a12a88b0764ccaa435aa460a946222a08aa86906eb04ae4a2b ++
      wordBlock 18 14 0x11676c0131244eadad08d30455111656a185b134419aa08e72221e9284e9460⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h7 : BetaIrreducible4Modes.m1116.check models[3]! input7=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input8 : Chunk := ⟨49,
      wordBlock 18 60 0x92bc6a066ab274146808e902918109c043301152612a084bda1b5c8734a2260889c222808aa262cad92a264cada744a9daca83daa508ab192ada5b046ec440b334814500a280430886eb2ac74b040ec45004b58135c04eb024f10956448f21252c49aa84b5a22988abc62c9da5462a460b042e2a99a41ba9468a7152c13390a224cf2a51429510 ++
      wordBlock 18 6 0x66a8235c092744868121c24268⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h8 : BetaIrreducible4Modes.m1116.check models[3]! input8=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input9 : Chunk := ⟨50,
      wordBlock 18 60 0x8b0362c8d92bc6ac9d052a018d208e90258d0a460495386d721cad873aa1d5488a0222f68b69642f692d2e90f6a446e94a8a54029ceaa7652a11bb00aec033b046ec4c905654296310c221a2b88a2242ce932d6acb5b040c135c093c425a5123a848f284a6212a884b5a22988aac62c9d928ce90d6b332a22b090ac24a0ba43ba2c3590a224a2b ++
      wordBlock 18 8 0x8764a9ce2a903419a208e32c4d1092761c9d⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h9 : BetaIrreducible4Modes.m1116.check models[3]! input9=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input10 : Chunk := ⟨51,
      wordBlock 18 60 0x91c02870121c24a1392bc6a41d04b9815ad08e90258d0a460427010cc04549116b4495384b9a12f68734a1d5488bda2ac98b6964270a40ba912ba51029cd2a74aa9daca83daa133a9306ada5b046ec4c9051402963a411aac74b040ec51004e7013ac0967448ca1252c49aa8485a122e8b0764ccaa435a9518a94622ae1b04ae4a2b933ca9450 ++
      wordBlock 18 11 0x2c0131244e1daa88e922b648ae922d6406388234c066a8239c⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h10 : BetaIrreducible4Modes.m1116.check models[3]! input10=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input11 : Chunk := ⟨52,
      wordBlock 18 60 0xb044c1364056b419920a4604549116b449921266a122684a021b5c889822a1b8aa262b61909c24a8992d2e4daaa40ba9c64a74aa9d94a8076a076a9402a508b00aec033b046c286010c221a2b88a224c35ab1d2c103b1440139404eb0257109674494b125ce12168487a22988b0762c9d928ce9458a9182a470b042ecd0a8b096c52890a229510 ++
      wordBlock 18 12 0x499a4b5b06180230804ca024700a1c24b73a405a9066a5182ad9d⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h11 : BetaIrreducible4Modes.m1116.check models[3]! input11=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input12 : Chunk := ⟨53,
      wordBlock 18 60 0xab17014680664822e608e90258d096b42858109c045491254e12a086d721cad8734a1d54888da22808a86e428092d2e4cad9334a4daaa71929cd2a76b2a05ea81daada5b00cec440b1326ccd2b36a815950a1824aa9930d69046ab1d013ac095c425a5123284973126aa121e84aa22c1d928ce90d6a9162a460a91c222a08b096905ea41bac468 ++
      wordBlock 18 11 0x24ad1876aaadad08b38238cb134419aa08d724b73a439a9460⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h12 : BetaIrreducible4Modes.m1116.check models[3]! input12=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input13 : Chunk := ⟨54,
      wordBlock 18 60 0xb044ec4f1052a0199208e9029181132449921266a128084a821cad873aa22f68ab264ac9a71929d2aa8076a19dab696c02bb00cec44005654286088a224ae9a411aacb5b1440139404e7024f10967425a51232848ea8487a12a88b0764a339332aa460a9462ccca88a8222b08aa862ca5a41ba9468a54a29c6cb04aec4688b0d64288933caccf2 ++
      wordBlock 18 7 0x2c0131244c22ce122c24a1392bc69460⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h13 : BetaIrreducible4Modes.m1116.check models[3]! input13=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input14 : Chunk := ⟨55,
      wordBlock 18 60 0x1244eacad091622c8d92dce9066a819aac5c08cc0236410cc0495b8489a1cad873aa22608b2b642709334a94a8a71929ceaa744aa01da84cec033b132414500a1821a2b88a224ae9a431aacb5b040ec45004b58135c0956448ca123a848f2125ce121e84bba2ab18b0764a339332a9458a9162a4608b096905ea43ba2cb590a224a2ba51429510 ++
      wordBlock 18 3 0x2a08dab2344850⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h14 : BetaIrreducible4Modes.m1116.check models[3]! input14=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input15 : Chunk := ⟨98,
      wordBlock 18 59 0x1a08d6a2229066a51834113d0c4199926ae71ca0ba73aaa4c9ab096c4c9c4d931616c8d9346f2d1c4b477166182ac35ab2d6c510c587b165ec8a219b946aac5c87072221c9aaa7172a458a9182a4f1a9462cccac4aa31310c4d732761d0aa3472a641799a5c68675a858a43ba9528b04aecd2ac9ac7417366eb1a860a5442ccf2c9d674288⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h15 : BetaIrreducible4Modes.m1116.check models[3]! input15=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input16 : Chunk := ⟨99,
      wordBlock 18 60 0x72ccdcb73c8d73431068075aa5c6ad65aba472142ada5b344acdaac5b5b1712c80772364d02b74280d1bcb4712d1dc5986068615caa9a431aac35b1142c510c587b4103641599868662a19a546a1c1c870a9162a460a93c6a530b11c2c530c4aa326a1d0aa1905e641b9aaa1a41ba9468a71529c6cc8a834173d0cc19bac6a1829450a54432759 ++
      wordBlock 18 2 0xd1b471226⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h16 : BetaIrreducible4Modes.m1116.check models[3]! input16=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input17 : Chunk := ⟨101,
      wordBlock 18 60 0x6a221aa74a8696a5a5c5bbb208d66e91ab616ae91cb4ba73aa9d12ab696c4c9b13a710eec4c0316d6c82b72300c8d932749d00af46b1d1b2b4712d1d2590466aaa5ca2b72aa69046ab0d6c103b1142c510c8a2198a866951a1a56a1c1a8b06aac5c888722c2a530c4aa31310c4d519850a43bac133c8ac34133d0ac34732a51429510b33cb4288 ++
      wordBlock 18 7 0x2ac8da90b6a58db10b71636c8d31a18d⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h17 : BetaIrreducible4Modes.m1116.check models[3]! input17=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input18 : Chunk := ⟨105,
      wordBlock 18 55 0x1ab5ca76ab46f172d2eac64ab69716d6d1d25986066282c450b14432288c8c21905666951a1a56a1c1c8687222290d6a5462a460a93c6a518a94c2c10bb342b1298c4aa31310c4d7320a5c9a87414bd0aa1906e66261a09d6aa65aaa1a41ba9c6cb04cf209dd04cf473266eb1a8606a2829450a5442ccf2c9d674288⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h18 : BetaIrreducible4Modes.m1116.check models[3]! input18=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input19 : Chunk := ⟨106,
      wordBlock 18 60 0x68635a888a439aac9db13c7122ec4b5b16eed054d9880666499b5c66e91ab596ae91cb4ba52a29500a734a9ceaa7652a508ab696c4c9c456f16d6c82b72300c8d93402bd00cf40b5d1ac746f2d1d25ca2bab0d6acb5b040f2085c8a23471a662a1a1a56a2c1c888722c1c98aa435aa4e1a9462cd0ac4a6312a8c8c63410bd0aa1a0b56aa674288 ++
      wordBlock 18 6 0xc439b16e672d6e9ce2b10b599a2⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h19 : BetaIrreducible4Modes.m1116.check models[3]! input19=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input20 : Chunk := ⟨108,
      wordBlock 18 60 0xa419a9460c5ca9902e66649ab9c72669cb4ba40ba9d2aa9422cd12c4d932260c8d93477166181a085728aeac35ab1d2c510c597b171ac82172288c8c23414366e51c870722229458a9182c10bb11c2cd0ac4a631310c4c631328c9d87432864179a19d6a161aa99a54a2c12bb14a2cd2ac8277412bd05cf470a66eb1a860a54432699d0a234308 ++
      wordBlock 18 1 0x19066⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h20 : BetaIrreducible4Modes.m1116.check models[3]! input20=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input21 : Chunk := ⟨112,
      wordBlock 18 60 0xc599a2d64066aa2c0d8b2371016c5cab208dd02374113d0c4014a8054a01992113261226873aa4270c456f1616c80772035c82b72260c8d9346cad1bcb4712d1dc415100a1821a2b88a23161ec597b228804e5013ac093c4255909584259d1232848ea125ce12168487a12a88b07642a8928cf135cc9d862c259282f20b5c9ac7417390a224a2b ++
      wordBlock 18 3 0x31026c419b1626⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h21 : BetaIrreducible4Modes.m1116.check models[3]! input21=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input22 : Chunk := ⟨113,
      wordBlock 18 60 0xc444f166ec8963235cd0c4014680634825ad10cc0498284a821c548734a2a1b8b2b6427090a024a1b9334a4daac41bb10adc456f1300c5b5b1712c80772035c82b72300c8d9340add0a0346f2d1dc414500a18028a086eb24aa9930d7161ec597b208504b58135c0956425610969449738abc62c1d90aa24a33c829726a18b29722a0d04cf4732 ++
      wordBlock 18 12 0x92b471026c58984913876aa2ba41114044d1062a019aa091604571⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h22 : BetaIrreducible4Modes.m1116.check models[3]! input22=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input23 : Chunk := ⟨114,
      wordBlock 18 60 0x872762c0d8b237166e051a014a8056b41918096142918113a4450811526128084a821cad873aa1dac889822280c40bb10eec446f12a0c4c031344c80d7402bd00cf40b5d1ac428600a2821a6c932d7171ac8a23230804d7013ac093c425590969448ca1252c49aa84a622c9d928cf12a8c82962ca590ac24a0bc82762c3590a224a2bc9d674288 ++
      wordBlock 18 9 0x21da2c80361266876a818a00668819aa0946048b0⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h23 : BetaIrreducible4Modes.m1116.check models[3]! input23=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input24 : Chunk := ⟨115,
      wordBlock 18 60 0x114c21b948b037162ec823412e6052a018d20654c23a40963444c9113a445491254e12c6871521cad8734a1cea876522da5932b710adc43bb1300c5c4b2035c82b72689d00af46b1d1bcb47120514015100a58e1a2b88a232288d040c24f10969448ca123a848f2848ba4a33d052e22b08ab864a0bc8cc34133d0cc22c358b2d64288928af4288 ++
      wordBlock 18 9 0x3200d8738a2b648ae922d64c59d819a2c8d302530⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h24 : BetaIrreducible4Modes.m1116.check models[3]! input24=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input25 : Chunk := ⟨116,
      wordBlock 18 60 0x124ce1b948b2364af193237162e0634825410a26045081152449431256e1b5c8734a1d9488a022a89909c24a1b92a264b4bc40bb115bc4c031344c585b1656c5b5b201dc9d274689d1bcb4712d1d241450054421a2b88a232085c8c23414304e50259d126aa121e848ba22988abc62c1d8b2771328c8c63472ac8277412bd04cf4330d1cca4288 ++
      wordBlock 18 9 0x2508876aa2b9c04ca0159d066a825300a4c04530⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h25 : BetaIrreducible4Modes.m1116.check models[3]! input25=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input26 : Chunk := ⟨117,
      wordBlock 18 60 0x8b237115304b9818d206460291811420458d1250c49531264a1226848da12808686e1b5c8734a1d9488a0242809286e4a899334b111bc456f1364c4dd316d6c80772035c8d93411bd056f4270d1a27477105654286088a23161ec82172308d040c12d60956425a5125ce121e8b0762c9d928ce4ccad052e2ae1c827741738b0d64288c9a674308 ++
      wordBlock 18 11 0x316668738a1d9292d6c18e2066881518091c025180a1c04470⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h26 : BetaIrreducible4Modes.m1116.check models[3]! input26=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input27 : Chunk := ⟨118,
      wordBlock 18 60 0xc59bb172ad044f4310d1aa414680634819530664825ad112a044c9114a045491163449531264a128084a821b9c870561c6c8734a1d948a86e2cad90a024ac9932b7101ec40bb1616c5b5b201dc82b72280c9d2740add1b2b4712d1d2415100a18028a0c587b171a04e50259d09694494b8487a122e8b07642a8c8c63414b88a822aa1c8a824a2b ++
      wordBlock 18 12 0x9366a1ce28ae904551c8d3013180546018a8066a823188887a4a13⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h27 : BetaIrreducible4Modes.m1116.check models[3]! input27=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input28 : Chunk := ⟨119,
      wordBlock 18 60 0x92bc71113c59b814a8063481910096b429181142045491256e12a08734a226088a022cad909c24a89936ab106ec456f1300c595b16d6c5c4b20add02b74689d1bcb47120514028600a2821a6c86eb24aa9c5c6b2288c8c2012d604d7013ac093c4255909694494b126aa12988abc62c9dc4c63135cc8297410b8b297209dd04cf433090a232759 ++
      wordBlock 18 10 0x8768a1daa8b1901518066a82518114c04933849ba2c8d⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h28 : BetaIrreducible4Modes.m1116.check models[3]! input28=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input29 : Chunk := ⟨120,
      wordBlock 18 60 0x8764819a21154418ea8b0362c8dc58b812e60664823a4096342918113a445081254c499286d721cea8b2b7102ec43bb115bc80d720adc8d934033d02d746b1056542963868ae2288932d7171ac8217410304bb81394093c425590969448ea1252e129884b5a2c9dc4a6312a8c4d532318c9d87410b8ab8642b09282f209d8b0d64288928af4288 ++
      wordBlock 18 2 0xc80361ce2⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h29 : BetaIrreducible4Modes.m1116.check models[3]! input29=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

theorem span1116 : BetaIrreducible4Modes.m1116.Ranked models[3]! BetaPrefixes.p331 19 49 :=
  (((((ModeRow.Ranked.leaf (j:=19) (ids:=BetaPrefixes.p331) input0 (by decide +kernel) h0).append ((ModeRow.Ranked.leaf (j:=20) (ids:=BetaPrefixes.p331) input1 (by decide +kernel) h1).append (ModeRow.Ranked.leaf (j:=21) (ids:=BetaPrefixes.p331) input2 (by decide +kernel) h2))).append (((ModeRow.Ranked.leaf (j:=22) (ids:=BetaPrefixes.p331) input3 (by decide +kernel) h3).append (ModeRow.Ranked.leaf (j:=23) (ids:=BetaPrefixes.p331) input4 (by decide +kernel) h4)).append ((ModeRow.Ranked.leaf (j:=24) (ids:=BetaPrefixes.p331) input5 (by decide +kernel) h5).append (ModeRow.Ranked.leaf (j:=25) (ids:=BetaPrefixes.p331) input6 (by decide +kernel) h6)))).append ((((ModeRow.Ranked.leaf (j:=26) (ids:=BetaPrefixes.p331) input7 (by decide +kernel) h7).append (ModeRow.Ranked.leaf (j:=27) (ids:=BetaPrefixes.p331) input8 (by decide +kernel) h8)).append ((ModeRow.Ranked.leaf (j:=28) (ids:=BetaPrefixes.p331) input9 (by decide +kernel) h9).append (ModeRow.Ranked.leaf (j:=29) (ids:=BetaPrefixes.p331) input10 (by decide +kernel) h10))).append (((ModeRow.Ranked.leaf (j:=30) (ids:=BetaPrefixes.p331) input11 (by decide +kernel) h11).append (ModeRow.Ranked.leaf (j:=31) (ids:=BetaPrefixes.p331) input12 (by decide +kernel) h12)).append ((ModeRow.Ranked.leaf (j:=32) (ids:=BetaPrefixes.p331) input13 (by decide +kernel) h13).append (ModeRow.Ranked.leaf (j:=33) (ids:=BetaPrefixes.p331) input14 (by decide +kernel) h14))))).append ((((ModeRow.Ranked.leaf (j:=34) (ids:=BetaPrefixes.p331) input15 (by decide +kernel) h15).append ((ModeRow.Ranked.leaf (j:=35) (ids:=BetaPrefixes.p331) input16 (by decide +kernel) h16).append (ModeRow.Ranked.leaf (j:=36) (ids:=BetaPrefixes.p331) input17 (by decide +kernel) h17))).append (((ModeRow.Ranked.leaf (j:=37) (ids:=BetaPrefixes.p331) input18 (by decide +kernel) h18).append (ModeRow.Ranked.leaf (j:=38) (ids:=BetaPrefixes.p331) input19 (by decide +kernel) h19)).append ((ModeRow.Ranked.leaf (j:=39) (ids:=BetaPrefixes.p331) input20 (by decide +kernel) h20).append (ModeRow.Ranked.leaf (j:=40) (ids:=BetaPrefixes.p331) input21 (by decide +kernel) h21)))).append ((((ModeRow.Ranked.leaf (j:=41) (ids:=BetaPrefixes.p331) input22 (by decide +kernel) h22).append (ModeRow.Ranked.leaf (j:=42) (ids:=BetaPrefixes.p331) input23 (by decide +kernel) h23)).append ((ModeRow.Ranked.leaf (j:=43) (ids:=BetaPrefixes.p331) input24 (by decide +kernel) h24).append (ModeRow.Ranked.leaf (j:=44) (ids:=BetaPrefixes.p331) input25 (by decide +kernel) h25))).append (((ModeRow.Ranked.leaf (j:=45) (ids:=BetaPrefixes.p331) input26 (by decide +kernel) h26).append (ModeRow.Ranked.leaf (j:=46) (ids:=BetaPrefixes.p331) input27 (by decide +kernel) h27)).append ((ModeRow.Ranked.leaf (j:=47) (ids:=BetaPrefixes.p331) input28 (by decide +kernel) h28).append (ModeRow.Ranked.leaf (j:=48) (ids:=BetaPrefixes.p331) input29 (by decide +kernel) h29))))))


end Seven.GateBits.BetaIrreducible4Rows6
