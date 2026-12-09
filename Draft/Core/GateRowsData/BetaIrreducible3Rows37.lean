module

public import Draft.Core.GateRowsData.Suffix32111
public import Draft.Core.GateRankedSpan
public import Draft.Core.GateRowsData.BetaIrreducible3Modes
public import Draft.Core.GateRowsData.BetaPrefixLists

@[expose] public section

/-! # Scalar-representative centre-word blocks -/

namespace Seven.GateBits.BetaIrreducible3Rows37

def input0 : Chunk := ⟨51,
      wordBlock 18 60 0xb21c016d60654c1b9c08b9826f10ab842da51132445ad12d2e1d5488b9a22f68b69642f691bca4b4ba407a912ba61429cd2a8076a0f6a846ea19db00aec270b1326c6cab1cc81450054401bac0a58e161e868ae42ceab1d0135404e7013ac093c4259d1232848f21252e12168487a122e8b0769056a91c2ccca8ab869c54b04aecd2a928ae4cf2 ++
      wordBlock 18 13 0x2414bb20ae20f68ad922d640b674492b124ce10d684d521b54a8c62a41d⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h0 : BetaIrreducible3Modes.m3060.check models[3]! input0=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input1 : Chunk := ⟨52,
      wordBlock 18 60 0x124ae4b73a444c1992066681b9c08d902918109c04488114204528116b61b5c882762b6192d2e9858a744a9d94a76b2a858aa462ac25b00aec033b01dac270b1c28151006eb0428810c22161e86eb22699aa182ac3504e50139c095642561095c4259d1252e12168487a122e84a624a33a51629c5ca9182a470b11c22a99a417ac12b8b0d64288 ++
      wordBlock 18 7 0x223648ad92417312cae2d74b30d4490b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h1 : BetaIrreducible3Modes.m3060.check models[3]! input1=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input2 : Chunk := ⟨53,
      wordBlock 18 60 0x882964b73a8696a258056b4199208b982ae111324458d116b616d6880762a1b8ad664033912a246ca932b69cd2a7652a05ea81daa260aa162ac25b01dac270b1326c6ca056541bac09d64286010b3a161e86eb2965eaa182ac35ab1d012d604d501394093842571123284973126aa121e84b5a42a8a435a9458a9162ccca8aa86905ea41ba2c35 ++
      wordBlock 18 9 0x2ba411b244ac98ad9241730896210d684d521b54⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h2 : BetaIrreducible3Modes.m3060.check models[3]! input2=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input3 : Chunk := ⟨54,
      wordBlock 18 60 0x9033a40ad903d82af1124aec8680a46044c9116b610ee872b620b588bda44a891bca901ea446e9910a64629d12a846ea6f1ab696c02bb00cc151006eb0286010a2042ce8587a4ae9932d6a860ab0d6acb504bb8139404e7024f10967425a51232848f28485a121e928ce4ccaa9182ccca88a8222b08aa8642b0a41ba9468a71b22cb590a224cf2 ++
      wordBlock 18 1 0x2408d⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h3 : BetaIrreducible3Modes.m3060.check models[3]! input3=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input4 : Chunk := ⟨55,
      wordBlock 18 60 0x8ad9240ad12ba416ee094c02af1114c0493392dce96eea819aa25806440233009bc444e911bca10ee872b620b58ad662b61a6442a260a9bc6c02b05140151009d6428608587a1a2baa182ac35ab2d412d604bb8135c093c425591232848ea8487a122e84b5a4ccaa415a9458a9182c470b332a22b08b09642b0a417a9c5490a224a2bb33cacd32 ++
      wordBlock 18 1 0x1b13⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h4 : BetaIrreducible3Modes.m3060.check models[3]! input4=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input5 : Chunk := ⟨98,
      wordBlock 18 60 0x692d5ad9da497a96eeb24af125ec92d7492bd2dcd9d94676b1c076705cdc1ad736aaa0f6a8676a6f1b1326c6cab1bcb115bc8d932b61d02b746ca70a21ca2baa182ac35ab2d71510c587b165ed2cad9b94721c1c888726aa9458a7172a470a9462cccac4c43135c641799a5c6a1629528b04aecceac82d726b1d04af42b066eb1a860a54434288⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h5 : BetaIrreducible3Modes.m3060.check models[3]! input5=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input6 : Chunk := ⟨99,
      wordBlock 18 60 0xc4b5b2561d2dcd901e68075a03568179ada5705cdc4a8736aa96d6a734a9daca9bc6c330b1ccacdaac456f1b5cc856f2374cad672b61d1bc9caa9aa182ac35c5443161ec5979905666951c870722a1c9aaa5162a460a93c6c470c4c43135cc829726a1c9d8742a864179906e66971a8586aa86905ea71529c6cb04cf2330d05cda860a51429510 ++
      wordBlock 18 4 0xb16b6a1a5a969710d6⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h6 : BetaIrreducible3Modes.m3060.check models[3]! input6=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input7 : Chunk := ⟨101,
      wordBlock 18 60 0xc58bb18a8c6d5324b5d252d9d94681d9ab616ae91ada5702b5cb4ba5b5aa330a9bc6ada5b00aec330b1222c4c9b1b2ac732c43bb1656cad8740add02d744a8d1b2b46f2d1d2594506b2d5c288728af15106415998a868695a8706a2c1aab1721c1c888722a290d6a91c2a4f1a94c2cccac4aa31310c4d53414ba43ba9c54b04cf42b0a51434288 ++
      wordBlock 18 12 0x6764b2b646b1d1a4b57052dc18d7252dcd8aa9696a6e1b24cf1256⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h7 : BetaIrreducible3Modes.m3060.check models[3]! input7=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input8 : Chunk := ⟨105,
      wordBlock 18 59 0x1c14b7252ea1a5a969710d6c4b5b494b671519dac681d9ada5706b5cdaaa446e96d6a9bc6c0f6b1c2ac732c6d73215bcaa872b59d02b74b4bb0c23171a641599a5468695c868721c1c888726aa90d6a9182a518a94c2cd0ac4a6312a8c4c43135cd052f42a866141a09d6a261aaa1a41bac133b1423209dc8cc34133d1c299bacb33cb2699⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h8 : BetaIrreducible3Modes.m3060.check models[3]! input8=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input9 : Chunk := ⟨106,
      wordBlock 18 60 0xa4bbaa5a5a9b86c4b0b1bab18a8642b59d946ad85aba46b695c0ada5b5a9d94a83daa6f1aa462c033b1326c6f2b1c2b10eec456f14a8c5b5b2035ca4632b59cad87402bd00cf40add02d74b4b70a21ca2bab0d6acb5b0c23171a662a1a1a56aac5c888722a1c8b07262a90d6a5462a4f1b042f12a8c4c631354a43bb209dc82d726b1d0ac32699 ++
      wordBlock 18 11 0x1915b6656d9d926a58d9195692d5c14b7242dc94b7362a92d6⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h9 : BetaIrreducible3Modes.m3060.check models[3]! input9=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input10 : Chunk := ⟨108,
      wordBlock 18 60 0x6b6769113a9676c92bd2dcd9d94681d9c1ad709c1cdaaa44ae9d12a7652a035a846ea19dab096c02bb1c2b1b5cc8d932374cad874b0bd2d2dc288728adcb2ba597aa860c5443161e66e51a870721c1c888726aa9458a91c2cd0ac4a631310c9d87472a641799a5c6a162905ea54a2c12bb1422c528c82772771d04af417366eb1a860a54434288 ++
      wordBlock 18 3 0x29195b16b72b64⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h10 : BetaIrreducible3Modes.m3060.check models[3]! input10=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input11 : Chunk := ⟨112,
      wordBlock 18 60 0xb67716eed24af4973052a01b5c08bd844c9114a04daa86d721cad8807620b5900cf14a8c6443201dc8d932b59d02b746ca05440159506eb0296310b3a161e86eb24cb5c5443161ec597b4b2b04bb8135c04e502561095c4259d1232848f2126aa1216848ba2c1d90aa31328c8c632761d0aa3432888ac24a0bc82d722b0c9ac727718b2d64288 ++
      wordBlock 18 1 0x2318⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h11 : BetaIrreducible3Modes.m3060.check models[3]! input11=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input12 : Chunk := ⟨113,
      wordBlock 18 60 0xb694433011bc84daa8407a1cad8807620358889a22368a86e2a23900ce46f2932b7101ec52a316d6c64431b5cc80772035c8d932b61d12a346f205140151006eb027590a1804cf28587a1bac92aa71510c587b28a004b58135c04eb024f10956425a5123c849aa8487a12a884b5a2c1dc4aa320a5c9a8622a08b2972330c9dc74173d0cc34732 ++
      wordBlock 18 6 0x902b72226ca58f4933076b023a4⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h12 : BetaIrreducible3Modes.m3060.check models[3]! input12=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input13 : Chunk := ⟨114,
      wordBlock 18 60 0xc58b815ad076b022f608e9029180b69444e91142045ad136aa209d89bc6402b900cf115bc52a31918c6d732898d142346f2d1d274b4b06eb0286010c221bac89a6642ce932d7171aca28012ee0956425a5123a848f2126aa122e88a622ab18b2771318c9a8622a08aa662ca590ac24a0b933ab209dc82d722a0c8ac342b0d1c2a2c358b2d72759 ++
      wordBlock 18 5 0x3182bd20af4833c98db122e⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h13 : BetaIrreducible3Modes.m3060.check models[3]! input13=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input14 : Chunk := ⟨115,
      wordBlock 18 60 0xd24cc14a80644019530765022e608e902da510cc044c9113a4458d11e284b4b840ba14a885b5a1d54900ae4b4bc42b710eec52a31656c64432035c8d932b61d00af4689d1d274b4b05440296310b384cf2868ae4cb5c544012ee093c425610969448ca1252e122e84aa22ab1928cf1310c9d8642b09282f20b5c8cc347328b0d62cb590a224a2b ++
      wordBlock 18 9 0x3182bca58c16ee84e521b94c48bb162ec62a31b54⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h14 : BetaIrreducible3Modes.m3060.check models[3]! input14=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input15 : Chunk := ⟨116,
      wordBlock 18 60 0x9323710d6c64a34933d252c1b5c10cc04488114204528136aa101e85b5a1b5c87652209d900ae427091bca4daac5b5b1910c80772898d12234689d1bcb4749d2d2c1450054401bac09d644308133ca161ec5443161e04b58139c04eb024f10967448f2126aa1216848ba12d688a622c1d8b2771310c4d732318d1cab413390a224a2bc9d674288 ++
      wordBlock 18 7 0x192809276101684eb21b9487572249d⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h15 : BetaIrreducible3Modes.m3060.check models[3]! input15=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input16 : Chunk := ⟨117,
      wordBlock 18 60 0x5b581b5c0765022e60b6944508116344b4b8407a16d68686e1b5c8734a1d54880d6209d8889a448892d2f16d6c64631b5cc80772035c846f2260c8d932374d09c34508d1b2b4b0b05654286010c22161e930d7161ec597812d6093842559095c425a51232849738487a129884b5a2c1d928cf135c8aa662ae1c9dc74173d1c2a4288c9a674308 ++
      wordBlock 18 11 0x1d1ac654f286004c601b9408c60249d86e52249dd252f4973⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h16 : BetaIrreducible3Modes.m3060.check models[3]! input16=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input17 : Chunk := ⟨118,
      wordBlock 18 60 0x654c22e60b694452811e284b4b136aa101e85b5a1cad875521d948807644a891b2a4b4b932b7106ec52a316d6c6443201dd02b74528d1b2b4749054401bac0a18028a010b3a161e869b21bac90b3a4aa9c5443161ed2cac12d604e7024e109584259d1252e12168487a42a8c4aa31354c82972318c9a872761d0ca3472a88a822aa18b2964a2b ++
      wordBlock 18 7 0x2261e0b67724a5d1aa7492bd252c18d2⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h17 : BetaIrreducible3Modes.m3060.check models[3]! input17=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input18 : Chunk := ⟨119,
      wordBlock 18 60 0xd24cf494b076b023a40b6944330112a04508136aa1cad88276227091bca4cadc456f1656c5b5b1910c6d732898d12234b4b05140151006eb028600a2804308133ca1a6c86eb31510ca28012d604d7013ac093c42559123c8494b126aa129884aa212d68abc62c9dc4aa31310c4d7320a5d042f42a888a822aa1c8cc34133d1cca4288c9d674308 ++
      wordBlock 18 4 0x9023640ad84eb24268⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h18 : BetaIrreducible3Modes.m3060.check models[3]! input18=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input19 : Chunk := ⟨120,
      wordBlock 18 60 0xc62a3494b052a016d606d701d940a4602da5116344b4b882762da5900ae4033c456f14a8c5b5b1918c80d74033d142346f2d1d2415950a58c4308133ca1a2b90b3a4cb5c5c6812d604bb8135c04e5024e1093c425590958425a5123aa12a884b5a12ee88a622ab1c4d532761d0aa22a9990ac24a0b933ab209dc82d7470a8b0d62cb5928af4308 ++
      wordBlock 18 5 0x3182bd20af1953c48bb162e⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h19 : BetaIrreducible3Modes.m3060.check models[3]! input19=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input20 : Chunk := ⟨121,
      wordBlock 18 60 0x86d521b948887b10d6c64a31b54d24af4933d252c195308b9826f10b6944330114a04b4b8407a16d6875521dac8807622e688bda2da591bca4b4bc446f1528c5b5b1910c80772364c9bc746cad1bcb474905140151006eb04cf28587a1a2b90b3b1510c587b4b2b04b58139c0938424f10967448f21252e1216848bb2318d0ca3472ad04ce4a2b ++
      wordBlock 18 8 0xad922b648b59246c9064a02d9d8405a13ac⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h20 : BetaIrreducible3Modes.m3060.check models[3]! input20=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input21 : Chunk := ⟨122,
      wordBlock 18 60 0x8b5d0249d0b674432812dce1b94892764b73d24af494bd25cc2364112204508114a045ad136aa1b5c880d6209d888da402b92d2f1898c6443201dc80d72364c8dd32b61d14a0151006eb0275910c22161e868ae2699930d71510c5878139404e7013ac0958425710967449aa8485a122e84a624a33c4a632318d0ca32771d04af41738b0d64288 ++
      wordBlock 18 2 0xad932b64⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h21 : BetaIrreducible3Modes.m3060.check models[3]! input21=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input22 : Chunk := ⟨123,
      wordBlock 18 60 0x76b022e60b69444c91163445ad136aa101e872b6201d880d62226888da4033912a246ca92b264cad936ab106ec52a316d6c6d732035c8dd340add09c344a8d1b2b4b4b056541bac09d6428a010b3a161e869b21bac92aa64c35c587b165e04b58135c04eb024e1125cc498a126aa121e84aa212d68b0771354c829622a08b29722a0d05cf2759 ++
      wordBlock 18 11 0x240adc654f2226d08db4636c487b46a9d22a3494bd25cc1d94⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h22 : BetaIrreducible3Modes.m3060.check models[3]! input22=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input23 : Chunk := ⟨124,
      wordBlock 18 60 0x52a026f10a4602da5113244528852a21cad8807620b588bda44a891bca4daac52a31616c64432035ca4632aa1d00cf4488d14a346ca054401bac0a18028a010b384cf28587a1a6c86eb24ae9c587b171a04bb8139404e7024f10967448ca123a848f28485a121e8b0764a33c4c431328c829726a1d0ca222a08aa862ca590ac322a0c8ac24a2b ++
      wordBlock 18 8 0xc98db261e0b677121ec48bb24a5ca2c3492b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h23 : BetaIrreducible3Modes.m3060.check models[3]! input23=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input24 : Chunk := ⟨125,
      wordBlock 18 60 0xc48bb4973052a01b5c08cc043301132444e9133aa201d882d6402b900cf14a8c5b5b1910c6d73201dc8d932b61d00af40add1a2746ca0514015100a1804cf28587a1a2bc587b165e04b5812ee04d7024f1095642561095c448ca123a849738487a122e84aa212d68b07712a8c4d73276188ac22c259282f20b5c8cc34133d1cca2cb590a232759 ++
      wordBlock 18 2 0xca58c1310⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h24 : BetaIrreducible3Modes.m3060.check models[3]! input24=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input25 : Chunk := ⟨140,
      wordBlock 18 56 0xd12b549aac92d7408d336a92260489c14270519d94a0bc846f40add12234689d1bc8a61e2b0d52d74533cb1510c59789b9429094a43529674ca33458b91c5c49d85480b520ad4870525cf12a8c4c431318c4ca32761d0ca3472a258589b9c314a0ca0b4616127714b09720b5c9ac4961e26eb0cb2b45879165e4a1834288⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h25 : BetaIrreducible3Modes.m3060.check models[3]! input25=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input26 : Chunk := ⟨141,
      wordBlock 18 60 0x2aa84ab612b694c133316b4c636336a91910480752035489812270536ab14a8c595b16d6c6443201dc80d72b59cad8740add12a0a61e2b0d52963533c94d32c5443165eca280a41d290d4a5a531ea8ca3332ccd166e4b0754833521a14973c4c43135cc829726a131cc916564614118584715322a0d04cf4173d0cc34732258789bac459792759 ++
      wordBlock 18 6 0x330d549aad1aa49b5c276b0aa1b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h26 : BetaIrreducible3Modes.m3060.check models[3]! input26=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input27 : Chunk := ⟨142,
      wordBlock 18 60 0xc48bb24a529ac4a9182ae90ada5300ccc60e318d8cdaa441b9195b46d7122604ad652da551bc94daac456f14a8c64631b5cc80d72b59d00af40b5d12a3450825c689a2b29a64ac35469b3171a25460962e290d4a5a531ea8ca33458b9166e520ad4833521a1494bc4c6320a5c9a84ca0b32c2d1c6cc827720b5c8a8326b149d652860c9a674288 ++
      wordBlock 18 3 0x1126e51ea949aa⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h27 : BetaIrreducible3Modes.m3060.check models[3]! input27=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input28 : Chunk := ⟨143,
      wordBlock 18 60 0x29ac4aba42b694c488312a0c6364654d2035489c12b614b695427051839467651d25478a52d2f10adc43bb14a8c595b16d6c64432035c8d93402bd02b74488d12a346cad1d274b4b268acac35334c92963528af1510258b89b94290d4a5a5314c1162e49d85480b520ad4870c4c40c78a3282d1656461411c54c82d72330c9ac74732328ad2c35 ++
      wordBlock 18 8 0x31a25227644d5318a8c92d746a926440a035⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h28 : BetaIrreducible3Modes.m3060.check models[3]! input28=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input29 : Chunk := ⟨144,
      wordBlock 18 60 0x526a89d94276b0a6f12aa64c488316b4cdaa4656d1c2d489c12676519d94d2ac44af1528c595b1910c6d732a99d12234689d1bcb4749d2d2c959526caca699334c9261e4b1d14cf2c5440c7aa32ccd162e4a1c1482b521c1494bc4a631310d042f4328d1ca89528258589b9c31420c52832c2d165646143209dc8cc3412b258789bac49d672699 ++
      wordBlock 18 7 0x9d9a27648ca892b675135c51ea94933⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h29 : BetaIrreducible3Modes.m3060.check models[3]! input29=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

theorem span3060 : BetaIrreducible3Modes.m3060.Ranked models[3]! BetaPrefixes.p331 29 59 :=
  (((((ModeRow.Ranked.leaf (j:=29) (ids:=BetaPrefixes.p331) input0 (by decide +kernel) h0).append ((ModeRow.Ranked.leaf (j:=30) (ids:=BetaPrefixes.p331) input1 (by decide +kernel) h1).append (ModeRow.Ranked.leaf (j:=31) (ids:=BetaPrefixes.p331) input2 (by decide +kernel) h2))).append (((ModeRow.Ranked.leaf (j:=32) (ids:=BetaPrefixes.p331) input3 (by decide +kernel) h3).append (ModeRow.Ranked.leaf (j:=33) (ids:=BetaPrefixes.p331) input4 (by decide +kernel) h4)).append ((ModeRow.Ranked.leaf (j:=34) (ids:=BetaPrefixes.p331) input5 (by decide +kernel) h5).append (ModeRow.Ranked.leaf (j:=35) (ids:=BetaPrefixes.p331) input6 (by decide +kernel) h6)))).append ((((ModeRow.Ranked.leaf (j:=36) (ids:=BetaPrefixes.p331) input7 (by decide +kernel) h7).append (ModeRow.Ranked.leaf (j:=37) (ids:=BetaPrefixes.p331) input8 (by decide +kernel) h8)).append ((ModeRow.Ranked.leaf (j:=38) (ids:=BetaPrefixes.p331) input9 (by decide +kernel) h9).append (ModeRow.Ranked.leaf (j:=39) (ids:=BetaPrefixes.p331) input10 (by decide +kernel) h10))).append (((ModeRow.Ranked.leaf (j:=40) (ids:=BetaPrefixes.p331) input11 (by decide +kernel) h11).append (ModeRow.Ranked.leaf (j:=41) (ids:=BetaPrefixes.p331) input12 (by decide +kernel) h12)).append ((ModeRow.Ranked.leaf (j:=42) (ids:=BetaPrefixes.p331) input13 (by decide +kernel) h13).append (ModeRow.Ranked.leaf (j:=43) (ids:=BetaPrefixes.p331) input14 (by decide +kernel) h14))))).append ((((ModeRow.Ranked.leaf (j:=44) (ids:=BetaPrefixes.p331) input15 (by decide +kernel) h15).append ((ModeRow.Ranked.leaf (j:=45) (ids:=BetaPrefixes.p331) input16 (by decide +kernel) h16).append (ModeRow.Ranked.leaf (j:=46) (ids:=BetaPrefixes.p331) input17 (by decide +kernel) h17))).append (((ModeRow.Ranked.leaf (j:=47) (ids:=BetaPrefixes.p331) input18 (by decide +kernel) h18).append (ModeRow.Ranked.leaf (j:=48) (ids:=BetaPrefixes.p331) input19 (by decide +kernel) h19)).append ((ModeRow.Ranked.leaf (j:=49) (ids:=BetaPrefixes.p331) input20 (by decide +kernel) h20).append (ModeRow.Ranked.leaf (j:=50) (ids:=BetaPrefixes.p331) input21 (by decide +kernel) h21)))).append ((((ModeRow.Ranked.leaf (j:=51) (ids:=BetaPrefixes.p331) input22 (by decide +kernel) h22).append (ModeRow.Ranked.leaf (j:=52) (ids:=BetaPrefixes.p331) input23 (by decide +kernel) h23)).append ((ModeRow.Ranked.leaf (j:=53) (ids:=BetaPrefixes.p331) input24 (by decide +kernel) h24).append (ModeRow.Ranked.leaf (j:=54) (ids:=BetaPrefixes.p331) input25 (by decide +kernel) h25))).append (((ModeRow.Ranked.leaf (j:=55) (ids:=BetaPrefixes.p331) input26 (by decide +kernel) h26).append (ModeRow.Ranked.leaf (j:=56) (ids:=BetaPrefixes.p331) input27 (by decide +kernel) h27)).append ((ModeRow.Ranked.leaf (j:=57) (ids:=BetaPrefixes.p331) input28 (by decide +kernel) h28).append (ModeRow.Ranked.leaf (j:=58) (ids:=BetaPrefixes.p331) input29 (by decide +kernel) h29))))))


end Seven.GateBits.BetaIrreducible3Rows37
