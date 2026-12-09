module

public import Draft.Core.GateRowsData.Suffix22112
public import Draft.Core.GateRowsData.Suffix22121
public import Draft.Core.GateRankedSpan
public import Draft.Core.GateRowsData.BetaIrreducible31Modes
public import Draft.Core.GateRowsData.BetaPrefixLists

@[expose] public section

/-! # Scalar-representative centre-word blocks -/

namespace Seven.GateBits.BetaIrreducible31Rows16

def input0 : Chunk := ⟨24,
      wordBlock 18 60 0x2de58d44035e58da6436c70e4404da253cad4f595588059a2568185a2016cad5b59731adcce933792d5e4b61add8e90b4812d2a4b50135b44d71139414eb4c4e1093c2a4f5893da2558c5584359b29674a5a1096902cc0bb30aeccd9b5033d4a13611dd8a1366cad9d2b579639114e54d39a2958835634d5d14d43cceb1cd4c10b4414e20b33a6 ++
      wordBlock 18 32 0xcc3d73035d86acea8b2d414b6f636870eb4b4f1953da555b5b36f1d5b58b4453ab2d57965a20f36714d8d956365b0b73364cdd27511bd456f674939334e74a3ab31599357350b428⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h0 : BetaIrreducible31Modes.m1784.check models[3]! input0=true := by
  apply ModeRow.check_shared (columns := Suffix22112.fits)
  all_goals decide +kernel

def input1 : Chunk := ⟨0,
      wordBlock 18 60 0x29404a505296a5481a5210948435256a123484a12128684bd091ae26060a8182a441215d488c14230509821428852221caa903ce4428254009716268709ba429400aa192ac64c500316a0c7124610119584759126314a1014632519c9481b521021280872b2228088bc22ac990a021acb32e8d174e86a322cd525e58c428460612d65888c24acb ++
      wordBlock 18 49 0x991a489d244a9316a4c6313240cc913441d9181a465691c2a481d620ad88bd22485892362a1c91320ad1452986168a2b454cba145d294a6385a3a2cd42407895ad280d4aba4300cd102e4807520354a56d402b51d26101e840ba1cad8734a201d900ae4033908da4a89932b4a429⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h1 : BetaIrreducible31Modes.m2756.check models[3]! input1=true := by
  apply ModeRow.check_shared (columns := Suffix22121.fits)
  all_goals decide +kernel

def input2 : Chunk := ⟨1,
      wordBlock 18 60 0x7220dc990a9116a4c8a9406a505488c14230509814b63706ba96cea99c6a6d1b09811636459d91c2c47191263149d25463251d29481b5256d4c2a642b99840666419a64686b5a8406a201c0ab706adc880a41da90f6a447a9440a5402a075a83d6a11db046ec4c8b1401ca61ab451174e531899a8c6a641cba3a5322a441ab35528184b596c0f3 ++
      wordBlock 18 49 0x1a244489d12b5c689d193a06aa329c62b23414b61a5b29926064a01a485692369260a499a9900b24014a6145d2993a666209a4416a64dcba1a4c1294cdb1105101e440b9195b470b52270499d92b5951d254b4b530b59992681d9aba4712a296d6a64629cd2a744aa2705210dc843⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h2 : BetaIrreducible31Modes.m2756.check models[3]! input2=true := by
  apply ModeRow.check_shared (columns := Suffix22121.fits)
  all_goals decide +kernel

def input3 : Chunk := ⟨3,
      wordBlock 18 60 0x12b2c4b6385b3a1caa89b4640f3910a2468aa5b3aa0f3a99c6a6d104e9015a80634019580664022f008d8023a009524295810bc0499284a021a1c870b21cac88a0222f08b0b642809286e4c2aa447a9440a81d6a0f5a8476a440b110028d310e9a1acbab45014c80552028d00a640436010e8048d386a32acd5b318a2230908c24acba7452c0f3 ++
      wordBlock 18 54 0xa640ac6d10ae922a8cb234016ca12d8696ca0656845a988bd22a1cb2402c903b2442c91385a28174e85a3a2cd4b1106c8d3056b42b6111526101e840ba1cad8734a201d880d6402b900ce42f691bca4a8992b2696d6a64429918a744ac076b1bc813a00952025a912340495a1264e1286a911416ce05e5823a6⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h3 : BetaIrreducible31Modes.m2756.check models[3]! input3=true := by
  apply ModeRow.check_shared (columns := Suffix22121.fits)
  all_goals decide +kernel

def input4 : Chunk := ⟨7,
      wordBlock 18 60 0xc45771488ca4419076666419a64681d5a1ad6a101a8806aa25aba1701cdc0ab706adc88072649ca8ba43da911ea51029500a71929cd4a81d6a0f5a8476a440ab196c11bb1322ccd2c42bb111ec457b1300c4d931716c82b72689d02af415bd0a034300d1c4b474a72986ad14c5a299a8c6a641cba3a5322acd5ab457174ed0d8191aeb03cf215d ++
      wordBlock 18 59 0x1a274a646b44a964e829c62b23432548d1c45a488692369266a49da92f6d244f491bd256d988272e86acd4b1107174ac8c1190ad652a1a270706b5c4a8a64629cd2a83daa270b01dac270c456f1918c846f215bc8d932918d12a3474972109c8437220dc990a9116a4c8a9336a501a94171284c4a1b1306c4d819488706baa0f3aa442c260⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h4 : BetaIrreducible31Modes.m2756.check models[3]! input4=true := by
  apply ModeRow.check_shared (columns := Suffix22121.fits)
  all_goals decide +kernel

def input5 : Chunk := ⟨8,
      wordBlock 18 60 0x8e982d9512b2c4b631368a16ce89b4640f3c52234b6304e9015a80634019580664022f008e802549096b429581132045a81256e123684a021c2c88a0222f08a8662a898b0b64c2ac42bb111ec457b1300c4d931716c82b72280d02af4280d1c4b474a0a34e1acbc5a2814c805520254d0a640436010e8048d3848c22cd5c5d3b2711888c24acb ++
      wordBlock 18 60 0x76482b5c0ae9246f188a122a8cd1c444b610656845a9880b62481892172480c92172500d12034500d240e168a85a3a2cd4c5d2b2304c953748820656c23a40ad642b6111bca16d68734a201d880d6423690bda46f2932b71712c846f2364cad8740add12a34749d2d2c12f004bd013a009334254812340495a1264e123484a131306c4d981796 ++
      wordBlock 18 5 0x2442991206463191b474481⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h5 : BetaIrreducible31Modes.m2756.check models[3]! input5=true := by
  apply ModeRow.check_shared (columns := Suffix22121.fits)
  all_goals decide +kernel

def input6 : Chunk := ⟨10,
      wordBlock 18 60 0x2a060a9102b6551b4c485752230508c1467152d8f115dc52231b1cc6d332910d2d8c9500268709ba4290b4a500298c4aa192ae84c500316a0c7923286d167646101195849d2528404b0b5463251d294840530ab10aec447b115ec4c031716c84772280c8c0340abd0a00a796290a0cba345d394c62c4c13168ec5d389428310a11818c8577468a ++
      wordBlock 18 60 0x318c4c903440d91076465691c2a481d54073c92032488cad274480d244349132b4514a612a640ad1532e85174a5298f2304c9534971225e48991028074a0352ae90c033318d9101e440b9195b470b52035499d9281b4a56d2c644b591402b500cd467651d254b4b530b72364cad8740add1a274b4b29414a5a95210949585256b1306c4d809818 ++
      wordBlock 18 10 0xcaa312234cad3122744718b25482b6511b4bd2d84c5a9⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h6 : BetaIrreducible31Modes.m2756.check models[3]! input6=true := by
  apply ModeRow.check_shared (columns := Suffix22121.fits)
  all_goals decide +kernel

def input7 : Chunk := ⟨14,
      wordBlock 18 60 0x36e8d374e5b58a5acc9b354b4282e468d796380d5301e4f595502b589d168188c07a5230952a66acb2d0a4b5012d6a4b71235404d63135c44db1b39c48ea1c3ae9136764dd2538424f0a93c62558c5574957191681a5a109695a5b1923c2a8f34a523494a1252f496a2662849a8726a8c9b2b4bb1c599c65caa2de58ba19598c96d6596b2e5c2c ++
      wordBlock 18 47 0xe033540ba301d2d414e99254d9168438d32652862e060d1ae4c5756230950a260f32c479315e581d650ab2d6b4d9033644ce01d3a408e91a3a86ceb1b4c9193266540cd5244549d15636559d9681b5a56e302e8d20634a98f0b63cad948da52f699216648d2dc44b791⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h7 : BetaIrreducible31Modes.m2756.check models[3]! input7=true := by
  apply ModeRow.check_shared (columns := Suffix22121.fits)
  all_goals decide +kernel

def input8 : Chunk := ⟨15,
      wordBlock 18 60 0xbb1953a614f59562745a061b3a66d105d441752a5d882789d2d304b89d2e304b9106e6f24d8d937494e1093c2a4f189563155d25581b57591674a5b591d0737610dd8837664dda6476a25dba4782b5e9927a991ea8cad326b501af34ad11bb5406e4cdb9415d1aeb83cd3671570b16632599c96d65742aeb11eb81d6ed146c6b9ba617a20ab441 ++
      wordBlock 18 56 0x54919b485b4919574e786adeba34cd99523456d2d5b4c6ca19e5ad7aa2eb2f6ad416b6ceadb5abc65b5c45315d4e8655a61588d1e073ac476b671af45132464f0b55636559d9681b6c2b5b2466d205b4a974911e48dac99ab500b41dad0f6b49d2d440b5402d6d1b846ee6ca4d8c56c655b589da6376a2dda8c76e8eec62⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h8 : BetaIrreducible31Modes.m2756.check models[3]! input8=true := by
  apply ModeRow.check_shared (columns := Suffix22121.fits)
  all_goals decide +kernel

def input9 : Chunk := ⟨17,
      wordBlock 18 60 0x9b2b2ec62bb1943b5919bca502b948c2603599a2a66f29ab2eb91ab4c12d671b910433660d32435a90e348399214d9054c91656c599318d9063a41933465ad1a56869928ea26523494a125cd498a126a1c9ab32b0f6af18ad11bb7192e11db9336e505988c2e0f3156a63a1996b2e5c2c972b262f49b2aab11eb81d433a619536b441b43cedd14 ++
      wordBlock 18 54 0x15b38379116b306d62adc46bcd58c07660330db4436f116d2c5b4c8c2ba36d18db5a5286adb5ab712af196d843983cc379614e9855a816b2e368a942ae5429998cab11db81cc35ad0ed84695b1ad72302e8f0b63cad948da56d195bc6b246ad402d076b43dad6d1b640ed913b9b2ae902ba46a5a1996a2e5acc⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h9 : BetaIrreducible31Modes.m2756.check models[3]! input9=true := by
  apply ModeRow.check_shared (columns := Suffix22121.fits)
  all_goals decide +kernel

theorem span1784 : BetaIrreducible31Modes.m1784.Ranked models[3]! BetaPrefixes.p33 11 12 :=
  (ModeRow.Ranked.leaf (j:=11) (ids:=BetaPrefixes.p33) input0 (by decide +kernel) h0)

theorem span2756 : BetaIrreducible31Modes.m2756.Ranked models[3]! BetaPrefixes.p33 0 9 :=
  ((((ModeRow.Ranked.leaf (j:=0) (ids:=BetaPrefixes.p33) input1 (by decide +kernel) h1).append (ModeRow.Ranked.leaf (j:=1) (ids:=BetaPrefixes.p33) input2 (by decide +kernel) h2)).append ((ModeRow.Ranked.leaf (j:=2) (ids:=BetaPrefixes.p33) input3 (by decide +kernel) h3).append (ModeRow.Ranked.leaf (j:=3) (ids:=BetaPrefixes.p33) input4 (by decide +kernel) h4))).append (((ModeRow.Ranked.leaf (j:=4) (ids:=BetaPrefixes.p33) input5 (by decide +kernel) h5).append (ModeRow.Ranked.leaf (j:=5) (ids:=BetaPrefixes.p33) input6 (by decide +kernel) h6)).append ((ModeRow.Ranked.leaf (j:=6) (ids:=BetaPrefixes.p33) input7 (by decide +kernel) h7).append ((ModeRow.Ranked.leaf (j:=7) (ids:=BetaPrefixes.p33) input8 (by decide +kernel) h8).append (ModeRow.Ranked.leaf (j:=8) (ids:=BetaPrefixes.p33) input9 (by decide +kernel) h9)))))


end Seven.GateBits.BetaIrreducible31Rows16
