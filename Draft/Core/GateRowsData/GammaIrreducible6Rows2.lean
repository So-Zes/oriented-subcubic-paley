module

public import Draft.Core.GateComputedColumn
public import Draft.Core.GateRankedSpan
public import Draft.Core.GateRowsData.GammaIrreducible6Modes
public import Draft.Core.GateRowsData.GammaPrefixLists

@[expose] public section

/-! # Scalar-representative centre-word blocks -/

namespace Seven.GateBits.GammaIrreducible6Rows2

def input0 : Chunk := ⟨73,
      wordBlock 15 51 0x1467ab0b5796b6396e730d6b5816d6ce985e52d304ace35adabc4d810b4b96c32e0a5c54b9497453222e46dca1b9637345670ad0b5a20b44c6a0cd719b297696ed55644cce19a34b5417944f4aa99a5384aa8359470cee384ca8ba26b52e6b0c⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h0 : GammaIrreducible6Modes.m1058.check models[2]! input0=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input1 : Chunk := ⟨74,
      wordBlock 15 50 0x1b38d284af2d6a72dce5cd46982dad9e52bd62a5894d12b5b5810b1816b86d725c14b9498177076e15dc81391b72a6e68ad181a50b52cea9cd5c9ae335ce6ca4d94bb555913338668d2e309d70bca2a7095946eaa6384c81b951744d68c2⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h1 : GammaIrreducible6Modes.m1058.check models[2]! input1=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input2 : Chunk := ⟨75,
      wordBlock 15 57 0x519ea5095e5adce5cd4666cd105a60b8c07442e985e52d2c4a60959c6c0858c0b4b96b86d725c54b949745304ee0edc88b91b7262e50dcca59a2b385685ad105a30354e6accd5c9ac735c66b9cd94bb4b5877338668d2eb85e513d2aa6694e12b28e384c81ba26b52e6b0c⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h2 : GammaIrreducible6Modes.m1058.check models[2]! input2=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input3 : Chunk := ⟨76,
      wordBlock 15 60 0xb63973518bb33367442ec25e353ca57aa54ad29625304a6895026b98d771b0216972d725b09b6197052e2a5ca4ba2983b70aee46dc98b94372a6e60acca59a2b385681ad0b5a50b5066a9cd599ab9358e6ca5da5bb55591335417184f289e955334aa837553206e545d135a30b52e6b0c ++
      wordBlock 15 1 0x5756⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h3 : GammaIrreducible6Modes.m1058.check models[2]! input3=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input4 : Chunk := ⟨0,
      wordBlock 15 60 0x52b12340a74175634b674b4ea925405330ac25672c37091812e2e696932048912240c6823a08a9043b8a3418983aa88675198289855c305ce19844688f1443788b715682d2c6240c6c1adc392875b106ea1b546408ec13d8a8d855b2ac85692c16b83670ec222445688c951eca525cd6a ++
      wordBlock 15 1 0x15a8⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h4 : GammaIrreducible6Modes.m1060.check models[2]! input4=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input5 : Chunk := ⟨1,
      wordBlock 15 60 0x5a5b066e1c0440989d1162230546b18e151cca3c4c8129027226e4604a0b96132e2e6a910dd240848189901326312675a9200c16e8ad3200a401c89322bc6340e5620f54740ac660d5a19d46609ac5570c3309a5445b8c6c1c9441ba86d519023b04f62a36156cab215a4b06ce1d84d6a ++
      wordBlock 15 19 0x943554e48d0225c4898a741756302474a8e969d5244488e0146029985532ac256522ce5⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h5 : GammaIrreducible6Modes.m1060.check models[2]! input5=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input6 : Chunk := ⟨3,
      wordBlock 15 60 0x426a88911b823804a809e2542c299854b6aa65696c19b87011ac635b48139137296e6354d2d9aa445ac90213263ad48c99200a448489aac8e401c89339588e820d5c5488ce451a0b2b26b1594b05ce234478a961655a0b4b1c9447609ec5692c16b83670ec222445688c951eca525cd6a ++
      wordBlock 15 16 0x5718943554e13a02b5084752a4295835386e70e521d2d3aa4817504ea0b5⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h6 : GammaIrreducible6Modes.m1060.check models[2]! input6=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input7 : Chunk := ⟨7,
      wordBlock 15 60 0x816705da0cdc33688131ac639947728f13204a409c89b9185282e584cb8b98d533aa6a910dd24084818993189331b475a90d9a32647689005202a44d4ad2ab720b7444d8ad31ec64014803912723688af1cac41eaac660d5c67234b89ac6695116e35b8725106ea7b1564306ce3254d6a ++
      wordBlock 15 35 0x7189546471139d4ae723b898d2474915248971226266c5948bab181231366a70dce1c143a54754902ea0ed44489035236a7314ee2a97154caae45732b0956522ce5⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h7 : GammaIrreducible6Modes.m1060.check models[2]! input7=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input8 : Chunk := ⟨8,
      wordBlock 15 60 0x2d6c626cea923704a80a66152daa5c55c902ce1b843808b11226e6354d2d22d64810993189331b47254eb521b3480a9121226aadc5647200a449c8da41ea8e820d5c5488ce451a0b2b1a5c594b05ce234478a961655a0b4b1adc41ba8ec1692c16b83670ec222445688c951eca525cd6a ++
      wordBlock 15 3 0x1214c9d015a8⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h8 : GammaIrreducible6Modes.m1060.check models[2]! input8=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input9 : Chunk := ⟨10,
      wordBlock 15 60 0x29d05948c092a5c59cab4b6158437089d115023c4c8c0961331aa696920426409015226c1b5889b1ec6401489022bc634107aa3a08a9119c8877189834b875510cea3305130ab8619810de22dc55a0b4b189031b06b70e4a1d6c41ba86d519023b04f62a36156cab215a4b0ec22b4464a ++
      wordBlock 15 3 0x56a24684ac9⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h9 : GammaIrreducible6Modes.m1060.check models[2]! input9=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input10 : Chunk := ⟨14,
      wordBlock 15 60 0xb5c96c26e5260edc5898d13262e50dca819617329685ad181a50b4c1699ad4b7aa735726b09d949b4b76a96d546640d929b4b37b16f64f496b4b5890b4976b66d6e5b21c891a92f64a6d25dad5b5b1eb15791d598c3b9d70d173baa986773c5316e7642f5aa8d9d7b1b92983773256adc ++
      wordBlock 15 33 0x3ce5aeadae2d87b3286a2b7610f0d6e50562ecca999a334c16a52d605b2936b67948f54a8cdd2c4a6894dd2b2956b6ae635e26c29d8c0b287660ed2ddae1⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h10 : GammaIrreducible6Modes.m1060.check models[2]! input10=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input11 : Chunk := ⟨15,
      wordBlock 15 60 0xc98b94372c2e58dcc159c2b44de8c0d285a833584eb8cd949b4b5b48b7b1b643a36356cec94da45b4976b53306685348d2bc8d883d034c899aa0bae17a554e12aa0d6b1b02786771c2316e640ccc99a00b5697004ec85e913d6aa36748129da5401ad235ec6c01d893b92983771026802 ++
      wordBlock 15 16 0xaeadae2e98364cdca0ba20d99b36b17612f54a8cdd336b1376b86e0a60ed⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h11 : GammaIrreducible6Modes.m1060.check models[2]! input11=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input12 : Chunk := ⟨17,
      wordBlock 15 60 0xb287654ed2ddc14b949754b04ee46dca81a16b44de942d4b7aa73585eb8cd739b297696ed526ad0d939b48b6966f62f496d25db23d007b257692ed6a660cd0a5eb15234af23620f222d173a7095ac6c09e384cf14cc99a00bd6aa36748129da5401ad235ec6c01d893b9298813226e64a ++
      wordBlock 15 16 0x78cbae2d9433445b087941599b35816d6cf291e52bd52a3375e26c29d89b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h12 : GammaIrreducible6Modes.m1060.check models[2]! input12=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input13 : Chunk := ⟨21,
      wordBlock 15 60 0xd106ccd9b58ba217543626ed2e5c14b8a991b73056d2a6c94da45bd8da4cb5b96c8764a6d22dad4c899aa0b8c27a554e12aa0d6b1b0278e13206e8c2d4b8c5b990333266802d5a5c013b217a44f5aa8d9d204a7695006b48d7b1b007624ee4a60ddc4099017226e64ad005a36b5266adc ++
      wordBlock 15 2 0x1a22d306⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h13 : GammaIrreducible6Modes.m1060.check models[2]! input13=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input14 : Chunk := ⟨22,
      wordBlock 15 60 0xb4b96b92d85dc14b8a9754b162646dc98b95033296812d137a96f696ed52680ad5a1b2736966f64f4969d85696af65692ed265adcb647b257692ed6a660cf58a91a5883c88ba06b56638c2a2e790373c568c2d4b8cc99c013d6aa3674812c49e0ddc4099017226e64ad005a36b5266adc ++
      wordBlock 15 16 0xae2cf095e72b286688ad9dac21b3366d6ce509e353ca5a589594ac4dd953⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h14 : GammaIrreducible6Modes.m1060.check models[2]! input14=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input15 : Chunk := ⟨24,
      wordBlock 15 60 0xad6d5cc6d2e5ae1b6137152e5260edc8db94372a06585cb1b982b696ed546640d015ab4364a6d2cdec5e92d3b0ad2d6242d265adcb643b253692ed6ca4695e47222e81ad598c3b9c613ae1baa98677206e8c2d4b8c5b9c013b21a4095ec6e4a60ddc4099017226e64ad005a36b5266adc ++
      wordBlock 15 13 0x515e79cb5d5a86f3286ca0ac5d9ac0b6b67948f38a8bb52c4⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h15 : GammaIrreducible6Modes.m1060.check models[2]! input15=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input16 : Chunk := ⟨0,
      wordBlock 15 60 0x4f12a161460299854b0a96d5702ae45612ac655ccaca05948b395696c06b81db03ba0b94176833706ae1584370870111ae27445088a5115022a445888ca519ca35846b68ee51e223c4c8c094b72c22584cb8b98d534a2696cd5221dc51a0c4c1d54433a8cc144c2ae182e70cc2234478a ++
      wordBlock 15 60 0x928725424a9c9829307266a4cdcac99713314a635cd509aa64278876919b233a4e00a7415282a805940b2916b62eac6140c2c189e31806340ca8199834b0696cd4e1ae4394872b0e761d283a5a7540ea920ed41ea84d50b9a17643368a8115822e0466a8dc11c023a04a809ac135b2731 ++
      wordBlock 15 45 0x1d625599264c85712e6274053b8ad4175233206b80d731c5238d4744108ea2b44a9096212c6a7884f1aa3154ac299d5538aa91564ab0859c8b592039c1aa86e70e0e294c52d8e111c26398c78d90a5214e44048d0⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h16 : GammaIrreducible6Modes.m1066.check models[2]! input16=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input17 : Chunk := ⟨1,
      wordBlock 15 60 0x48129505398a7714f12a26544da8c05330a88554caaa155c0ac2558cab995942b291672ad2d816703b60b94176833706ae199433687011026205c4e88a1114a22c4460a8d631c2a39947728f111e26409481391372302505cb0896132c2a5c5cd289a5b35490cea3304d62ab861984d2a ++
      wordBlock 15 60 0x8a5b16a2384c7308ee3220e468498393372c3a5c44b9b982532ae6744ced21da44b88af117623384674913133627004e10a7415282c2c5d58c091813302c626cc6018d033306a70dce1c14394872b0e941d2a3a5a7549076a0f5426a85c50bb21994336889111322e0466a8cd91c023a0 ++
      wordBlock 15 39 0x6898eb12a0c5590ae3260993a02e2c5d48cab199035c07048e741d103a24847515222f04a109435296a5884b1a9ad139827884f1aa6755122a9c5548ac2158c2b985848b3b61bb450d⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h17 : GammaIrreducible6Modes.m1066.check models[2]! input17=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input18 : Chunk := ⟨3,
      wordBlock 15 60 0x4a809ad535b278950b0a26544da89d5330a88552c2a5b5532aa855ccaca15948b4b6035c0b3825704ce0b9419b83570cce19b437087011026205c46b88db15022a445888ca519ca358c6b68ee51e223c4c8139137282e52dcb8b98d534ae696cd5228d05959358aca582e711a23c54b0b ++
      wordBlock 15 60 0x5738b091632ac6d5ac119c23b8485092a1254e545cb8998d735426a9905e213c44b88ce1224266c4e009c2146e2a805948b5b181330a06160c4d989e32a06660d2c1a5b34bc6a70dce1c14394872b0e969d503aa4817504ea0b5426a85cd0cca19b44488cd519b237047008e81204a46d ++
      wordBlock 15 27 0x46a8eb12a0c57184a989d0152e2b505c58ba9199038a471a0e35250d4a5a95212c426b44f10a1755122a5e54c0aa715522b98⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h18 : GammaIrreducible6Modes.m1066.check models[2]! input18=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input19 : Chunk := ⟨7,
      wordBlock 15 60 0x44488895113233648129035236a5414e629dc53c4a8995136a88552e2a995542ab91584ab195732b095650aca459cb02ce07540ed82e505da0cdc1ab86650cda204c40b881b11b630546528ce51ac638547328ee51e2640948139137230a505cb0996152e2e6354cea9aa46971358cd2a ++
      wordBlock 15 60 0x8e131cc639b47719037214a42d488392a5260e4cdca0994b52a2e54dcb0e9737304a6294c6d99db34a487610ed225c45788bb119b233848909131336270851b0a3696162ca45d58c091813302c626cd4e1ae437387050e2a1c6c394872b0e761d2a3aa48175076a0f542e285d90cca19b ++
      wordBlock 15 60 0x499a98353c62b8c8f23264e609cd5126ec50b8a9715462e2c5dd8c29195633366e6ce0a9c5538d471b4e75206d41668a9115a22e5470890b5222a4c549da9ad13bb281d50baa3154cdaa9b5546aa915ce2c2458cab1b5651aced813704ba119c2b386ed0e0e207442d8a1314a62c5c60e ++
      wordBlock 15 7 0x4b892c6495126cc6898d711d62⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h19 : GammaIrreducible6Modes.m1066.check models[2]! input19=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input20 : Chunk := ⟨8,
      wordBlock 15 60 0x47409035236a5404d6a9ad942c289b513aa66152c2a5b54b8ab91612ace55a5b01ae059c0ea81db04ae099c172833706ae199c33686e10e02206c46b88db15022a445888c15194a33946b68ee51e22409489b9185296e5c5cc6a99d534ae696cd5228d05958d2e2ca582e711a23c54b0b ++
      wordBlock 15 60 0x80e70ace2d446508ce11dc24284853928125424a9c98395172a6e5c54b9b9aa1354c82f10ec225c466c9121336270051b8aa016522ca86048c28185831366278ca8199834b66978d721c1438a871b0e761d2d3aa0754902ea09d416a83b507aa13542e6866d1122225466a8cd91b82380 ++
      wordBlock 15 35 0x758a4c8499398a04e80a9717162ea46890d4d9c1238a471a0e351cea454c8ad9296a5484b109cd539b27704f10a2794c02a2454bca991585ab985848b1956722d60⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h20 : GammaIrreducible6Modes.m1066.check models[2]! input20=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input21 : Chunk := ⟨10,
      wordBlock 15 60 0x47409035236a5404d609ad9398a7895180a66152e2ae055c8ac2558cab99584ab2816522ce55a5b03b6077417685610dc21c0440d88db13a228445288a8115222c4460a8ca519ca35846b68f111e2640948c091852c22584cc6a99d534a269690ee31306970eaa219d4660a261570c330 ++
      wordBlock 15 60 0x90b523424a8498094b52b265c44b89982530aa6294ced9aa04278876915e22ec4674912138028d851b4a7415282a805948b2a16b62eac6048c4f18c031a06540ccc1a9c35c87050e2a1c6c394872b0e761d283a5a754102ea0ed41ea84d50bb21994448889515022b045c08cd51b82380 ++
      wordBlock 15 44 0x3844738a078c131898313263c8c990951042b895313a02c246148cc81ae035cc7048e291c6a394072a0e882131498296353c6a8c55548ab2558c40e981eb0bc21bb44c889d31426294c7088e131cc63b84852⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h21 : GammaIrreducible6Modes.m1066.check models[2]! input21=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input22 : Chunk := ⟨14,
      wordBlock 15 60 0xab03594ab5a56b6ae635e26bc8d853b1816306ca1d953b307696ed70dae4b6137292ea95d53c1db866b0cde2c4c6898e031c16385c98b94372a06544cb0b96373296789cf1ba16b44c68c0d18ba50b4c1699ad4b5a96f54e6accd5c9ac276526d2ddaa5b5518773ae1a2e775530cee78a ++
      wordBlock 15 60 0xd085a2034a06943d307ae2f5ccec6ad959b393672ececd9dac3a58bb32a6658ccb999a333806704d1a1a60b4e96a52d501aa335816ca4dad9bc4b78a7180e305c6339427304eb91d733b0978d4f291e94bd2d7aa4f58a8ba5176a3374ad29625330a6894dd29c05383a9835502aa1d544 ++
      wordBlock 15 43 0xce96c6b5956ca97962d85b3385698ad405ac2b7316eece315ca33aa67742f385e72d05ba16d4b1aaa35583aead5e2ac2dd8c6b3376a72dc5db9bb8a5714ee6a5ce4c23b84b7162e383ca8795333a56752⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h22 : GammaIrreducible6Modes.m1066.check models[2]! input22=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input23 : Chunk := ⟨15,
      wordBlock 15 60 0xae635d46bb8d789b023604ac41d89bb1816306cc1dae1b6137052e525d51baa583b70cde19cc4498e031c2e409c8199317286e585cb1b982b3856789cf199e37409681ad137a303462e942d419aa73584eb0ad719ae736526d2ada5bb549913354175c2f4aa9c25541ad63604f0cee384 ++
      wordBlock 15 60 0xcb1998333a56883d307a6175056a0bd537ac6b5c5eb9bd9cbb3b768aed6261dac4b98bb3224660cccd99a333806812d0a5a60b4e96a52d519ac0b6b16f12e049c6038c17284e885d50bb097844f285e96bd527ac542ce8b8d176a337489291a52b4a6614cda9c05383a8135306b08d6b4 ++
      wordBlock 15 42 0x1b1b5a1cd516c4d99c2b5016e6cddc5c62ba267742f085e72bceda1374a129835346aa8d5612b0a5756aee55e52c0b581bb419688ed125a9bb5396a8edc5db9bb739704ee51e2c0c58b8e0f205e52d⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h23 : GammaIrreducible6Modes.m1066.check models[2]! input23=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input24 : Chunk := ⟨17,
      wordBlock 15 60 0xac23594ab2b56b4ad6d5e26bc8d811b0a7620ec4dd943b2a7660ed2ddb0bb8297292ea95d53c0bb82770cd619bc33988931c06382c8139033222e46dca1b95033296789cf19a16b44de89dd285a60b4cd6a0cd4b5a96f54e6b0bd719ae736526ca5da5bb54a8b9d384ad63604f1c2678a ++
      wordBlock 15 60 0xc817950f304e74acea5a10b442e943d307a82f5c56b8bd8d5b1b76566d15dac4c4b99533306666cce01a04b42968d0d1b5a3735406b02d949b2b36b16d6cde25bc539427304e885d50bc6a7942f291e52bd2d7aa4f58a859d133a337489291a52b4a6674cda9c05383a8135502aa1d581 ++
      wordBlock 15 34 0x199ab5056a0cd8c5e32d89eb438c4d9a22b4466cecdcd9c43398174ccea99dd0bc21a13744da9425306a6875612b0a5794b4196a72d8ddb89b73970931426305⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h24 : GammaIrreducible6Modes.m1066.check models[2]! input24=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input25 : Chunk := ⟨21,
      wordBlock 15 60 0xaf236046c095883b137660ed2e5ae4b6137052e2a5ca4baa3754b02ee0edc337867311262c4c8139033222e46dc98b982b329670acf139e33409681ad0b5a26f462e942d419a96b54e6accd5c9ac275856b8cd739b2936956d52644cd505c613d2aa7095506b58d813c70990374616a5c ++
      wordBlock 15 60 0xd717ae6f60aec55d8d5b1b76566ce5d9d5b3b5876b12e62eccc1999b33466812d0a5a36b5296a8cd605b2936b16f12e049ca13a217542eb89d723b0978d4f285e523ce279d4f4a5ea93d62a16745c68bb519ba44948d295a52c4a66d4e0ea04d581ac23594ab2a56b4ae635d46bb8d789 ++
      wordBlock 15 35 0xd115b9b3771718ae605d133ba17842f095e72bd61a60d551abab5816b037688ed4dda9cb5476e2edce5c13b9477353036e40bc85b9337306e81dd107a60f5056a0b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h25 : GammaIrreducible6Modes.m1066.check models[2]! input25=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input26 : Chunk := ⟨22,
      wordBlock 15 60 0xaca55952b2b56b6b025614ec41d89bb287654ecc1da5bb4b96b92d85dc14b8a9754aea9e05dc13b83b70cd619bc4498b131c06382c8199117236e4c5ca1b95033056652d025a06b42d689bd13ba3174a16982d335a83352d6a5bd599ab93585eca5da5bb549c615173c81b9e2b4616a5c ++
      wordBlock 15 60 0xd301a60f5056a1cd4c9ae2f5cd6c54d8d5b1b3636ece4d9d5b3b3676ed15dac4c1b9876b12e6444c8919533306666cce019c1346868dad1b9aa036526cacdad9bc538127284e609d713ae47844f1a9e52bce279d4f4b5ea93d62a16744ce8cdd224a4694b12999d336a7014e0eaa05543 ++
      wordBlock 15 57 0x3635656ac1d999ab5056a0ce216c4f5a1cd85ac2d989b3225656cd115a2334c56cecdcd9c4338c574ccea99e12bce479cb426e89b5306a6875112a625583ac2959dabb9578ab0a16502d125a9bb5476b32dcddc52b9a97392e89dd50c0db911323664c4ca879d4b4216943⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h26 : GammaIrreducible6Modes.m1066.check models[2]! input26=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input27 : Chunk := ⟨24,
      wordBlock 15 60 0xaca55952b5a56b6ae635e26bc8d812b1816306d2e5ae1b5c96c26e0a5c54b9498177076e224c5898d131c06385c8199117236e4c5ca1b95032a26585cb1b982b3296789cf1ba04b40d685ad131a303462ea0cd4b5aa735666ae4d613b293696ed5461dce309d70dd54c33b90374616a5c ++
      wordBlock 15 60 0xd415ab2b5c4eb99d845b09762aec6ad8dbb38b672eceada2ac3b58bb32226448ca9996332e6668cce01a36b4c169d2d4a5aa035466b02d949b5b37897024e301c60b8c675c4eb91d733b097844f1a9e523ce279d4f4a5e96d176a44948d295a52c4a6614d129ba5380a9835502aa25581 ++
      wordBlock 15 49 0x509ea2bd621ac4f58d6b2ad68736156c2d644ace15a22b4c56b0adcc5bbb38c5728cea99dd0bc2579c2f39685b5131a5094b1a9a35376a989551abab5776b18d6346cc0da0cb4496a72d525b89b8a57353036e12dc5859e234216985⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h27 : GammaIrreducible6Modes.m1066.check models[2]! input27=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

theorem span1058 : GammaIrreducible6Modes.m1058.Ranked models[2]! GammaPrefixes.p32 30 34 :=
  (((ModeRow.Ranked.leaf (j:=30) (ids:=GammaPrefixes.p32) input0 (by decide +kernel) h0).append (ModeRow.Ranked.leaf (j:=31) (ids:=GammaPrefixes.p32) input1 (by decide +kernel) h1)).append ((ModeRow.Ranked.leaf (j:=32) (ids:=GammaPrefixes.p32) input2 (by decide +kernel) h2).append (ModeRow.Ranked.leaf (j:=33) (ids:=GammaPrefixes.p32) input3 (by decide +kernel) h3)))

theorem span1060 : GammaIrreducible6Modes.m1060.Ranked models[2]! GammaPrefixes.p31 0 12 :=
  ((((ModeRow.Ranked.leaf (j:=0) (ids:=GammaPrefixes.p31) input4 (by decide +kernel) h4).append ((ModeRow.Ranked.leaf (j:=1) (ids:=GammaPrefixes.p31) input5 (by decide +kernel) h5).append (ModeRow.Ranked.leaf (j:=2) (ids:=GammaPrefixes.p31) input6 (by decide +kernel) h6))).append ((ModeRow.Ranked.leaf (j:=3) (ids:=GammaPrefixes.p31) input7 (by decide +kernel) h7).append ((ModeRow.Ranked.leaf (j:=4) (ids:=GammaPrefixes.p31) input8 (by decide +kernel) h8).append (ModeRow.Ranked.leaf (j:=5) (ids:=GammaPrefixes.p31) input9 (by decide +kernel) h9)))).append (((ModeRow.Ranked.leaf (j:=6) (ids:=GammaPrefixes.p31) input10 (by decide +kernel) h10).append ((ModeRow.Ranked.leaf (j:=7) (ids:=GammaPrefixes.p31) input11 (by decide +kernel) h11).append (ModeRow.Ranked.leaf (j:=8) (ids:=GammaPrefixes.p31) input12 (by decide +kernel) h12))).append ((ModeRow.Ranked.leaf (j:=9) (ids:=GammaPrefixes.p31) input13 (by decide +kernel) h13).append ((ModeRow.Ranked.leaf (j:=10) (ids:=GammaPrefixes.p31) input14 (by decide +kernel) h14).append (ModeRow.Ranked.leaf (j:=11) (ids:=GammaPrefixes.p31) input15 (by decide +kernel) h15)))))

theorem span1066 : GammaIrreducible6Modes.m1066.Ranked models[2]! GammaPrefixes.p31 0 12 :=
  ((((ModeRow.Ranked.leaf (j:=0) (ids:=GammaPrefixes.p31) input16 (by decide +kernel) h16).append ((ModeRow.Ranked.leaf (j:=1) (ids:=GammaPrefixes.p31) input17 (by decide +kernel) h17).append (ModeRow.Ranked.leaf (j:=2) (ids:=GammaPrefixes.p31) input18 (by decide +kernel) h18))).append ((ModeRow.Ranked.leaf (j:=3) (ids:=GammaPrefixes.p31) input19 (by decide +kernel) h19).append ((ModeRow.Ranked.leaf (j:=4) (ids:=GammaPrefixes.p31) input20 (by decide +kernel) h20).append (ModeRow.Ranked.leaf (j:=5) (ids:=GammaPrefixes.p31) input21 (by decide +kernel) h21)))).append (((ModeRow.Ranked.leaf (j:=6) (ids:=GammaPrefixes.p31) input22 (by decide +kernel) h22).append ((ModeRow.Ranked.leaf (j:=7) (ids:=GammaPrefixes.p31) input23 (by decide +kernel) h23).append (ModeRow.Ranked.leaf (j:=8) (ids:=GammaPrefixes.p31) input24 (by decide +kernel) h24))).append ((ModeRow.Ranked.leaf (j:=9) (ids:=GammaPrefixes.p31) input25 (by decide +kernel) h25).append ((ModeRow.Ranked.leaf (j:=10) (ids:=GammaPrefixes.p31) input26 (by decide +kernel) h26).append (ModeRow.Ranked.leaf (j:=11) (ids:=GammaPrefixes.p31) input27 (by decide +kernel) h27)))))


end Seven.GateBits.GammaIrreducible6Rows2
