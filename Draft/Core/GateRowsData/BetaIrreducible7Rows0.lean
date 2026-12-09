module

public import Draft.Core.GateRowsData.Suffix211111
public import Draft.Core.GateRankedSpan
public import Draft.Core.GateRowsData.BetaIrreducible7Modes
public import Draft.Core.GateRowsData.BetaPrefixLists

@[expose] public section

/-! # Scalar-representative centre-word blocks -/

namespace Seven.GateBits.BetaIrreducible7Rows0

def input0 : Chunk := ⟨0,
      wordBlock 18 60 0x26e90a01d280d4a41d29694a5ad2a460ab182ae90ada5300acc033310acc500316b4ca33336a9101e440b918404656d1d64480752035489812635499d927494a07528404a565295b4b1812d61500cd4270519c14749520ad483352101494b52d2e101e840ba121e848ba1280852a21a1b872a21cad8734a201d888d62a1b8b076423390a024ac9 ++
      wordBlock 18 41 0x91aa48571276486b4a208d903c64cd1266489b10310ccc71032440c91332c4d126645999182e4718123644998126745352e1ad6888762488892362a888b23644c991bc64af2932224ca9240b8942e2540095ad258b8979225e509b1b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h0 : BetaIrreducible7Modes.m2541.check models[3]! input0=true := by
  apply ModeRow.check_shared (columns := Suffix211111.fits)
  all_goals decide +kernel

def input1 : Chunk := ⟨1,
      wordBlock 18 60 0x458b9181e4656d1b5c470b51d5c475912260489c12635499d927614a0752b594ad852c1d4b5914033509c14670519d94749520ad483352d2d4c2d641d994a86620198a8666499ba4681d9a1ad68981a2706aa25aba4706b5c27071221c87072221c8a872a2290d6a43da911ba540296d6a744aa11ba8982a460a9462a6f1aa462c0f2b1b2ac6f2 ++
      wordBlock 18 52 0x4699912604a9812b5c4ad912d59528cd92606499992a8669819daa68235a48069225a48d69695a8886a999aa88716b5ca70a419a9244a499a92d6a4c429460a5c4a9913a8992a266a89d2a2f6a99c2ad18b032ac113b0bcac2f6b0c02c503b1b26c6f1b240ac910b340acd10b344ecd1a44079102e⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h1 : BetaIrreducible7Modes.m2541.check models[3]! input1=true := by
  apply ModeRow.check_shared (columns := Suffix211111.fits)
  all_goals decide +kernel

def input2 : Chunk := ⟨3,
      wordBlock 18 60 0x656c199208bd823a408e9424f10969429590ad842da510bc8454b116b446ca1232848f21252c495b126a84b4b136aa102e8487a122e84a0212a8852a216d6872a21cd2880762035888d622808b0764033908ce428091b2a4a1b928ce4a8892b2a4c2b932a290d6a43da911ba5b5a9910a744aa11ba8982a460a9326a4f1a9462a918ab192c270 ++
      wordBlock 18 53 0x2a66405ea817ac88236268889a36a064a99802b5c0ae9046f111d244b49858ba1ad688876248d8aa222c8d908ae423591a2246c992bc64c8d932a69446a51829710a5c4a9c60a819aa074a99c2a900ab462c0f1b044ec670b1b26c6f1b240ec910b244ecd02b344012d604bd8139404e9015ad05b5818d6⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h2 : BetaIrreducible7Modes.m2541.check models[3]! input2=true := by
  apply ModeRow.check_shared (columns := Suffix211111.fits)
  all_goals decide +kernel

def input3 : Chunk := ⟨7,
      wordBlock 18 60 0x646b191ad652a19880662a19b9466e919dac681d9a1a5686b5a2706a1c1aa606aa25aba46b695c076709c1c488712a1c87072221c992726a9ca8872a25cdaaa435a90f6a446e9500a5b5a9c64a74429d12a9182a470a9326a518aa462ac64b03cac0f6b046ec270b11c3115bc4c43135cc52a31712c856f2318c8d932918d0aa34688d1d274b4b ++
      wordBlock 18 60 0x649819266669999daa68235a48969235a5a56a215c27671225c5ad729c29066a4b5a991ba7182a264a899aa274a8bdaad18b03c6c2f2b0c02c6f1b2442c913b246acd02b344ecd1ac5aa31912c644f191ac656f208dc85732285c92172488c92b72559c9a07268dca5672b5cd02374113d0c0b4303d0c43448dd152f468dd1c0b4903d256f4b5b ++
      wordBlock 18 7 0x19ba26a2369466b33472764d0c4d91aa⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h3 : BetaIrreducible7Modes.m2541.check models[3]! input3=true := by
  apply ModeRow.check_shared (columns := Suffix211111.fits)
  all_goals decide +kernel

def input4 : Chunk := ⟨8,
      wordBlock 18 60 0x952425590969425ad09bc42b610b69442f211524454b116b446ca12328494b1256c499212d2c4daa840ba121e848ba128084b5a12f6852a216d68686e1a1e872a21cad8734a201d880d6228088bda2a1b8ab262c1d900ae4033908ce42a89122244a891b2a4a8892b264c2bc4aa314a8c5c4b1910c82b72318ca4632b61d052f4488d1a234749 ++
      wordBlock 18 57 0x1ba204e8817aa05eb01ad6095704af189a231112c6c402b5c0ae902da4858ba16f686b5a24358923626358aa222c8d908d646c991bc64af192bca4c88c546316a8c8237215cc92372500c94632688c9a372b5cd044f4310d12b7454bd1c434910d244c12f604e5015ad05b5818d60656c199206d701d94076b022f608e9024f1⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h4 : BetaIrreducible7Modes.m2541.check models[3]! input4=true := by
  apply ModeRow.check_shared (columns := Suffix211111.fits)
  all_goals decide +kernel

def input5 : Chunk := ⟨10,
      wordBlock 18 60 0x276b0a03529074a51829694a5ad298d8a9182ac60ab1b2ae90ada5300acc42b31400c79231ea8ca3344079102e458b91c2d47571201d489c1263549d2527614a07528704ad852c1d4b1812d64500cd4270519c14749520ad48335252d4b4bc4aa31300c4c6314a8c5c4b1910c6d7320adc856f2318c8d932918cad6740add052f4488d1a234749 ++
      wordBlock 18 59 0x91a226e8910664699b1112c6c40999226c409d10276a8c9103244ccd92449991666460b91c60489d92666499d12b5c501d94b49c446b208dc85872488c95872688c9a3726a9cad732b64d044f4310d1527454bd1a374702d1c434912d2a234b49d2d6c901e240b8942e254009518256b0962e25e489794264409918268789b1826e509ba4⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h5 : BetaIrreducible7Modes.m2541.check models[3]! input5=true := by
  apply ModeRow.check_shared (columns := Suffix211111.fits)
  all_goals decide +kernel

def input6 : Chunk := ⟨14,
      wordBlock 18 60 0x2e408bba2358d8d79235e50d9033644cdb0336c4cdb9437650e500396b4e7023a408e91a3ac6ceba44c0b932464c999362e4d99936764dd2537614f0b53d614f5915244559d1583356101595b57111601d58911681d5ad316c1d5b0b6322e8cbda34818ea063ac98f2a63cad940ce523394a02548195b465a1b96b465cd2992166aca9b2166c8d ++
      wordBlock 18 60 0x2c688d01e386b130354c585501e5853161595a0ae32359434650f29487a602b98328b0362c6a8b5a52e6a8d11336648e11a386b4e50339ea8e9033ac0d30764cd913a66541d1524655919584657571602d58d9166445a52d69598c2a630f68d2163ace8ebc63c859406e52d694bca54f197206601b9823664c999a366a882d400b62e2d8d8b7a2 ++
      wordBlock 18 3 0xd81e4e0d6642b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h6 : BetaIrreducible7Modes.m2541.check models[3]! input6=true := by
  apply ModeRow.check_shared (columns := Suffix211111.fits)
  all_goals decide +kernel

def input7 : Chunk := ⟨15,
      wordBlock 18 60 0x4e10138464ed853c2d4f5855244549d15674559d95749560cd58405656d624459d31695b5ad316c1d5b0b56c445b5316d5c6c2a5b2466c999b4816d2a5b8806e205b9926ea05bba26ee91d07475205d88176649da4476a25db9477651e1ad79215e48d7a201e8857ae92b066ac91ab266af40ad113b446ed4c9b640edd13b846ae4c9b9b2aecca ++
      wordBlock 18 45 0x1622b4c8d5535c56079614b598b5682b6ce96e303559195b5b56d715d5c5a52d6b4b6c695b4856e215bda574919d44478655e1a578a15ea887b6aab6f1adbdad0d6b491ad446b59d2d6d6b5c4add10b832ae302b940ee518b9c0ae9034c919362e4d9993676⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h7 : BetaIrreducible7Modes.m2541.check models[3]! input7=true := by
  apply ModeRow.check_shared (columns := Suffix211111.fits)
  all_goals decide +kernel

theorem span2541 : BetaIrreducible7Modes.m2541.Ranked models[3]! BetaPrefixes.p33 0 8 :=
  ((((ModeRow.Ranked.leaf (j:=0) (ids:=BetaPrefixes.p33) input0 (by decide +kernel) h0).append (ModeRow.Ranked.leaf (j:=1) (ids:=BetaPrefixes.p33) input1 (by decide +kernel) h1)).append ((ModeRow.Ranked.leaf (j:=2) (ids:=BetaPrefixes.p33) input2 (by decide +kernel) h2).append (ModeRow.Ranked.leaf (j:=3) (ids:=BetaPrefixes.p33) input3 (by decide +kernel) h3))).append (((ModeRow.Ranked.leaf (j:=4) (ids:=BetaPrefixes.p33) input4 (by decide +kernel) h4).append (ModeRow.Ranked.leaf (j:=5) (ids:=BetaPrefixes.p33) input5 (by decide +kernel) h5)).append ((ModeRow.Ranked.leaf (j:=6) (ids:=BetaPrefixes.p33) input6 (by decide +kernel) h6).append (ModeRow.Ranked.leaf (j:=7) (ids:=BetaPrefixes.p33) input7 (by decide +kernel) h7))))


end Seven.GateBits.BetaIrreducible7Rows0
