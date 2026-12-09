module

public import Draft.Core.GateRowsData.Suffix22121
public import Draft.Core.GateRowsData.Suffix31111
public import Draft.Core.GateRankedSpan
public import Draft.Core.GateRowsData.BetaIrreducible15Modes
public import Draft.Core.GateRowsData.BetaPrefixLists

@[expose] public section

/-! # Scalar-representative centre-word blocks -/

namespace Seven.GateBits.BetaIrreducible15Rows32

def input0 : Chunk := ⟨1224,
      wordBlock 18 31 0x136f14ddc4bba53aa3539415983566ca59d2f3712d446f5753d9b2b674b2d408b5aa358ccd71335e50e5023a875563356111674c5a111695ccca073361d4a075713d846b6285⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h0 : BetaIrreducible15Modes.m1068.check models[3]! input0=true := by
  apply ModeRow.check_shared (columns := Suffix31111.fits)
  all_goals decide +kernel

def input1 : Chunk := ⟨0,
      wordBlock 18 60 0x250b495ad25c4097122686c9a1e26c60a6362a86cab182ac6caba4316b4c6364606d181e4656d1c2d498d52670499d9281b4a565295b4b5914670519d94c2b530b61a1b872a21cad8734a22f690bda4ac9932a24cad256a89713298ccc5ac465652c66530ba1a1d88bca4a8d2a874aba5316a8c633465711c2e518cd474b870ba1cd688bc62a1d ++
      wordBlock 18 29 0xc52849dc5285890ac24cea250ad281e908d4911826650a1182a468c58a32e31175146551207048d854070509d14b4c531b210a8852a61a9988b862ce2902a244ca⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h1 : BetaIrreducible15Modes.m2364.check models[3]! input1=true := by
  apply ModeRow.check_shared (columns := Suffix22121.fits)
  all_goals decide +kernel

def input2 : Chunk := ⟨1,
      wordBlock 18 60 0xa73baa2f1a9bcaa91aab38ac128b09d2c50ab31b1181b46079195b470b52635498d92670499d9281b4a565295b4b5852d64518d9467051d254c2b530b590ad66649aa606a991aba4701d9c1aaa446e9cd2a7442a076a83c6a0f6a846ec076b03cac4c9498cd2c66642a5aba272a36c074465711c2e518cd474b66651a0706ae969118a735ac4ca ++
      wordBlock 18 26 0x716b697134b09598586a262c133b11a2c508b1b29181d4a0799995b13391751465514c6c6426194a9661719a996ae75ada2716a9cb8ca41a294e9⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h2 : BetaIrreducible15Modes.m2364.check models[3]! input2=true := by
  apply ModeRow.check_shared (columns := Suffix22121.fits)
  all_goals decide +kernel

def input3 : Chunk := ⟨3,
      wordBlock 18 60 0x6358195b08d9023a50a564295b10bd845491152c45ad8686e1a1e872a21cd2888d62236908ce423690bca42f692a264ac992b2a4c2b930b64cada446e9cd2a744aa076a83daa11bab192c0f2b03d815aa06344195908bc8295c10bc445ac868761cd190bc64a8da846aac66b01d0195c0665022f108d8445aa870ba22f18a8769cd6a81c2a118 ++
      wordBlock 18 32 0x85b5a20358b0964a0ba64629c54a8982a270b04cec508888ce9d13b133826f20ae94474b12d3210a888b8626f28aa9640a8918ce9068a53a696d1aa46aace2b09d2cc6c056b015ad⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h3 : BetaIrreducible15Modes.m2364.check models[3]! input3=true := by
  apply ModeRow.check_shared (columns := Suffix22121.fits)
  all_goals decide +kernel

def input4 : Chunk := ⟨7,
      wordBlock 18 60 0xc8d8f468d652a5985466a65a99a6ae75ada2709d1c5aaa5b469ceea8bc6a91ab09d2c50ab31b314a9c657322a1c9ccb4773d2d319992681d9aa606a991c076702b5ca8872a26911ba734aa076a83c6ac64b03cb10adc446f1712c846f4688d1d25aba2706b1ca8da7346ac66c5c4f211ad1d3190a866651a0706ae969118a735ac4cac8d87474b ++
      wordBlock 18 44 0x71632a2e2c6545a276732b6a676aa46ec52bc52b71b1bc8ad74373d12b59899a6346c46cc8ccb454c641b99d9468275ada5a41ba9918aa462c133b11a2c528b1b2acceac52a31918c827722a0c8ac32771cad874133d0cc34b4b66655aa66a744ec4ce⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h4 : BetaIrreducible15Modes.m2364.check models[3]! input4=true := by
  apply ModeRow.check_shared (columns := Suffix22121.fits)
  all_goals decide +kernel

def input5 : Chunk := ⟨8,
      wordBlock 18 60 0xd2d3015ac056b418d60656c199208bd8236408e9023a50a56c42f611324454b116b61a1b8687a1c2d888d6223688bda2a1b90bda4a8892a264aca930b64ca8932b710adc446f115cc5c4b211bc856f2364d1d2415aa08e88295c10bc4454c116b21a1d88bca4c2ec5c4f211ad1d30199408bc423611132845aa870ba1cd688bc710a8c446340a8 ++
      wordBlock 18 32 0x8584c2b9dc646c16d606d72102e85b5a4488c6463209dc8a834330066562a1ec8d8f468d053a41b590ae944374136b216d189bca2a9d8aa964633c5d471b59c9ccb291ad0dd34773⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h5 : BetaIrreducible15Modes.m2364.check models[3]! input5=true := by
  apply ModeRow.check_shared (columns := Suffix22121.fits)
  all_goals decide +kernel

def input6 : Chunk := ⟨10,
      wordBlock 18 60 0x25c489a1b268789b1826c6ca635298d8ab182ac6cc42b310b4c5ad318d9181b460792635498d926764a06d281d4a5652c604b1912d61518d9467051d254c2dc42b7111bc45731712c846f2159c856f40add1a234689256a89713298ccab1a2ae88c5ac4b199474c530bb10a9c45671713c846b474c2a874aba5318cd195c470bb10a8c84632361 ++
      wordBlock 18 42 0x508db22a5328372332d2a34902e258589b9c2b6951616c6463209dc8cc342b0d0cc34b4b25e549b1a46077236329cc8ada231628cb8c336b11751465511b59481c14070509d314a9c5d472130c8a872732ca46b4374d2d30942d250b895ad⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h6 : BetaIrreducible15Modes.m2364.check models[3]! input6=true := by
  apply ModeRow.check_shared (columns := Suffix22121.fits)
  all_goals decide +kernel

def input7 : Chunk := ⟨14,
      wordBlock 18 60 0x540d5595457055601e5891a302b8e88e5035952165c159807a62c699328b5002ee88bba435400d50335e48e5003ac68eb1b4e1013c644f5855636559d1584059d25681d5a10232808f0b63ca9948da5cd19734a62809a86cb42b2d40cbba535408d63535e54ea1e4e1113c2b59d2d68468f0ae52859735a62812d408b5aa35c4d56335a5723281 ++
      wordBlock 18 20 0x3a4695c545ad323aa195b4666ca3ac6156708f2a26a882e88cd03535614d99438078e58239839302b4cd853943⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h7 : BetaIrreducible15Modes.m2364.check models[3]! input7=true := by
  apply ModeRow.check_shared (columns := Suffix22121.fits)
  all_goals decide +kernel

def input8 : Chunk := ⟨15,
      wordBlock 18 60 0xb817ae246b9b393c2d4f5855636559d1584059d31681d5a101695b6c2a5b0ad6c6a9b8406e205ba646e999bba26ee91d07476101d88176649e8407a201e885ad402d0f1b43dad440b540edcd1b734add12b846ee444b9326e5004e1113c2b4f58d563559d2db0a86ee95d07076656d070b8462e4ce4f0b93c665a571d9947a112b502b932ae502 ++
      wordBlock 18 19 0x2d2744cd853b6358919660e5a875b281742d5d28175215e05e78919e99c7ae76b52aae40ebceeb4bc6d713⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h8 : BetaIrreducible15Modes.m2364.check models[3]! input8=true := by
  apply ModeRow.check_shared (columns := Suffix22121.fits)
  all_goals decide +kernel

def input9 : Chunk := ⟨17,
      wordBlock 18 60 0x9807a62c699b3ab12bad4aab903af3bae05eba11033640ce8833a40d6b452f61634458d219324654c1a56e32808f0b63ca98f2b6523394a0252f69734a62809aa266acaad102b446ad402bc64b41dad0f1b43dad503b7346dd12b846ae4c9b940033631665464ce8f0ae523594a16b503b41c2e118b933835aa14bc4599419328695c94bc6b502 ++
      wordBlock 18 20 0xaf3aabd2aba40a3ca8b744034ea0e50c3b631561459841765462c619b3a302b8cb863a238f09a5035958ce5c15⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h9 : BetaIrreducible15Modes.m2364.check models[3]! input9=true := by
  apply ModeRow.check_shared (columns := Suffix22121.fits)
  all_goals decide +kernel

def input10 : Chunk := ⟨21,
      wordBlock 18 60 0xd4dc75485d5d4f5773da571b0a96c2b5b1aa6c6b5b8816ee89bba476201d9927a215ea89ad11ab500af192d076b43c6d0f6b5402d503b7346dd12b9112e4c9cc2b73302ccd935280d4c035303d5c4b611ad846f615bd9a37674c6c2a1b844741c1d88576656b503b41c2e118b933b30a8ccd8f5285d8461d84476651e844b932ae502cca073361 ++
      wordBlock 18 20 0x7a206b444d4c09e05e78919e99c7ae76b12bad4aab903af39abceeb817ae246b9b3b312bce40f3b63d42d752b1⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h10 : BetaIrreducible15Modes.m2364.check models[3]! input10=true := by
  apply ModeRow.check_shared (columns := Suffix22121.fits)
  all_goals decide +kernel

def input11 : Chunk := ⟨22,
      wordBlock 18 60 0x98b1a66cecd40b3b63d42d75485d5d4c33a20ce9035ad14bd858d116348599219524654c1a56e32808f2a63cad948ce523694a0252f69734a6a1b9aa266acacca033300ccc0b3364d4c035712d846f615cd8a176302d9a37674c0cd8c59958f0ae5cd69a87b30a8ccc0f3363d4a1433610d6a852f11665064ca1a57232818f0ba52819a8775713 ++
      wordBlock 18 25 0x5d9418e133902ced8756b1d5d475771d921435acd5c4366880d3a839430ed8c5585166105d951960866ce1a672302b8e88e3c26958ce601e⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h11 : BetaIrreducible15Modes.m2364.check models[3]! input11=true := by
  apply ModeRow.check_shared (columns := Suffix22121.fits)
  all_goals decide +kernel

def input12 : Chunk := ⟨24,
      wordBlock 18 60 0xd42d752b1d4dc75485daa34b42e2d400b5ad2ee88bba435400d503358d8d71235e48d7943ac68eb1b4e1013c2d4f1913d61559d1567659d25674c5a06d681d5a10330a9cca033302ccd935300d4c0f5712d846f615cd8a036285d9a27668dd9d24bba535408d7953a8793844558d56846cc2a33363d8460b5aa35c4cea1d4f0b9695ccca073361 ++
      wordBlock 18 26 0x37448b90239e2957515715357713ac613c60559c357102e40cba2336650e01e39628e60e4c0ad3943540d55944565515c1558079660ecc4af3b63⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h12 : BetaIrreducible15Modes.m2364.check models[3]! input12=true := by
  apply ModeRow.check_shared (columns := Suffix22121.fits)
  all_goals decide +kernel

def input13 : Chunk := ⟨0,
      wordBlock 18 60 0x92d3095ac256b4971025c48979225e509a1e26c609b1b298d8ab1b2ae90c5ad4656d2635499d9295b4b1812d64519c1467651d254c2b530b61a1b8687a1ca8872b61cd2888da22f690bca42f692a224ac9930ae4ca8932b4a633316b119594a5712c66530ba1a1d872a64a8d2a874aba5316a8c633465711c2e518cd474b870ba1cd688bc62a1d ++
      wordBlock 18 32 0x25b58c488314a119104646127714a4612da586d722260889c222a08b696427092d2e4cea250ac96d126d64c4ca32e3117514665126f24a4692da2536b21b5988b8623618b38a4274⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h13 : BetaIrreducible15Modes.m906.check models[3]! input13=true := by
  apply ModeRow.check_shared (columns := Suffix22121.fits)
  all_goals decide +kernel

def input14 : Chunk := ⟨1,
      wordBlock 18 60 0xa715a9c6ea73baada2b01a2c50ab14aacc6cb36b1181b46079195b470b52635498d92670499d9281b4a0752c604b1912d64519d94749530ad4c2d642b591ac646b59992681d9aa606ae91c0ad706a9ca89a446ea076a83c6a0f6a846ec076b13251959498cd2c66519d14c2e642a5aba2701d1ca8da8469195c51d2d99946ae95c070a4462c4ca ++
      wordBlock 18 40 0x49cc998566a06ec50bb14aeccad6a172a132640b99b5c6a161a9186aa65c033a41ba94a8a54a29d94ab696c133b12a2c508b14a19995b133916d145d4518544617126f24b6894773661519b596a469c06872e329058a52a694e9⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h14 : BetaIrreducible15Modes.m906.check models[3]! input14=true := by
  apply ModeRow.check_shared (columns := Suffix22121.fits)
  all_goals decide +kernel

theorem span1068 : BetaIrreducible15Modes.m1068.Ranked models[3]! BetaPrefixes.p332 459 460 :=
  (ModeRow.Ranked.leaf (j:=459) (ids:=BetaPrefixes.p332) input0 (by decide +kernel) h0)

theorem span2364 : BetaIrreducible15Modes.m2364.Ranked models[3]! BetaPrefixes.p33 0 12 :=
  ((((ModeRow.Ranked.leaf (j:=0) (ids:=BetaPrefixes.p33) input1 (by decide +kernel) h1).append ((ModeRow.Ranked.leaf (j:=1) (ids:=BetaPrefixes.p33) input2 (by decide +kernel) h2).append (ModeRow.Ranked.leaf (j:=2) (ids:=BetaPrefixes.p33) input3 (by decide +kernel) h3))).append ((ModeRow.Ranked.leaf (j:=3) (ids:=BetaPrefixes.p33) input4 (by decide +kernel) h4).append ((ModeRow.Ranked.leaf (j:=4) (ids:=BetaPrefixes.p33) input5 (by decide +kernel) h5).append (ModeRow.Ranked.leaf (j:=5) (ids:=BetaPrefixes.p33) input6 (by decide +kernel) h6)))).append (((ModeRow.Ranked.leaf (j:=6) (ids:=BetaPrefixes.p33) input7 (by decide +kernel) h7).append ((ModeRow.Ranked.leaf (j:=7) (ids:=BetaPrefixes.p33) input8 (by decide +kernel) h8).append (ModeRow.Ranked.leaf (j:=8) (ids:=BetaPrefixes.p33) input9 (by decide +kernel) h9))).append ((ModeRow.Ranked.leaf (j:=9) (ids:=BetaPrefixes.p33) input10 (by decide +kernel) h10).append ((ModeRow.Ranked.leaf (j:=10) (ids:=BetaPrefixes.p33) input11 (by decide +kernel) h11).append (ModeRow.Ranked.leaf (j:=11) (ids:=BetaPrefixes.p33) input12 (by decide +kernel) h12)))))

theorem span906 : BetaIrreducible15Modes.m906.Ranked models[3]! BetaPrefixes.p33 0 2 :=
  ((ModeRow.Ranked.leaf (j:=0) (ids:=BetaPrefixes.p33) input13 (by decide +kernel) h13).append (ModeRow.Ranked.leaf (j:=1) (ids:=BetaPrefixes.p33) input14 (by decide +kernel) h14))


end Seven.GateBits.BetaIrreducible15Rows32
