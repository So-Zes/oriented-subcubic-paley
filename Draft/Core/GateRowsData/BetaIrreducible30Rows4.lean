module

public import Draft.Core.GateRowsData.Suffix32111
public import Draft.Core.GateRankedSpan
public import Draft.Core.GateRowsData.BetaIrreducible30Modes
public import Draft.Core.GateRowsData.BetaPrefixLists

@[expose] public section

/-! # Scalar-representative centre-word blocks -/

namespace Seven.GateBits.BetaIrreducible30Rows4

def input0 : Chunk := ⟨320,
      wordBlock 18 57 0x354840d3a45d948cb9a503394ad256f19686e5a8c96b26601d992366cd5cdc4b5133d5a275913d92176902da46832e10d60857931661065821962869841a6706acd8c88632c18d0aa3c268f29a3ce694b0656339aa776502948ce5cd1cc2a73302d4c0f611ad8c17668cd9a3459938ca1a62849aa3035aa14bc459949ab375713⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h0 : BetaIrreducible30Modes.m2446.check models[3]! input0=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input1 : Chunk := ⟨321,
      wordBlock 18 59 0x336b68ea9b3486ce21b3b66153245953940ce548195b465ac99705266ca9a8326cd5cdc5b5173d4d135364d520760add8d936712da40b691adad3032e10d30834ea165105954193086acd8c8863ca68f39a56339aa773502d5d4f5773d9408654c8f2a662859ab2b611ad8573668d0cd9864cd8ca1a5234cc2bb330614bc4695c9aa375281⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h1 : BetaIrreducible30Modes.m2446.check models[3]! input1=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input2 : Chunk := ⟨336,
      wordBlock 18 56 0x2d8d8ba2135844d9033664cdba34dd395611571515c6457591660a5b1933689cdd3b5133d45cf5344d4dd35481d5a2760ad2d608e5823a834eb0d3ae34eba54f1b95814565116944daa34bba24e119674ccc2a73302d8468b429358c4e505558c558435a06b30aeccd98b5022d6a8d71335e4d3c2e561116844d4a075713⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h2 : BetaIrreducible30Modes.m2446.check models[3]! input2=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input3 : Chunk := ⟨337,
      wordBlock 18 60 0x340ccdba439634ea0c4c0b936764dd3950735604d5c5457191685a5ad316c2c5b593312ecdc4b3716cdd3b515bd4ad360add9217648dd9c4b691adad30b52a3584cd9943a070eb8d3ae74eba54f1b956135594d5753560515944d5d2f5753d62136884daa34b506358d3611ad85736285d8c093c625610d6842ccc1b33662d408e5024f0b93d66 ++
      wordBlock 18 8 0x3604d3b66d4d0f5484d9530b6362dc58b902⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h3 : BetaIrreducible30Modes.m2446.check models[3]! input3=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input4 : Chunk := ⟨338,
      wordBlock 18 60 0x38074e40d3ae31302e4dd253b615650d5953571515c645807562445b1916c65cda3b3749ced8750b3d44cf5173d4ad35481d827760add9217648d35cccd9943ae34eba54f09957535a1735331d5ccf574bd5d4f5773da2136a8d2d0b93c294f585681d5a11730a9d9a30b4292d404d50135c4730aecca1b528435c4d3c2e561116844cca075713 ++
      wordBlock 18 8 0x589916c6c5b1b5503159834b6363644cdd94⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h4 : BetaIrreducible30Modes.m2446.check models[3]! input4=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input5 : Chunk := ⟨339,
      wordBlock 18 60 0x540c750b1d45d0b6362e408ba2136e90eb9c4d8d936724d9d93c6a57591601d5ad316b5c5b18b312ecdc5b3749ced875344d520760add8d936712dad30d9943a8353c6e5651159545a5135371d952b6a8d2d418bba23ac6938464f0a5681dccd8b615ad857362852d0a4b5a92ee84d7914e1093c62558c5674a5a109695acc2b8e5024f0bb5281⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h5 : BetaIrreducible30Modes.m2446.check models[3]! input5=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input6 : Chunk := ⟨340,
      wordBlock 18 60 0xd6d2cb1aad45c4b6323664cdba339e28e9023a46932664dd253b61540cd575155dc558135656d660a5b18b312ecdc5b3749ced8750b3d44cf515bd45cf5749d9c2b69022d608d73339028ea0d3ac34eba5d5ccf5753dac74ea1a4e1193d615a07730a9d4a0f5303d8c0b63052d404d7113941538424f0a93c625a10b611d35e4d3c66558cf3281 ++
      wordBlock 18 2 0x5456d5b4b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h6 : BetaIrreducible30Modes.m2446.check models[3]! input6=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input7 : Chunk := ⟨341,
      wordBlock 18 60 0x4e058ba26396b33b66d9530b02e2d8d8ea0c4c0b936765891169425ad316b5c5b0b16c64cdc47374eced8750b3d446f5133d45cf5344d4dd35771d8d90b58236650e58239628e81c4f1b958145651352b1d5cccb42e2ee88d634cc2a7615ad8570b5012ee84d50135e45584359d29695accd98d7134f0b93c66558cd58445a1133361d4c075713⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h7 : BetaIrreducible30Modes.m2446.check models[3]! input7=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input8 : Chunk := ⟨342,
      wordBlock 18 54 0x2d8c8b7123664cdba44ed8557715604d5c5457191660acdc4b3749d44cf5749d5dc760addaa336b4c2d608d9943a834eb0d3ae955954ccd075371d952b6a8d4f585674c5a1173362d4c0f611ad856b615cd8a17668cd9d30b5a92ee84d791394153c2a4f589674ad4a13611d2d408d713558cd58445a111695c⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h8 : BetaIrreducible30Modes.m2446.check models[3]! input8=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input9 : Chunk := ⟨343,
      wordBlock 18 60 0x2dc48d91336e90dd94396b4e70a3ae30eba44ed8559435654d595b571515c645b19734a9cdc4b3716cdd273b61d42cf5133d456f5173d4ad35481d5d275771d827760add9217648dda468d73336650eb8d3ae753c6e55d4d57735a1735331d5acf5733d5d4f6a8d35e513d61d846b6302d9a30d50135c4538424f18b5284d5c4762845a1133361 ++
      wordBlock 18 5 0x354892f4b8eb0a4e504b711⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h9 : BetaIrreducible30Modes.m2446.check models[3]! input9=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input10 : Chunk := ⟨344,
      wordBlock 18 58 0x3b6b150312d8d8b7112f6a8dd943ae3139425654d5d64580756b4c5b0b7368ed42cf511bd44cf5173d4dd35481d644f60add92376b4cdad70d99439608e58a3a8353c26565115954d4dc756b3d5d2f654adaa34bba25a07730a9ccd8b5283d856b615cd8a14b4292d404bba135c453d6259d29695acc2bb3286d5c44d713ccc075713⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h10 : BetaIrreducible30Modes.m2446.check models[3]! input10=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input11 : Chunk := ⟨345,
      wordBlock 18 58 0x580b4b6323664cdba4396b53266540cd58135982b312ecdc4b3716cdd273b61d44cf5344d4dd35751d5dc76b4c2d608d99439028e58239628ea0d3ac34eba54f1b95944565516944ccd04b5062ee88eb1a4e1193d6159d31681dd4c0f615ad85736305d9d30b5a92ee84d7914e1093c2a59d29681ad8474b50235c4d3c66558cf5713⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h11 : BetaIrreducible30Modes.m2446.check models[3]! input11=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input12 : Chunk := ⟨346,
      wordBlock 18 56 0xcc4ab51712d8d8d99336e8ce5ad3a408ea0c4dd393b61575515d6458911660a5b1933711cdc4b3b61d42cf5133d4d135374da408b58239608e58a3a070ea0d3ac34eb8d3ae9559445a510bba24e1193d61559d330a9ccc0b611ad8573674c2d404d50135c4558435a06b3366d5c44d7934f0b93c66558cd6844d4a075713⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h12 : BetaIrreducible30Modes.m2446.check models[3]! input12=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input13 : Chunk := ⟨347,
      wordBlock 18 60 0xd55273542d45c75174d82b0b02e2d8d8dba43a831302e4ed855c54575916b4c5b0b16c65ccd1b3749d45cf52b4d5d475771d82b76364d9217648ddad30b58236650e58239628e81c3ae34eb9d3ae953c6e5584d5653560515944d4d075371d62136a8d2d0b8bba25a117615ad85736285d9a33668d2ee84d7913a871584359d293d665a1133361⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h13 : BetaIrreducible30Modes.m2446.check models[3]! input13=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input14 : Chunk := ⟨348,
      wordBlock 18 57 0xb6362e884bdaa36e90e70a39e28eb8c4c0b95033558455813571515c645b1933689cdc4b5133d4ad35481d5a2760add921769022d608d73336650e40a39608ea0d3ac34eb8d3ae953c265a17332a1d4ac4bba2cc2a73302d4c0f6305d9a33668d2d0a5681acc2bb5284d8474b50235c4cd7933ac753c2e558cd58445a1135281⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h14 : BetaIrreducible30Modes.m2446.check models[3]! input14=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input15 : Chunk := ⟨349,
      wordBlock 18 60 0x35844e9024c0b9374e558455953571515c64575515d645ad316c64cc4bb3689cdd3b5173d4d135364d52075689d82b76485d92376712da46b6b4c3584ce81c3a8353c6e5584d565355d4d59445655332a1d4ac75753daa34b42e4f0a5674c5a07730a9d846b615cd8a17668d3a87138424f18958435a10b30aeccd98b5023a8753c2e4f1996844 ++
      wordBlock 18 7 0xd813cc4d8d8142d8d8b9022e884d033⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h15 : BetaIrreducible30Modes.m2446.check models[3]! input15=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input16 : Chunk := ⟨0,
      wordBlock 18 47 0xa4c15260a134425b58a6f14b6954daa86d724b4b31408c50a31628c793461111854465511d6688a0622a18ab34942e26878c42b316ad181e4657926354a076223588bd64233930acaa19318c91c2c518ca1c2c8a864ab1d2ae94c5aa46571467351d2e1cae8735a22f1⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h16 : BetaIrreducible30Modes.m988.check models[3]! input16=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input17 : Chunk := ⟨1,
      wordBlock 18 52 0x26d90c7323282d2da584a12226088b822da590a024a1b93348ab9d31408c50a461511954474591d668a9962a8d8aa762aa5250b0942e256b0979025e509b1e2ae80c42b4657926704b1814c2b8687a423390bc8971626870c5a8470b14672872b222f090bc0aba5318cd181c470b9463351d2e1cd6⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h17 : BetaIrreducible30Modes.m988.check models[3]! input17=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input18 : Chunk := ⟨3,
      wordBlock 18 52 0x5354a4d9293340c5004a4612c2d51bc9484284a1a2ca58b3964cd231328c58a465511c664745a1c1688d8623a18aa762acd250b895ac25c409794268789b1e298d4ab18499c128194a07529594b1812d61519c2223590bca4ac825c58a6312a865467251d2a42f0316a9195c470ba1c2e8735a22f1⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h18 : BetaIrreducible30Modes.m988.check models[3]! input18=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input19 : Chunk := ⟨7,
      wordBlock 18 59 0xa50131620c73232d2d19504664127714b69548425256d4c6a84a1212f6876b222e08ad662b618b2b62da590a024cd22ae74c4ca314a8c68b31c2cc713461111994471591c66471b91d1688a0622b18a9962a8d256b0979025e509b1826c792670499d529594b5812d6190bca4a8892b224aca256a0971646561295890bc0aba551d2e1cd6⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h19 : BetaIrreducible30Modes.m988.check models[3]! input19=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input20 : Chunk := ⟨8,
      wordBlock 18 51 0x149432940527494b0b546f284a021b5c8b3964cd231628c68b31c2cc71331ccd195451dce1c1688e862a9d8aa962acd250b895ac25c409a1e26c60ab184607926354a065281d4b5812d618687a1ca8888d622f590bca4aca932aca6312a864aba1498c5295887350c5aa465711c2e51d2e1cd6⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h20 : BetaIrreducible30Modes.m988.check models[3]! input20=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input21 : Chunk := ⟨10,
      wordBlock 18 57 0x2126629414c488471b127495210d4daa86d722b598ad862da59282e4a1b31428c58a31a2cc78b31e4d1814465511c56471991c6e47599460b8705a228188ac62a25250b89710268789b18298d4c42b316ad181e498d529594b5812d6151d221ca8888d64232908cc9a1c2ac64c632470b12958518ca4a8b2ac74aba546571474b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h21 : BetaIrreducible30Modes.m988.check models[3]! input21=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input22 : Chunk := ⟨14,
      wordBlock 18 53 0x14daa641b99a646aa25aa996aa85c0337264dcb8ba407a905ea41ba90eea71b2a135a9326a4cda9416ada5b344acd2ab36a91814461511c56475591d665182d984466151985c6a875aa9d6aa95ab9da715a9c66b140ac50a498d52819706a92631518c94c2a642b9c073706aea11d465711c2e519cdaba5⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h22 : BetaIrreducible30Modes.m988.check models[3]! input22=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input23 : Chunk := ⟨15,
      wordBlock 18 51 0x12da57264290eea72b29daca9116a4c8a9402ada5b01aec4a8b34491814465511d164759998546617198846a975aa8d6ae769c66a74bac442b13aac50ab14a92670530ad91ac6a981aba0a74411c2c4b195467266641a075701ce911ea81d6c073b1321195c470b94633519cd474b6ae96a0f0⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h23 : BetaIrreducible30Modes.m988.check models[3]! input23=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input24 : Chunk := ⟨16,
      wordBlock 18 55 0x126c9b142d1d94476b1484072101c8837264290eea71529caca76529daca8076a4c9a9336a501ab396c12bb04cec440b1402c508b14a2c5a846111185446171477366151985c66211aa5d6aa75ab9d498d5281d4a5652d61519c1aa60a7442a119498c52c6572a2d1c2e51d2d91a866651aba5701c1c1a8a44629cd6⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h24 : BetaIrreducible30Modes.m988.check models[3]! input24=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input25 : Chunk := ⟨17,
      wordBlock 18 52 0x53649291851bc9484266d719ba46a461aa196aa25c8407264acd12b36a918d4465511c6e4745990686a875aaa5701a29caea73baa058b03a2c442b14292635499c128194a0752d61519c191ac706aaac60b01cac0f2498c5467251d29aba1a447aa0f5b1321195c470b99994701c29d16a81c2a118⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h25 : BetaIrreducible30Modes.m988.check models[3]! input25=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input26 : Chunk := ⟨18,
      wordBlock 18 53 0x11d604a10199106a101a8586a461aa896aa85c99372e2ea501a9416c4a8b34491c6e47459460b641a1915868561aa1d6ac75ab9da719ac068b11aac4eab142ac52a498d526704a07529594b1812d61519c14c2b706aac072465614672530a9ca8ba447aa11db13214633642a1aba5a44629cd6a745ac070⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h26 : BetaIrreducible30Modes.m988.check models[3]! input26=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input27 : Chunk := ⟨19,
      wordBlock 18 54 0x49d25906e66971ab596ae65c8437220dc992a417a9500a9326a500a9406c06bb12a2c500b33491814463511954470591c56471b91d665182d915866111985466171999c68261a158a715a9c66b16a92d60530ad91aca83c6a119b03c91c2c51d29aba1702adca8ba73511c2e518cd90a866651c0a8a4462a118⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h27 : BetaIrreducible30Modes.m988.check models[3]! input27=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input28 : Chunk := ⟨20,
      wordBlock 18 50 0x475911dac72e2e9c64a72b2a440a9416c02bb00cec133b344918d466151988466271aa5d6aa75ab9da46a2a058b140ac50ab14a92635499c1281d4a5652d61519c190ac6a981ca88a83c6ac604b195463251d294c2a66641a0756ae85c1aba7352a11d465714633646a19994681c1c070⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h28 : BetaIrreducible30Modes.m988.check models[3]! input28=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input29 : Chunk := ⟨21,
      wordBlock 18 52 0x4765146f26ad65c99072d2e9c6ca76b2a4c8a9406ada5b04aec4a8b34491c6e47459477366111989c66671a1586aa369c66a73ba9d2eb06a2c442b13aac50a499c129594b58546706a981aba072a229d10a8466c0f24b1954672681d5c0aba447aa07551d2d91a866651aba5706a29118a735aa118⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h29 : BetaIrreducible30Modes.m988.check models[3]! input29=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

theorem span2446 : BetaIrreducible30Modes.m2446.Ranked models[3]! BetaPrefixes.p331 120 136 :=
  (((((ModeRow.Ranked.leaf (j:=120) (ids:=BetaPrefixes.p331) input0 (by decide +kernel) h0).append (ModeRow.Ranked.leaf (j:=121) (ids:=BetaPrefixes.p331) input1 (by decide +kernel) h1)).append ((ModeRow.Ranked.leaf (j:=122) (ids:=BetaPrefixes.p331) input2 (by decide +kernel) h2).append (ModeRow.Ranked.leaf (j:=123) (ids:=BetaPrefixes.p331) input3 (by decide +kernel) h3))).append (((ModeRow.Ranked.leaf (j:=124) (ids:=BetaPrefixes.p331) input4 (by decide +kernel) h4).append (ModeRow.Ranked.leaf (j:=125) (ids:=BetaPrefixes.p331) input5 (by decide +kernel) h5)).append ((ModeRow.Ranked.leaf (j:=126) (ids:=BetaPrefixes.p331) input6 (by decide +kernel) h6).append (ModeRow.Ranked.leaf (j:=127) (ids:=BetaPrefixes.p331) input7 (by decide +kernel) h7)))).append ((((ModeRow.Ranked.leaf (j:=128) (ids:=BetaPrefixes.p331) input8 (by decide +kernel) h8).append (ModeRow.Ranked.leaf (j:=129) (ids:=BetaPrefixes.p331) input9 (by decide +kernel) h9)).append ((ModeRow.Ranked.leaf (j:=130) (ids:=BetaPrefixes.p331) input10 (by decide +kernel) h10).append (ModeRow.Ranked.leaf (j:=131) (ids:=BetaPrefixes.p331) input11 (by decide +kernel) h11))).append (((ModeRow.Ranked.leaf (j:=132) (ids:=BetaPrefixes.p331) input12 (by decide +kernel) h12).append (ModeRow.Ranked.leaf (j:=133) (ids:=BetaPrefixes.p331) input13 (by decide +kernel) h13)).append ((ModeRow.Ranked.leaf (j:=134) (ids:=BetaPrefixes.p331) input14 (by decide +kernel) h14).append (ModeRow.Ranked.leaf (j:=135) (ids:=BetaPrefixes.p331) input15 (by decide +kernel) h15)))))

theorem span988 : BetaIrreducible30Modes.m988.Ranked models[3]! BetaPrefixes.p331 0 14 :=
  ((((ModeRow.Ranked.leaf (j:=0) (ids:=BetaPrefixes.p331) input16 (by decide +kernel) h16).append ((ModeRow.Ranked.leaf (j:=1) (ids:=BetaPrefixes.p331) input17 (by decide +kernel) h17).append (ModeRow.Ranked.leaf (j:=2) (ids:=BetaPrefixes.p331) input18 (by decide +kernel) h18))).append (((ModeRow.Ranked.leaf (j:=3) (ids:=BetaPrefixes.p331) input19 (by decide +kernel) h19).append (ModeRow.Ranked.leaf (j:=4) (ids:=BetaPrefixes.p331) input20 (by decide +kernel) h20)).append ((ModeRow.Ranked.leaf (j:=5) (ids:=BetaPrefixes.p331) input21 (by decide +kernel) h21).append (ModeRow.Ranked.leaf (j:=6) (ids:=BetaPrefixes.p331) input22 (by decide +kernel) h22)))).append (((ModeRow.Ranked.leaf (j:=7) (ids:=BetaPrefixes.p331) input23 (by decide +kernel) h23).append ((ModeRow.Ranked.leaf (j:=8) (ids:=BetaPrefixes.p331) input24 (by decide +kernel) h24).append (ModeRow.Ranked.leaf (j:=9) (ids:=BetaPrefixes.p331) input25 (by decide +kernel) h25))).append (((ModeRow.Ranked.leaf (j:=10) (ids:=BetaPrefixes.p331) input26 (by decide +kernel) h26).append (ModeRow.Ranked.leaf (j:=11) (ids:=BetaPrefixes.p331) input27 (by decide +kernel) h27)).append ((ModeRow.Ranked.leaf (j:=12) (ids:=BetaPrefixes.p331) input28 (by decide +kernel) h28).append (ModeRow.Ranked.leaf (j:=13) (ids:=BetaPrefixes.p331) input29 (by decide +kernel) h29)))))


end Seven.GateBits.BetaIrreducible30Rows4
