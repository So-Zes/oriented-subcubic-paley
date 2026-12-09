module

public import Draft.Core.GateRowsData.Suffix21221
public import Draft.Core.GateRowsData.Suffix32111
public import Draft.Core.GateRankedSpan
public import Draft.Core.GateRowsData.BetaIrreducible29Modes
public import Draft.Core.GateRowsData.BetaPrefixLists

@[expose] public section

/-! # Scalar-representative centre-word blocks -/

namespace Seven.GateBits.BetaIrreducible29Rows19

def input0 : Chunk := ⟨346,
      wordBlock 18 59 0xda1e4f6956dadd45795846ccc14b5ad2d8d8da1c36c6cdba3394013676559d968435b0a96c2dd41cf5244d4c035364d5d27615bd8910bba5396a9674bcc2a36158d9a2cb42e2ee88d6343ac693846558d330a9ccc0b5283d846b615cd8c0b63052d404d50135c44ea1c5a06b3366d5c44b42a39408ea1d561116844cca073301d4a075713⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h0 : BetaIrreducible29Modes.m1060.check models[3]! input0=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input1 : Chunk := ⟨347,
      wordBlock 18 60 0x5b6b4d4845611b3285d490cbb613686d36364d9d93c6555e455840573515d945a10168435b5933266cca035033d41cf515bd48d357492ee94e4ca39528e5aa3aa34eba556571674bcc2a35361d9d2cb42e2ee8938464f585563459d333362d856b615cd8a17668d2d6a4bba135e453d625610d674a5a56b5284d8a13674a358cd58445a1133361⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h1 : BetaIrreducible29Modes.m1060.check models[3]! input1=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input2 : Chunk := ⟨348,
      wordBlock 18 60 0x5b6ace5ab5b0acd6d6cdbdb56d6cc8c4d4843940f63032d204b5052d8c4d6d136c6ce4cd3a864ea8c4d8d938404e4093c6555b45581b5664d5c64576516c2d5b193302ed446f5280d4a1b611bd9a24bba5396a8ea8d5665330a82d0b8bba23540cd7943ac693c29cc2a73302d4c0f611ad8c0b6305d9a33668d2d0a5681a2d408d6335a1133281⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h2 : BetaIrreducible29Modes.m1060.check models[3]! input2=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input3 : Chunk := ⟨349,
      wordBlock 18 56 0xcc0d730f54d8d762432d2173285d4570b42d2d204b6312d8d8d63635c58da1b368713840561016c2d5b59330adccd933712cdd3b5073d48d35244d49d35286d4c035306d5c4b615b39328ea8d3ab35674bd4bc76118d9d2d3c295a077611ad8a1763022d0a53c625610d6842cc2b8b502358cd3c66561116844cca075281⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h3 : BetaIrreducible29Modes.m1060.check models[3]! input3=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input4 : Chunk := ⟨0,
      wordBlock 18 60 0x930b24cac250b895ac256b497122686c9b18298d4a6362ac60ab1b2ae90c42b310b4c5ad4606d181e4656d2636499c1281d4a565295b4b1912d61519d94749530b61a1b872a21cad8734a2235888da22f6908ce42f290bda4a8992b2a4cad256a8971326874a633498cd2c66530ba1a1d90bc64c2e2a874aba546571463351d2e1c2e8735a22f1 ++
      wordBlock 18 32 0x2a46d4276852b497954b58e4ace24460942925e44999426c64a1182a4691b59481c12361499c9281a4a5692d62501c14274842a214a985b4626f2902a2423490bd244ca92a324acc⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h4 : BetaIrreducible29Modes.m2356.check models[3]! input4=true := by
  apply ModeRow.check_shared (columns := Suffix21221.fits)
  all_goals decide +kernel

def input5 : Chunk := ⟨1,
      wordBlock 18 60 0x499c9295a4b189427452d3194a96b689c274716aa96d1a8bc6a6f2b09d1181b460791c2d498d52636499c129594a56d2c644b5854670519d94749530b599926a981aa646ae91c1aa72a21ca89a446e9cd2a7442a076a846ec076b132526334a5712c66530b990a96ae89ca8da846aac6646571463351d2d90a866651aba5a44629cd6a81c2c4ca ++
      wordBlock 18 30 0x4a996c67368e91a3a5709dac276b133599916a98a9713b133194a8689c1c1ab72a2e96d6a7352a075a83d6ac65b09c1181d499d199956a99a9d13b13391b5948d852632⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h5 : BetaIrreducible29Modes.m2356.check models[3]! input5=true := by
  apply ModeRow.check_shared (columns := Suffix21221.fits)
  all_goals decide +kernel

def input6 : Chunk := ⟨3,
      wordBlock 18 60 0x932b2a6f2aa46ac274056b015ad06358195b08d9023a40a564295b10bd845491152c45ad8686e1a1e872a21cd2888d6223688bda423690bca4a8992b2a4c2d932a2911ba734a9d12a81daa0f6a846eac64b01dac0f2b132418d10656422f20a57042f1115321a1d873464a8da7346a11aab19ac0740657023611132a1c2e8735a2a1da4462a070 ++
      wordBlock 18 34 0x11336442ba646ea91ba63469d11900ce42f092a2e4c2aa6462a075a83d6a270ab196c0730665423631133a2233a744ec4ce09bc82ba512d3210a8852a616d18686626f2902a242f492a324acc⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h6 : BetaIrreducible29Modes.m2356.check models[3]! input6=true := by
  apply ModeRow.check_shared (columns := Suffix21221.fits)
  all_goals decide +kernel

def input7 : Chunk := ⟨7,
      wordBlock 18 60 0xc8d8f468d652a5c274716a9cdaca5b46a2f1aa46ac274c65731b59ca46990ad646b5a0766a981aa64701d9c0ad706aa911ba74429d12a81daa0f1a846ec076b03cac4c9c42b7111bc45731712c8567215bc8d9340add1a234689642a5c07472a369cd1a83caac66b01d310a9c5c4f211ad1d3190a866651aba5701c1c0a8a735ac4cac8d87474b ++
      wordBlock 18 46 0x652b59993709d9c5ad732b6a2f6a99daa91bb09dac4cdc52b7195bc6c6f2366ca46da3a2a63469d11c65672362cac6b454cd1a3194a86ae85ada5709c1c4a8736aa96d6a7352a918b01cec270c42bb14a8c6d73211dc8d832918d1d2b4b4b66655aa66a744ec4ce⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h7 : BetaIrreducible29Modes.m2356.check models[3]! input7=true := by
  apply ModeRow.check_shared (columns := Suffix21221.fits)
  all_goals decide +kernel

def input8 : Chunk := ⟨8,
      wordBlock 18 60 0xd2d3015ac056b418d206358195b08e9023a50a56c42f210bd845491152c45ad8686e1a1e872a21cad8734a2235888da22f6908ce42f290bda4a8892a264aca930b710adc446f115cc5c43211bc8567215bc8d9340add1a234689056a818d10a570454c868764a8d930bb17130665022f108d8445aa870ba1cd688bc62a1dc42a32118d02a3474b ++
      wordBlock 18 38 0x6d78195e08bd714adc646c16d608e8045a890bc244a8c447b115ec64631b5cc8d8329180665423631133b468d05b441b5909bc82ba50b6884b4c852a616d189bca42f4918ce4a8c92b324c2c932b314a9c6d67291a⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h8 : BetaIrreducible29Modes.m2356.check models[3]! input8=true := by
  apply ModeRow.check_shared (columns := Suffix21221.fits)
  all_goals decide +kernel

def input9 : Chunk := ⟨10,
      wordBlock 18 60 0x509d14b4c530b314a9ca46b4b4c250b895ac256b4971025c48979225e509a1e26c609b1b298d8ab182ac6cc42b310b4c5ad318d9181b460792635498d926704a06d29594a56d2d61518d94670530ad4c2dc42b7111bc4573211bc85672364d02b74688d1a249713298ccab1a316b119594a571474c2a874aba5316a9474bc42a32361d02a3474b ++
      wordBlock 18 38 0x274592235501d94276c646b2366c8d8b40ac498c54270519c9474a530ab111ec457b1716c64632360d1d28979526c68c42e460752674c857340a9d1a349791266509a192a468cdac46d652632499c9295a4b1892d62⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h9 : BetaIrreducible29Modes.m2356.check models[3]! input9=true := by
  apply ModeRow.check_shared (columns := Suffix21221.fits)
  all_goals decide +kernel

def input10 : Chunk := ⟨14,
      wordBlock 18 60 0x540d562468c0ae54859807a64ca99b38b5002ee88bba435400d50339400ea1b3ac68eb1b4e10138464f0b53c644f5855636559d1584059d25674c5a075695b8ca023ca98f2b6523394a0252f69734a62809ab28b42b2d40cd502358d538444f0ad681e948d65cd698a066a1e2d408b5aa35c4ce5023a8753c66558cd58445a11232818f0ba6a8d ++
      wordBlock 18 21 0xe91a58911674a8f0aa548195bc65cd49ab30eb18559c158468ca163ca82e40cd03536650dd9538079302b4cd853b63⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h10 : BetaIrreducible29Modes.m2356.check models[3]! input10=true := by
  apply ModeRow.check_shared (columns := Suffix21221.fits)
  all_goals decide +kernel

def input11 : Chunk := ⟨15,
      wordBlock 18 60 0xb5c4edcd5b7456e11eb89193c2d4f5853d64558d95674559d9674959d3168406c2a5b0ad6c6a9b8406e119b8806e205ba666ee89bba4741d1d07676101d88176649e8807aa26b440ad402d0f1b5112d500b744add13b846ee444b9326e5004f0ad563559d2d681e6c2a1bba5741c1d885ad40ed070b8462e4464f0b93c665a111d9947aa36b502 ++
      wordBlock 18 13 0x1e244b9b29ea884cd85674e5a875bba374a05e246b41d6d0f5b4bc6d505⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h11 : BetaIrreducible29Modes.m2356.check models[3]! input11=true := by
  apply ModeRow.check_shared (columns := Suffix21221.fits)
  all_goals decide +kernel

def input12 : Chunk := ⟨17,
      wordBlock 18 60 0xb41d6d0f5b5116d713b6112dcd5b7456e11eb9b3ae8440cd9033a20d6b452f61634458d21664864c919524695b8ca023ca98f2b652f6973465cd298a0262859a86e6ac99ab2ab440ad402bc64b41dad0f1b5102d444b540edcd2b744ee11ab846ee4c90cd8c59951933a3c2b9735a62819a87ad070b540ae1180d6a859941a5723281ad40abc66 ++
      wordBlock 18 17 0x2302e948d2bc62b5bc6dcd4b84763ca8af182dd100ed8c66ce8c0ae5035958ce5cd599b3ab903⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h12 : BetaIrreducible29Modes.m2356.check models[3]! input12=true := by
  apply ModeRow.check_shared (columns := Suffix21221.fits)
  all_goals decide +kernel

def input13 : Chunk := ⟨21,
      wordBlock 18 60 0x6c2a5b0ad6c6a9b8406e119b8816ee89bba4741d9d84076201d9927a101e8807a215ea89ad102b446ad402bc64b41d2d076b43c6d444b5402d503b734ae444b932730adccd935280d4c035303d5c4b615bd85736280d8a176302d9d25b0a86e111d07076215d9957a11ad070b735ae118b933b30a8ccc0f528576111e844ad40ae4caccd875281 ++
      wordBlock 18 19 0x1bdaab5bc6e505ccc1b5711dad71bba3ae40edcd5b7456e246cc2af3b63d5217615ed8a1b6306d9a3b674e⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h13 : BetaIrreducible29Modes.m2356.check models[3]! input13=true := by
  apply ModeRow.check_shared (columns := Suffix21221.fits)
  all_goals decide +kernel

def input14 : Chunk := ⟨22,
      wordBlock 18 60 0x8c0ae50359521656339735666cecd40b3903d5217615ed940b668ed9d3833640ce8833a40d6b452f61634458d219324654c8f0b63ca9948ce523694a0262809a86e6acacc2b73280ccc0b5300d4c0f5712d846f615cd8a176302d9a376749d9d3033631665464ce8f0ae52359735a62819a87b30a8d846033610d6a852f116650695c8ca063c2e ++
      wordBlock 18 27 0x33b64d5c57588515bc6302e9520656f198a126a8ccc2bb3306ccd9b3902ced875481d5c47691adad7035ac1952e32858f2a33285d5c4366880ed8c5d95⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h14 : BetaIrreducible29Modes.m2356.check models[3]! input14=true := by
  apply ModeRow.check_shared (columns := Suffix21221.fits)
  all_goals decide +kernel

def input15 : Chunk := ⟨24,
      wordBlock 18 60 0xd8c1b668edaa34b42e2d400b5ad2ee88bba435400d503358d8d71235e48d79439400eb1a3ac6d38404e1193c2d4f1913d61559d9584059d25681b5a0756840cc2b73302ccd935280d4c03611ad856f615cd8a036285d9a276749d9d30b5032ee94d6353a8793844558d5674b5a11b30a8ccc0f5285d8460b502358ccd7133a8753c66561116844 ++
      wordBlock 18 27 0xd71135e44dd944f58956315a56b30aeccc1b3902ced875711dad70eb18559c158462c0acd03536651302b4ed8d50355807b30abced8f5485d847b615e⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h15 : BetaIrreducible29Modes.m2356.check models[3]! input15=true := by
  apply ModeRow.check_shared (columns := Suffix21221.fits)
  all_goals decide +kernel

def input16 : Chunk := ⟨0,
      wordBlock 18 60 0x256b4971025c48979225e509a1e26c609b1b298d8ab182ac6cc42d316b4c6364606d195b498d926764a06d281d4a565295b4b1912d614b5914670519d947498686e1ca8872b622f68a86e42f692a264aca932a24cad25c4caba2316b126334b199474c868761cd188bca4a8d930b8aa1d2ae94c5aa318cd195c470b9463351d2e1c2e8735a22f1 ++
      wordBlock 18 44 0x31339199588d8cc68b4745a2a6526c78aba0499d54748873424cab298c52631530aa1a1c86d71281e870ae4235252a49a1926c649b5931328cb4c45b45267249bc9281a4a469295a4b6894dac868661b5988d862da2909d24acc92d324cac936b0942d⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h16 : BetaIrreducible29Modes.m898.check models[3]! input16=true := by
  apply ModeRow.check_shared (columns := Suffix21221.fits)
  all_goals decide +kernel

theorem span1060 : BetaIrreducible29Modes.m1060.Ranked models[3]! BetaPrefixes.p331 132 136 :=
  (((ModeRow.Ranked.leaf (j:=132) (ids:=BetaPrefixes.p331) input0 (by decide +kernel) h0).append (ModeRow.Ranked.leaf (j:=133) (ids:=BetaPrefixes.p331) input1 (by decide +kernel) h1)).append ((ModeRow.Ranked.leaf (j:=134) (ids:=BetaPrefixes.p331) input2 (by decide +kernel) h2).append (ModeRow.Ranked.leaf (j:=135) (ids:=BetaPrefixes.p331) input3 (by decide +kernel) h3)))

theorem span2356 : BetaIrreducible29Modes.m2356.Ranked models[3]! BetaPrefixes.p33 0 12 :=
  ((((ModeRow.Ranked.leaf (j:=0) (ids:=BetaPrefixes.p33) input4 (by decide +kernel) h4).append ((ModeRow.Ranked.leaf (j:=1) (ids:=BetaPrefixes.p33) input5 (by decide +kernel) h5).append (ModeRow.Ranked.leaf (j:=2) (ids:=BetaPrefixes.p33) input6 (by decide +kernel) h6))).append ((ModeRow.Ranked.leaf (j:=3) (ids:=BetaPrefixes.p33) input7 (by decide +kernel) h7).append ((ModeRow.Ranked.leaf (j:=4) (ids:=BetaPrefixes.p33) input8 (by decide +kernel) h8).append (ModeRow.Ranked.leaf (j:=5) (ids:=BetaPrefixes.p33) input9 (by decide +kernel) h9)))).append (((ModeRow.Ranked.leaf (j:=6) (ids:=BetaPrefixes.p33) input10 (by decide +kernel) h10).append ((ModeRow.Ranked.leaf (j:=7) (ids:=BetaPrefixes.p33) input11 (by decide +kernel) h11).append (ModeRow.Ranked.leaf (j:=8) (ids:=BetaPrefixes.p33) input12 (by decide +kernel) h12))).append ((ModeRow.Ranked.leaf (j:=9) (ids:=BetaPrefixes.p33) input13 (by decide +kernel) h13).append ((ModeRow.Ranked.leaf (j:=10) (ids:=BetaPrefixes.p33) input14 (by decide +kernel) h14).append (ModeRow.Ranked.leaf (j:=11) (ids:=BetaPrefixes.p33) input15 (by decide +kernel) h15)))))

theorem span898 : BetaIrreducible29Modes.m898.Ranked models[3]! BetaPrefixes.p33 0 1 :=
  (ModeRow.Ranked.leaf (j:=0) (ids:=BetaPrefixes.p33) input16 (by decide +kernel) h16)


end Seven.GateBits.BetaIrreducible29Rows19
