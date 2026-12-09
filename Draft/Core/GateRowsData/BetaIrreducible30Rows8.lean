module

public import Draft.Core.GateRowsData.Suffix32111
public import Draft.Core.GateRankedSpan
public import Draft.Core.GateRowsData.BetaIrreducible30Modes
public import Draft.Core.GateRowsData.BetaPrefixLists

@[expose] public section

/-! # Scalar-representative centre-word blocks -/

namespace Seven.GateBits.BetaIrreducible30Rows8

def input0 : Chunk := ⟨297,
      wordBlock 18 52 0x7a46add94b8076ed12cc4bb5374d5bc75749d5d476364d9b2b67127a571ea1daf45b3341d4ac5b1a96e219ba626e999bba276205d9917a216b506b43c6d0f4b7346e11acc2a73362d846b615cd8a17668dd9d31b0ae6e109e842af18adcd4b933730aecca19d9947aa36b442ad40ae4caccd875281⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h0 : BetaIrreducible30Modes.m988.check models[3]! input0=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input1 : Chunk := ⟨301,
      wordBlock 18 45 0x2b0f6d456f60ad7a671eb9d7ae96b52aaf35abce6d4dc7574bd5d4db0a96e205ba626e999d074b41d2dd11b744f30a9d846b6302d9a33668d6e109d8837aa32b501af18ad501b91173306d4a135711d8a11d84476651e844ad10abc66b910ae4cab940b3361⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h1 : BetaIrreducible30Modes.m988.check models[3]! input1=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input2 : Chunk := ⟨302,
      wordBlock 18 53 0x1eb8cb5206e485b9237302ecdc475133d4d9360add8d136364d9b29d9847a571e99cad30ab5aaaf35abce6af3bae4c2d48c752b1d5a2f56b3d5d2db1a96c6a9b8866ee89d88176646d0f1b43d2dd11b744f30a9ccd8b5283d4c0f615ad85736285ad406d501b7352e4cdcca1b571176651ea8db932b3361⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h2 : BetaIrreducible30Modes.m988.check models[3]! input2=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input3 : Chunk := ⟨304,
      wordBlock 18 53 0x1dba3786b5e9927ad31eb5cad4a6bda2af6aaed12cdc4b515bd4d936244d8d91e81c7a571ea1d7ae35eba5ad0aabc2eb942b52b1d4dc756b3d5d2f57736c2a5b8466e205ba666ee89d074b510edd11b744ee11ab91135283741cdd8437664eb501b8476e505ccd9b571176111e844af19b3301ccd875281⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h3 : BetaIrreducible30Modes.m988.check models[3]! input3=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input4 : Chunk := ⟨308,
      wordBlock 18 50 0x96b265c14cdc4b5244d4d135364d5ac756d1d82b763640cb8435020d60859441655065021962868448c88632c18f09a3ca69aa775633d5d4f577316344654c9734730a9d4c0f611ad85736302d8c17668dd9d3033661664c64cd8ca1a5234ccd98695c8ca063c2e94a066a1d9ab375713⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h4 : BetaIrreducible30Modes.m988.check models[3]! input4=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input5 : Chunk := ⟨309,
      wordBlock 18 60 0x9704f5243d4d0f5363d891438d21610c594318910691a8f18a5a1b96a325d94989126cad9b34b312ecc99b3712cdc5b374ed456f5173d4d93609dd82b76364d9c2b67120d10834c20d3a835021621059441661064421a11069441a610699c8f09a3c668f35a3ce6d58cf5753948ce62859ab2b3302d8573668dd9d303366948d33306166526a8d ++
      wordBlock 18 1 0x554b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h5 : BetaIrreducible30Modes.m988.check models[3]! input5=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input6 : Chunk := ⟨310,
      wordBlock 18 56 0x9704454c91550455491644c64c519614658d8c8da527496a2e5d94989126c2d9b2b66cd5cc0bb3711cdd275133d456f5173d4ad35631d807760add891053011611059841a110699c8f09a3ca68f35a3ce69aa77568bd5d4c58d1cc2a7668d1933632869aa3330aecca1b62840cd863c2e8f2ba52319a8766acdcca073301⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h6 : BetaIrreducible30Modes.m988.check models[3]! input6=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input7 : Chunk := ⟨311,
      wordBlock 18 54 0x153263da296a265acc976526cadcdc4b3716d4dd35631d5ac756f1d5d275751d9c4834420d30835020d50835821910865021960868c41a610699c8f09a3c668f358336216647611ad856b615cd8a176302d9a37674c0d6a452f4973526acccc2bb3286ccc1852f11665064ca1a57232818f0ba52819a8766a8d⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h7 : BetaIrreducible30Modes.m988.check models[3]! input7=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input8 : Chunk := ⟨312,
      wordBlock 18 58 0x1a6763ba21550455491650c65851963469021a46869821a66a32668ea863c228f68a3daa9686e5a8996a2e6c2dcc4bb3266cda273712cdd275033d44cf515bd45cf5749d5dc7601d0cc0434420d408358214c0464c21940a3c668f39a3cee9a837568bd5ccf57538f2a66acad846b6302d8c145993d5c4433610d6a864ca94a066a1d⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h8 : BetaIrreducible30Modes.m988.check models[3]! input8=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input9 : Chunk := ⟨313,
      wordBlock 18 48 0x8f6aa5a8b98b133711d42cf511bd891363440d30834ea0d60853011651059841960868448f09a3c66d58cf5673d5a2f5733d5d4c64cc195323ca9973466acad4c0f615ad8573674c0cd9835a91a56a5cd49a8726accccd9b57110cd8435aa1665064ca1952a328194a073281⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h9 : BetaIrreducible30Modes.m988.check models[3]! input9=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input10 : Chunk := ⟨314,
      wordBlock 18 49 0x25acc976526cac9b2b73712d40cf511bd5bc75749d5d4757710d30835821611058841661064c21a31069848ce8652c1ccd0433620ce8864cc98a166acaccc0b5303d846b615ad8c17668cd9a3435a914bd059931a56a3c2a94a126a8c9ab33611dd9d2833611665064ca9a8775713⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h10 : BetaIrreducible30Modes.m988.check models[3]! input10=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input11 : Chunk := ⟨315,
      wordBlock 18 56 0x9ae9432f60e348591318e9065ad1a46a32668ea863b618f38a5244949d25a8b96a325d9498913312ecdc473712d44cf515bd45cf5274d4ad35751d82776244d9c2834420d308350214c0458841910868441a67232a18f19a3cd68f39a3cee9aa77568b9ab2b30a9d846b668d9aa3357110cd8459941932a3281cca075713⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h11 : BetaIrreducible30Modes.m988.check models[3]! input11=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input12 : Chunk := ⟨316,
      wordBlock 18 48 0x96a2e6cadcdc475374d807434c20d50835821661064c21960868c41a6123c268f29b568bd5ccf574bd5dcc3362195325cd198a175303d856b615cd8a17668d14bd0695a973526acccc2bb3286d5c47674a0cd8435aa14bc459941932a32818f0ba528194bc66a1d9aa375713⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h12 : BetaIrreducible30Modes.m988.check models[3]! input12=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input13 : Chunk := ⟨317,
      wordBlock 18 50 0x96b325d94cc99b3712cdc5b5033d44cf56f1d5d4766ca0d10834ea0d408354214dc453811651064c21960869441a610699c8ce863c669a8373341d4d0756330cd8858d1193325cd19ab2b611ad857363050d6a452f41664c695a8f0aa52f49ab333306d9d2833611635059949a8775713⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h13 : BetaIrreducible30Modes.m988.check models[3]! input13=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input14 : Chunk := ⟨318,
      wordBlock 18 57 0x548119634699a8ed863da28f6aa5c14989126b5c9b0b7302eccd1b3712cdd3b50b3d456f5344d4dd35751d89136364d9c2835020d60853011611059541940865821a11232a18f09a3c668f59a6a0dd58cf568bd5ccf57738f2a6523394a0f30a9d4c0f611ad8c0b63050cd985993948d35711d847435aa8ca066a1dcca073361⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h14 : BetaIrreducible30Modes.m988.check models[3]! input14=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input15 : Chunk := ⟨319,
      wordBlock 18 55 0x35613153263da29686e5d949b2b66cd2cc0bb63640d30834ea0d50835821621059441661065821a31069841a67233a18f09a3c668f59b5341d58cf5673d5d2f575316646523397347615ad8a17668cd9a37674c0cd9852f41a56a52349735262849aa326accccd9b52840cd8433a114bc464ca19528695c8f0ba52f1⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h15 : BetaIrreducible30Modes.m988.check models[3]! input15=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input16 : Chunk := ⟨320,
      wordBlock 18 48 0x949d25ac9976526cd5cdc4b5033d4ad35689d5b47601dd891032e10d408584416210598419408658a1a11068841a610699c8c88632c18f09a3ca68f39a6a9d0ce8a5cd1ccc0b5303d846b6305d9a33668d1664c64cd8f0aa52849aa3330ae0d6a859948ca066a1d9ab375713⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h16 : BetaIrreducible30Modes.m988.check models[3]! input16=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input17 : Chunk := ⟨321,
      wordBlock 18 59 0x54c98f38a5a8996b266cd5cdc4b3716d456f5244d4d135364d4dd356b1d5bc76244d9c2b67120cb8434420d3a835021611059441910864c21940a32218cb063c268f19a3ca68f59a52c1d58cf5673d5d2f575316344654c8f2a66285d846b615cd8a17668d0cd9864cd8ca1a6a1ccca1b336614bc464ca1a5723c2e94a066a1d9aa366acd⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h17 : BetaIrreducible30Modes.m988.check models[3]! input17=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input18 : Chunk := ⟨336,
      wordBlock 18 50 0x4f398ba214d9d93daa575933712cdd3b5244d49d35344d4dd356f1d82b7636439028e58239628eacd3ac34eba55605159445a5135231d4ac4bba2d4c0f615cd8c17668d2d0a4d631394153c2a558c558435a06b3286ccd9b611d2d0a8d63335c4cea1d4f19958445a1133281d4a075713⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h18 : BetaIrreducible30Modes.m988.check models[3]! input18=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input19 : Chunk := ⟨337,
      wordBlock 18 59 0xba2635210e5acd490f5343d4d8cb63636e90e5ad39b28ea8c3ae316c65cc4bb3266cdc4b374ed40cf5073d456f5364d82b76244d8d9366ca2d4a8e4ca39428ea8d3ae9556135594d5753560515854565115954566516944d59cf57532d418d794ccc0b611ad85736285d9a34ea1c4f18958435a10b3306ccd98b5024f0b93c664f5995633⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h19 : BetaIrreducible30Modes.m988.check models[3]! input19=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input20 : Chunk := ⟨338,
      wordBlock 18 60 0xcc8993cd62d218b4ae2e898d4832dc44ba212ed84e40d39234e4cd39634e5ad3aa30eb8c3ae91374955b4559135650d5953571515c645b197511bd44cf515bd45cf5274d5b47601dd82b4ea0d3ae34eb9d4f09957535665332a1d48c752f1d5a2f57332d0b93d615a077668cd9a34b4292d404d631cc2bb3286d4a1362844f0b958445a1135301⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h20 : BetaIrreducible30Modes.m988.check models[3]! input20=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input21 : Chunk := ⟨339,
      wordBlock 18 58 0x56044b6362e884d48136e90e4854d8d956d155e455d645b1896d64cc4bb52f4d4d935374d5b47609dd82b763642d608e58239628ea0d563515944566516944ccd075231d4ac4b42e2d418d7943ac6938464f585674c5a07730a9d846b615ad85736302d9a34b4292d6a4bba1358c53d625a10b30aeccc18b5aa394093c66cca075281⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h21 : BetaIrreducible30Modes.m988.check models[3]! input21=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input22 : Chunk := ⟨340,
      wordBlock 18 58 0x36a2cdb0b2e888d48136e8ce6ca4dd253c224f68958135654d59935b0b73266cdc4b3749d40cf50b3d446f5133d456f5173d9b2b670a39028e4ca39608ea0d3ae353c6e55e4f5733d5d4cbba24e1193d615a07730a9d4c0f6302d8c14b50135c44e5054e109681a5a10b3306d8474b42a2d408b5aa35c4cea1d4f19b3301ccd875281⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h22 : BetaIrreducible30Modes.m988.check models[3]! input22=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input23 : Chunk := ⟨341,
      wordBlock 18 53 0xea0c3ab316c2c5b1933266cdc475133d456f5173d49d352f4d4d936244d8d136364d9b28b58239328e54a396293c6e5584d56535605158d4565115954566516944d4ac4bba235e51384659d3330a9d8568b5a92ee84d5014f589584359d29695accd9b57112d6a8d6334f59958445a1133281d4a075713⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h23 : BetaIrreducible30Modes.m988.check models[3]! input23=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input24 : Chunk := ⟨342,
      wordBlock 18 57 0x360ac3ab313c225604d5c64575915d945a50b3712d40cf52b4d4d9356f1d5d4760ad2d608e4ca39608ea0d3aa34eb8d55e4d5944566533341d4bc753413a8693d61559d1681d5a1173302ccd8b5303d856b6305d9a33668dd9d30b5a92ee84d791394153d625a56b5284d8477674a2d0a8b502358ccd713558cd6844ccd875713⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h24 : BetaIrreducible30Modes.m988.check models[3]! input24=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input25 : Chunk := ⟨343,
      wordBlock 18 56 0x35204dba439b28eb8c3ae9137495644d59435654d595b571515c645a409691a5b1973266cdc473716d42cf5133d456f5173d49d35749d5d475771d82b76244d9b28b52a39328e50a3aa34eb9d55d2d575356651685cd5a2f5733d5d4d3d61cc2a7611ad8c0b668c2d404d7114e1093c62d8a10d7135a1133281ccd875281⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h25 : BetaIrreducible30Modes.m988.check models[3]! input25=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input26 : Chunk := ⟨344,
      wordBlock 18 52 0x5a61158112dc44e4853ae313da24f6a959135759166ca5b0b56d64d42cf52f4d4d93609dd8d90b58239328e54a39608e58a3aa353c26563515944566535231d5a2f57533540d3d6159d31681dccd8b5283d4c0f615cd8a17674c2d0a4b501358c53d62cc2bb3286d5c44b5aa35c4cea1dccc073361⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h26 : BetaIrreducible30Modes.m988.check models[3]! input26=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input27 : Chunk := ⟨345,
      wordBlock 18 55 0x157915604d5d645a5096c2dcc99b3712cdc5b5033d4bd35344d4d9356f1d5d4766ca2d608e40a39528e5823a834eb0d3ae34eba555e4d58d4565115994ccd0752f1d4d0757334f585674c5a0773302ccd8b5303d846b615ad8c17674c2d6a4bba135e44e5054e1093c624f589674a5a56b3306358ccd7134f19b3361⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h27 : BetaIrreducible30Modes.m988.check models[3]! input27=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input28 : Chunk := ⟨346,
      wordBlock 18 53 0xe60a4f0895d645b0b73712cdd3b50b3d49135274d4d136244d8d93670a2d608e40a39628ea0d3ae34eba54f1b956535605159545a51352b12ee893846cc2a73302d857363052d404d71139414ea1c5610d681accd9b5711d8474b42a2d408b5aa358ccea1d3ac753c66561116844cca073361d4a075713⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h28 : BetaIrreducible30Modes.m988.check models[3]! input28=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input29 : Chunk := ⟨347,
      wordBlock 18 55 0x1581b5b0b16c65cc0bb5073d456f5364d4dd35771d82b76244d8d90b58239328e54a39608e58a3aa34eba55584d565355d4d5814563515944566516944ccd0752f1d4d075673d5d2cb42e2ee88d7944e1195674d8a17668c2d6a4d7914f589584359d29695accd9b52844f0b93c664f599563356111681c5a1133361⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h29 : BetaIrreducible30Modes.m988.check models[3]! input29=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

theorem span988 : BetaIrreducible30Modes.m988.Ranked models[3]! BetaPrefixes.p331 104 134 :=
  (((((ModeRow.Ranked.leaf (j:=104) (ids:=BetaPrefixes.p331) input0 (by decide +kernel) h0).append ((ModeRow.Ranked.leaf (j:=105) (ids:=BetaPrefixes.p331) input1 (by decide +kernel) h1).append (ModeRow.Ranked.leaf (j:=106) (ids:=BetaPrefixes.p331) input2 (by decide +kernel) h2))).append (((ModeRow.Ranked.leaf (j:=107) (ids:=BetaPrefixes.p331) input3 (by decide +kernel) h3).append (ModeRow.Ranked.leaf (j:=108) (ids:=BetaPrefixes.p331) input4 (by decide +kernel) h4)).append ((ModeRow.Ranked.leaf (j:=109) (ids:=BetaPrefixes.p331) input5 (by decide +kernel) h5).append (ModeRow.Ranked.leaf (j:=110) (ids:=BetaPrefixes.p331) input6 (by decide +kernel) h6)))).append ((((ModeRow.Ranked.leaf (j:=111) (ids:=BetaPrefixes.p331) input7 (by decide +kernel) h7).append (ModeRow.Ranked.leaf (j:=112) (ids:=BetaPrefixes.p331) input8 (by decide +kernel) h8)).append ((ModeRow.Ranked.leaf (j:=113) (ids:=BetaPrefixes.p331) input9 (by decide +kernel) h9).append (ModeRow.Ranked.leaf (j:=114) (ids:=BetaPrefixes.p331) input10 (by decide +kernel) h10))).append (((ModeRow.Ranked.leaf (j:=115) (ids:=BetaPrefixes.p331) input11 (by decide +kernel) h11).append (ModeRow.Ranked.leaf (j:=116) (ids:=BetaPrefixes.p331) input12 (by decide +kernel) h12)).append ((ModeRow.Ranked.leaf (j:=117) (ids:=BetaPrefixes.p331) input13 (by decide +kernel) h13).append (ModeRow.Ranked.leaf (j:=118) (ids:=BetaPrefixes.p331) input14 (by decide +kernel) h14))))).append ((((ModeRow.Ranked.leaf (j:=119) (ids:=BetaPrefixes.p331) input15 (by decide +kernel) h15).append ((ModeRow.Ranked.leaf (j:=120) (ids:=BetaPrefixes.p331) input16 (by decide +kernel) h16).append (ModeRow.Ranked.leaf (j:=121) (ids:=BetaPrefixes.p331) input17 (by decide +kernel) h17))).append (((ModeRow.Ranked.leaf (j:=122) (ids:=BetaPrefixes.p331) input18 (by decide +kernel) h18).append (ModeRow.Ranked.leaf (j:=123) (ids:=BetaPrefixes.p331) input19 (by decide +kernel) h19)).append ((ModeRow.Ranked.leaf (j:=124) (ids:=BetaPrefixes.p331) input20 (by decide +kernel) h20).append (ModeRow.Ranked.leaf (j:=125) (ids:=BetaPrefixes.p331) input21 (by decide +kernel) h21)))).append ((((ModeRow.Ranked.leaf (j:=126) (ids:=BetaPrefixes.p331) input22 (by decide +kernel) h22).append (ModeRow.Ranked.leaf (j:=127) (ids:=BetaPrefixes.p331) input23 (by decide +kernel) h23)).append ((ModeRow.Ranked.leaf (j:=128) (ids:=BetaPrefixes.p331) input24 (by decide +kernel) h24).append (ModeRow.Ranked.leaf (j:=129) (ids:=BetaPrefixes.p331) input25 (by decide +kernel) h25))).append (((ModeRow.Ranked.leaf (j:=130) (ids:=BetaPrefixes.p331) input26 (by decide +kernel) h26).append (ModeRow.Ranked.leaf (j:=131) (ids:=BetaPrefixes.p331) input27 (by decide +kernel) h27)).append ((ModeRow.Ranked.leaf (j:=132) (ids:=BetaPrefixes.p331) input28 (by decide +kernel) h28).append (ModeRow.Ranked.leaf (j:=133) (ids:=BetaPrefixes.p331) input29 (by decide +kernel) h29))))))


end Seven.GateBits.BetaIrreducible30Rows8
