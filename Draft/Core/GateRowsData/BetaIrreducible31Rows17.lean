module

public import Draft.Core.GateRowsData.Suffix22121
public import Draft.Core.GateRankedSpan
public import Draft.Core.GateRowsData.BetaIrreducible31Modes
public import Draft.Core.GateRowsData.BetaPrefixLists

@[expose] public section

/-! # Scalar-representative centre-word blocks -/

namespace Seven.GateBits.BetaIrreducible31Rows17

def input0 : Chunk := ⟨21,
      wordBlock 18 60 0xda209b8426e649ba89741cdd8437620dd99376991da897a109e9927a991ea8c7ae92b076ad326b501af18abcd2af44ad11bb5326d501b7192e11db9116e4cdb9416ec64bb34aed12cc2bb3286ccc1b3366cda273712cdd275284d4d935689d5c475749d82b76284d8d936712746bae0f3cc575e075ac47b50ab6c6b9e882ad106d0f3d4c13615d ++
      wordBlock 18 60 0x781cdea61ac476bd14b8bd3395ad42bb568a6c2b5b1ad6d205b4a9749d1e48579236b246ac99ad076b43dad244b49d2e91acd2a73b61d4a035903d644f611bd856f6300da40b691a7698dda8b76a31dba1bb18aec65bb457368ecdc473716cdd29b3a66d105d441752a5d882776b2d304b634ee274b8c12e441b9bcb3304ce20b391aced67654d ++
      wordBlock 18 19 0x1b4ad6d6b6d276b4bdb691bda56dba8c7ae8ebcd5b718b574ed9c45e5ad7b692b2f6adb4b591bd6d25d5a9⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h0 : BetaIrreducible31Modes.m2756.check models[3]! input0=true := by
  apply ModeRow.check_shared (columns := Suffix22121.fits)
  all_goals decide +kernel

def input1 : Chunk := ⟨22,
      wordBlock 18 60 0x948c254a9980d6668a99bcb3304ce46b54a9d953768820cbd834c90d6a4399214e9054c915524595b1664c63a41933465ad1a56a32868eb263c2a8f34a523494bd25a1b96b2662849a8726a8c9ab326c2d9b2b730aecca1b3366cdc4b5364d5a275711d5d2760add9c4a6230cc5763a1996b2e5c2c972b26234cc47b368ad42ac654d8f2ab668a ++
      wordBlock 18 60 0xd6c646acb0dbc45b5c1b68a36368db5a36f18dbdb5286d5c5b591bd941660f3156a05acb1a34c6d658da2a5429983d66632cc47750ae0d6b43b610f68852f615bc4695b8d2a63c2d8f2b6523695b4656f199216648d9a86f30adccc033481cd2a73b61d640f5913d846f615bd92176902da46a5a19968725a8b96a325acc9b3573711cdc583b59 ++
      wordBlock 18 13 0x6ba31ad8f6883dad8e3485da40f691b0de446d628f357515ed5a3b574e⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h1 : BetaIrreducible31Modes.m2756.check models[3]! input1=true := by
  apply ModeRow.check_shared (columns := Suffix22121.fits)
  all_goals decide +kernel

def input2 : Chunk := ⟨24,
      wordBlock 18 60 0x380d53a614f595502b580d56818d95376b1c2d0a4b5012d6a4b6362de48d501358c4d71135e44da1b36e90e5ad39c48e7923a87136364d9d93c2a4f18956315610d5d6459d2968425b0b56d64cc2bb3286ccd9b3689cdc4b3749d4d935689d5d2760add8477315d2de58ba192ec64d5a936c713671598c96d65cc47b315ecda2b50abd4c13668a ++
      wordBlock 18 60 0x549915b4c5a10f3360d5c5b5883d6a275b49d6d2f5b4cd6d8f6a8c346b9315d588c0b81a346aced144c5796075588d3311dd5a2b5b1c340ccd9033644cdd943a408eb1b549115274558d956765a06d695b5ad3330adced875913d846f615bd8c036485da468b6312de44da1c36c6536725b0a96c625b1956d62cda3b3711cdc58b42835e58ddac ++
      wordBlock 18 13 0x36883dad8d5036541d8eba3d5d3b5a8c540b962702d414d9933a448e992⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h2 : BetaIrreducible31Modes.m2756.check models[3]! input2=true := by
  apply ModeRow.check_shared (columns := Suffix22121.fits)
  all_goals decide +kernel

def input3 : Chunk := ⟨0,
      wordBlock 18 60 0x2522096ce2ac70cacb49b452910519c61caa8b59642602540095a825c589ba429400a5ad298c4aa192ac64c500316a0c63231c48c79232c6d1676461011958470b127494a10129584b1954672521014c2a84a0212f6868721c2c88a0222f090a0242f092a2ca796535961acb29e44cba345d394d6286b322cd525e58c428460612d65888c24acb ++
      wordBlock 18 51 0xab5c51bc61daa29520c5014610948d084e82228425b292d9492d84a48529234c4294606949035244e12468499a223425a292d149298494c829534cba145d2929904b45548d384e9a2cd490d824a632ae90c4a84a06d295b4b1914749530b61a1b872b61cd288bda2b61908da42f692a261286⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h3 : BetaIrreducible31Modes.m1298.check models[3]! input3=true := by
  apply ModeRow.check_shared (columns := Suffix22121.fits)
  all_goals decide +kernel

def input4 : Chunk := ⟨1,
      wordBlock 18 60 0x519c5981866d31a15d6a061a910706ba91aea5222a0f3b10a2cda2470b1263149d254632519c9474a5206d9840669919ba4682b5a1ad6a101a8806aa25c1ab72101c8807264a9076a447a9440a54029c64a7352a075a83d6a440b11014d6572986ad1445d39481866a31a9907298dcba3a5322a441ab356ad154606128184b59591aea7452c0f3 ++
      wordBlock 18 55 0x1471149b3ac5a96646aada447189aa8cb140516ca4b651181a465691c2a5240149136457aa4884b451174a5234d988272e86acd445b591918498d947496407990ad646b599926ad65aba4700adc033a446e9d12a83daa11bab192c02bb01dac4a8b1325484372109c88372642a445a9322a50145b3917964a4412d95⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h4 : BetaIrreducible31Modes.m1298.check models[3]! input4=true := by
  apply ModeRow.check_shared (columns := Suffix22121.fits)
  all_goals decide +kernel

def input5 : Chunk := ⟨3,
      wordBlock 18 60 0x9368a91aea50a29488a83cec428b368813a4056a019580664022f008e80295810bc045a81256e123684a0212f6868721cac87352228088bc22a198aa262ac98b2b6428092a2e4c2aa447a9440a5402a075a83d6a11da9102a4c9ab196c073b110028d310e9aad1404e9814c805520254d0a64043601234e1a8c8b356ad15908c24acba7452c0f3 ++
      wordBlock 18 60 0x646a1daa1220e9c6292d869caa04918195a0921445a98491a1260870aa2a1ca42bac0ab9298414cd1220a13a68b35243a092e8e94cdab352c4410664823a4872b622708ad662b6190bda4a89a407a902ea446e9cd2a846eac64b01dac4a8b1324136604e802548096a448d01264e1286a9116a501a941418d308e98454d872aa2d658b6564b63 ++
      wordBlock 18 1 0x21da2⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h5 : BetaIrreducible31Modes.m1298.check models[3]! input5=true := by
  apply ModeRow.check_shared (columns := Suffix22121.fits)
  all_goals decide +kernel

def input6 : Chunk := ⟨7,
      wordBlock 18 60 0xa83cecda2c45772230c99c726d1d08c34260642b99840666419a64681d5a1ad6a101a8806aa25c0ab706adc84072201c992a447a9440a54029c64a7352a075a83d6a11da9102a4c9b01cec4c8c447b1716c8d8340abd056f428072986ad14c5a299a8c6a641ca6372e8e94c8ab356ad15b318b1304c5a3b174ed0d8191ae6a9869d14c8577468a ++
      wordBlock 18 42 0xa768b22f4d1b45aa8ca718b47116457ac1abb16a322f066209cba1ab352c441c5d2b23046407990ada734a9d12b00aec033b01dac0f6c5c4b2035c846f215bd00cf4689d1d25c84372642a505c4a19981868575a910706ba91aea50a29488⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h6 : BetaIrreducible31Modes.m1298.check models[3]! input6=true := by
  apply ModeRow.check_shared (columns := Suffix22121.fits)
  all_goals decide +kernel

def input7 : Chunk := ⟨8,
      wordBlock 18 60 0xc4a1b1306c4d8018d308e98454d872aa2d658b6564da2c45772671d03cf4230d098013a4056a018d008bc023a00952425ad0a56042f0113204548116a2123684a021a1c870b21cd488bc22a198aa26428090bc24c2ac457b1300c5c5b211dc8a032300d02af43000a34c43a6c5a2813a605320154809534299010d8048d3848c3174e92b2f215d ++
      wordBlock 18 53 0x244584e8347118b6524b61d19c412460656822f4116a449038a8732075c890340739298613a686a2e2cd490e824a6392e8f174a06348199208e9045498734a227088bda2da5908db102ec42b7111bc5c4b201dc80d7211bc89c32364d00af4033d02b412f404d9813a0093342548096a448d01264f1284⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h7 : BetaIrreducible31Modes.m1298.check models[3]! input7=true := by
  apply ModeRow.check_shared (columns := Suffix22121.fits)
  all_goals decide +kernel

def input8 : Chunk := ⟨10,
      wordBlock 18 60 0x2ac70cacb45b3917964a4412d95519c7115dd03cf426025400963625c589a1c26e90a500296b4aa192ae84c500318c8ca1b32c6d1676465611c2c47191263149d2528404a5612c65519c94c2ac447b115ec4a03211dc8a032689d02af4280d0c03474a29e594d65c5a28cba345d394d62c4c13168ed0d80942825e589b1c310a118184b597215d ++
      wordBlock 18 45 0xaa8c4b35146f1c89d0c711d1c44cb614b650a48829234c429c81d720f5c890322f025a292d1429534cba145d2929904b35548d3c5d2b230425c4897922ae90c4a8476b1263651bcb10adc5c4b211bc89c32364d00af40add1a2747495210f13062522096ce⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h8 : BetaIrreducible31Modes.m1298.check models[3]! input8=true := by
  apply ModeRow.check_shared (columns := Suffix22121.fits)
  all_goals decide +kernel

def input9 : Chunk := ⟨14,
      wordBlock 18 60 0x39534e6f25634d5dac5a06233a68e9863b59948c26acb2d0a4b7122de48bba1358c4d71135e44e505396b4e71239e48ea1c3ae9137494f1893d62558c557495610d595b57591674a5a0696d648c8da32868cbda3a898f0aa3cd2948d25ac9973526a8c9ab30bb1c599c65caa2de58bb19350a4db1c4d9c5381a599c96d6596b2e5cac988d26caa ++
      wordBlock 18 60 0x2d215690394918eba355d3a3cd52d414b6f636d3136d15a10d6dad94a1a5b5b9b688b68a356a0dacb4de5939585b4525a6198bc26d652d204b50039214e48d3ac6d3c2d558d956765640d59135a06d68405a409695b8c91a32668f0b63cad8f68a523694912528094bda6a1b2dc44b7162de44dba34dd396c655b58a5a8b96a325acc9b354b428 ++
      wordBlock 18 3 0xd6ce4f6566b63⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h9 : BetaIrreducible31Modes.m1298.check models[3]! input9=true := by
  apply ModeRow.check_shared (columns := Suffix22121.fits)
  all_goals decide +kernel

theorem span2756 : BetaIrreducible31Modes.m2756.Ranked models[3]! BetaPrefixes.p33 9 12 :=
  ((ModeRow.Ranked.leaf (j:=9) (ids:=BetaPrefixes.p33) input0 (by decide +kernel) h0).append ((ModeRow.Ranked.leaf (j:=10) (ids:=BetaPrefixes.p33) input1 (by decide +kernel) h1).append (ModeRow.Ranked.leaf (j:=11) (ids:=BetaPrefixes.p33) input2 (by decide +kernel) h2)))

theorem span1298 : BetaIrreducible31Modes.m1298.Ranked models[3]! BetaPrefixes.p33 0 7 :=
  (((ModeRow.Ranked.leaf (j:=0) (ids:=BetaPrefixes.p33) input3 (by decide +kernel) h3).append ((ModeRow.Ranked.leaf (j:=1) (ids:=BetaPrefixes.p33) input4 (by decide +kernel) h4).append (ModeRow.Ranked.leaf (j:=2) (ids:=BetaPrefixes.p33) input5 (by decide +kernel) h5))).append (((ModeRow.Ranked.leaf (j:=3) (ids:=BetaPrefixes.p33) input6 (by decide +kernel) h6).append (ModeRow.Ranked.leaf (j:=4) (ids:=BetaPrefixes.p33) input7 (by decide +kernel) h7)).append ((ModeRow.Ranked.leaf (j:=5) (ids:=BetaPrefixes.p33) input8 (by decide +kernel) h8).append (ModeRow.Ranked.leaf (j:=6) (ids:=BetaPrefixes.p33) input9 (by decide +kernel) h9))))


end Seven.GateBits.BetaIrreducible31Rows17
