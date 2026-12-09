module

public import Draft.Core.GateRowsData.Suffix22121
public import Draft.Core.GateRowsData.Suffix22211
public import Draft.Core.GateRankedSpan
public import Draft.Core.GateRowsData.BetaIrreducible33Modes
public import Draft.Core.GateRowsData.BetaPrefixLists

@[expose] public section

/-! # Scalar-representative centre-word blocks -/

namespace Seven.GateBits.BetaIrreducible33Rows4

def input0 : Chunk := ⟨3,
      wordBlock 18 60 0xa50a2ac74b32a8135c04e5018d00656019900956425610969445a812328494b126aa121e848ba1cac88bc22a198abc642a8928ce4a8b930aa90d6a447a9518a81d6a0f5a9182ac65b01cec47004e5813ae05340255d10b2048cb123ce121886ab222188b3d642c892aae4af39322a94d0a7472a461a91c6c0cbb31ca2c3590a224a2b92b2e9510 ++
      wordBlock 18 28 0xa42bac4cd0a46045ad872b62da5a734a9daca8076a11b04d7824f5126a049ab84b52a519ab47415950634c23a60a180454d868ae2a618b59642ce92aa64c35⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h0 : BetaIrreducible33Modes.m866.check models[3]! input0=true := by
  apply ModeRow.check_shared (columns := Suffix22211.fits)
  all_goals decide +kernel

def input1 : Chunk := ⟨7,
      wordBlock 18 60 0x660619b1c68575ca2b72aa691aeab0d6ac74b10a3161ec5c6b2230d03cd98a8666419b94681d5a8706ae85c1ab721c1c888726aa90d6a447a9cd4a81d6a460ab196cccac447b115ec4c63135cc8c632761d02af42a864659a9a072229c8aa72eae94d0a9186a471ab3d6c0cbb31cb1314c4c73175ec85974348646b99baca5442ccf2c85772759 ++
      wordBlock 18 28 0x64079aa64700cdcb4ba744aa01dab696c02bb1326cdaac5b5b2035c846f2364c9bc7402bd1a2746f268195c873729ce9116a9476ad1db13c312aec5abb2358⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h1 : BetaIrreducible33Modes.m866.check models[3]! input1=true := by
  apply ModeRow.check_shared (columns := Suffix22211.fits)
  all_goals decide +kernel

def input2 : Chunk := ⟨8,
      wordBlock 18 60 0x4eb015a80634019580664025590958425a5113204548116a048ca123c8494b126aa121e848ba12d688bc22af1928ce4a8b9332b111ec4c431318c4d73211dc8d8340abd052c139605340255d0959429600a68042c810d2048cb123ce122886ab2221890b224aab92bcf1314c4c73175ec9c674348888c22c35928ae4caa933cb215dc9d67468a ++
      wordBlock 18 27 0x21aab116b61a1b872b62da5909c24cadc40bb402b093d444f0126ae1ad4c445b16ae0544018d308e982963868ae2a6190b3a4aa9c5c6b2230c99c74230⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h2 : BetaIrreducible33Modes.m866.check models[3]! input2=true := by
  apply ModeRow.check_shared (columns := Suffix22211.fits)
  all_goals decide +kernel

def input3 : Chunk := ⟨10,
      wordBlock 18 60 0x32b2d17964987929634b1d14c35533cb171ac99c740f32546095a825c58a41d29694ab192ae84c63231ea91958470b11d5c4b1954672520ad4870c447b12a8c4c63135cc5c5b2318c8d8340abd052f474a25060971e26c50a43032ead175e4986528304b1d54828c4c53131cd0d20951025e589bac328ad26714a1812c354b597215dc9d674288 ++
      wordBlock 18 25 0x322665232949aac8d9948cb29bc4c488312a1295b519d94daac846f40add09c3468929684aa31521cd494ac445b12acc4abb16ae256549a2b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h3 : BetaIrreducible33Modes.m866.check models[3]! input3=true := by
  apply ModeRow.check_shared (columns := Suffix22211.fits)
  all_goals decide +kernel

def input4 : Chunk := ⟨14,
      wordBlock 18 60 0x8e986523098a226acb2d0a4b5012d6a4b7a236c4cdb9439074e5053a871362e4d9193761560cd584359d29681a5a109695a5b532322e8ca1a3a81948d2528494bd25ad196bc65cd49b328b7a62deb8ba292eea4d51135644db0439868eb044d90536614e5895641570d1661a5b5356d5d8e8a63c8296b4e5af3970d25cf498b326c82559c63caa ++
      wordBlock 18 32 0x2d6a1695894bc0b481558d969028f0b63da2949126a1b2dc18d431368c4da344d8a5362a4e0a96c4596a0e621c9b06a6c1c2d0a0d79639534e68a4f59558d35745167595a06233a6⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h4 : BetaIrreducible33Modes.m866.check models[3]! input4=true := by
  apply ModeRow.check_shared (columns := Suffix22211.fits)
  all_goals decide +kernel

def input5 : Chunk := ⟨15,
      wordBlock 18 60 0x4d99937614f0a95631560cd681a5b0756c445b5316d5c6c199b0ae6e6a9bba1741cdd8437620dd99376911da7478235ea8cad406bc62b41ced113b53c6e11db9116e4cdb9416ec44bb32aed02bb46936414d985386255905661a59d696d4d6c219b8626e2a9ba416eea5d0837a22ab461b410ed511b73d1b1ae6eaa5e882b440ed4d1b71d2dd14 ++
      wordBlock 18 28 0xbb22959135a409b1ad6ed85e91aad2a6b500b43d936294dd99694a5b109d19376e46e0cdb94753d655634d5d145a061bbac74119e15d7ac72b1ae4d8b93646⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h5 : BetaIrreducible33Modes.m866.check models[3]! input5=true := by
  apply ModeRow.check_shared (columns := Suffix22211.fits)
  all_goals decide +kernel

def input6 : Chunk := ⟨17,
      wordBlock 18 60 0x948c262889ab2eb1aeb411ad510b73cae1030d58439aa14e5054f11664c635c1a32a322e8ca1a523494a1252f4968ce5ad196bc65cd498a126a1c9aa326acc9b0766c859b2366ccaad406d073b444ee505bb112eccabb4683962163cc62cc195763a2996b4e5af398b326c8aad186d0d3b73d2dd04b8116ed1c0ce9839a21634ed103b5346dc74 ++
      wordBlock 18 33 0x69588ee866d5db832c35ad1491052741a56e3b618f2b652f69ad72b440ad2a6d033b43dae11bb910232ae96a0e5a84972126c1ab8336e51dbb330344114c10544118c1068828ce9a3a61⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h6 : BetaIrreducible33Modes.m866.check models[3]! input6=true := by
  apply ModeRow.check_shared (columns := Suffix22211.fits)
  all_goals decide +kernel

def input7 : Chunk := ⟨21,
      wordBlock 18 60 0x7a911ea8cac19abc62af40ad073b444ee445b9336e505bb112eccabb40aed1acc2bb3286ccd9b36a9cdc0b3761d4a135681d5c47608dd8477674a6c219b1a66e2a9ba416eea5da7178115e88ab410ed0d3b51c6dcf4b84173086d8417631cd9d69b1ae6e689ba616eaa5e085ac11ab441b43ced4d1b71d2dd14d440f5304d8577634cd9a2b671a ++
      wordBlock 18 26 0x7464dd87376e46e0cdb9476ec42bb3333166ccabb37626c215b860b411ad510d840f62886c199b0ae6ee85d8437620dd993769d1db9478235e842⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h7 : BetaIrreducible33Modes.m866.check models[3]! input7=true := by
  apply ModeRow.check_shared (columns := Suffix22211.fits)
  all_goals decide +kernel

def input8 : Chunk := ⟨22,
      wordBlock 18 60 0x971d25cf2cc21750f3d59c76288d9d6435610d6a439aa14bd05394153c4599318d7068ca8ca1a3c2a948d25a3396bc66a1c9aa326acc9b0766c8d9b32b30aecca1b36a9cdc0b5113d5c47611dd8d7033ae0e5885591163cc62cc195763a2996b4e628c98b326c8acc41b5314d8417614dd8a336682d9d6833a61634e3caad440f5304d8217668a ++
      wordBlock 18 20 0x1640e3c2d9491252f69a86f30add49d35300d856f630096a126a849b06b3166cdd98344114c1063048ce9a5230⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h8 : BetaIrreducible33Modes.m866.check models[3]! input8=true := by
  apply ModeRow.check_shared (columns := Suffix22211.fits)
  all_goals decide +kernel

def input9 : Chunk := ⟨24,
      wordBlock 18 60 0x4f59558d35a0633085d43cf6103d8a20b4292d404b5a92de88b7aa2ee84d631368ccdb0336c4ce41d39c08ea1c4d8b936464f0a93c624f5895631560cd681a5a5696c1d5b1116d4c5b57330aecca1b3366cdaa73702d444f5284d5a075711d82376702d9d28b7a62e8a4d51136c10db14398693641570d16d4dcc41b614dd8a33631c3ac736085 ++
      wordBlock 18 19 0xe48d3a86d5d94d49d35280d4c03615b2ec04da3436e4d66425a5296c425b114b42835440d79639a293860⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h9 : BetaIrreducible33Modes.m866.check models[3]! input9=true := by
  apply ModeRow.check_shared (columns := Suffix22211.fits)
  all_goals decide +kernel

def input10 : Chunk := ⟨0,
      wordBlock 18 60 0x92d8c9500256a09a1c26e90a500296b4aa192ac64aba1316a0c63231c48c79232c6d1636459d91840465611c2c471911d64498c527494a561463251d2948405256d4c2a848da128084bda1c2c87352228088bc22a198aa262ac98b2b642f026c31265193288a42829e44cba345d394d6286b322cd525e589b1c310a11818499c52d6592b2e4caa ++
      wordBlock 18 30 0x26d70cb0b476b12da58b2962da592d2ca50152562128484bc094882542096ce26e30a6d131a28cacb32d8d160e45e591d144a4412d955368a1b4c8a9862c158b5964260⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h10 : BetaIrreducible33Modes.m1226.check models[3]! input10=true := by
  apply ModeRow.check_shared (columns := Suffix22121.fits)
  all_goals decide +kernel

def input11 : Chunk := ⟨1,
      wordBlock 18 60 0x6a141cb63a46ba9488a54229d2cb03aeccaab36891958470b1263149d25463251d29481b5256d4c2a642b99840669919ba4681d5a0ad686b5a8406a201aa896ae85c0ab706adc84072a2e9076a43da911ea7352a11da9102a4c9ab196c073b1322c500b3349174e535899a8c6a641ca6372e8ea441ab356ad15b31891818499c52d65a7452c0f3 ++
      wordBlock 18 27 0x14910464612918640b9c02b700ce9c6ca80d6ada5b00cecd2ab36aaa5014583916ce45e591d1449b4529104b655919e660619b1c66d319b8c68575a818⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h11 : BetaIrreducible33Modes.m1226.check models[3]! input11=true := by
  apply ModeRow.check_shared (columns := Suffix22121.fits)
  all_goals decide +kernel

def input12 : Chunk := ⟨3,
      wordBlock 18 60 0x9368a91aea50a29488a74b2ad95b03aeccaab338acda204d9013a4056a018d006560199008d8023a00952425ad10bc04548116a21236868721c2c872b222f08a8662a898ab262cad9286e4a8b930aa4cd2a43da911ea54029c64a7352a075a83d6a440ab196c073b046ec4c8b14024ae39328828d010e821a8c86b32a441ab456223092b2e9d14 ++
      wordBlock 18 43 0x1266049da12c6a42baa481a9224130404e1825451220848c386d722a998ad662ca59282e4b4b936aa901ea417a9c6ca7652a035b00cec13304d9824cd096a4495812568499384a1a12f0a9406a50505220426086d322a618b0562d659288e4b63⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h12 : BetaIrreducible33Modes.m1226.check models[3]! input12=true := by
  apply ModeRow.check_shared (columns := Suffix22121.fits)
  all_goals decide +kernel

theorem span866 : BetaIrreducible33Modes.m866.Ranked models[3]! BetaPrefixes.p33 2 12 :=
  ((((ModeRow.Ranked.leaf (j:=2) (ids:=BetaPrefixes.p33) input0 (by decide +kernel) h0).append (ModeRow.Ranked.leaf (j:=3) (ids:=BetaPrefixes.p33) input1 (by decide +kernel) h1)).append ((ModeRow.Ranked.leaf (j:=4) (ids:=BetaPrefixes.p33) input2 (by decide +kernel) h2).append ((ModeRow.Ranked.leaf (j:=5) (ids:=BetaPrefixes.p33) input3 (by decide +kernel) h3).append (ModeRow.Ranked.leaf (j:=6) (ids:=BetaPrefixes.p33) input4 (by decide +kernel) h4)))).append (((ModeRow.Ranked.leaf (j:=7) (ids:=BetaPrefixes.p33) input5 (by decide +kernel) h5).append (ModeRow.Ranked.leaf (j:=8) (ids:=BetaPrefixes.p33) input6 (by decide +kernel) h6)).append ((ModeRow.Ranked.leaf (j:=9) (ids:=BetaPrefixes.p33) input7 (by decide +kernel) h7).append ((ModeRow.Ranked.leaf (j:=10) (ids:=BetaPrefixes.p33) input8 (by decide +kernel) h8).append (ModeRow.Ranked.leaf (j:=11) (ids:=BetaPrefixes.p33) input9 (by decide +kernel) h9)))))

theorem span1226 : BetaIrreducible33Modes.m1226.Ranked models[3]! BetaPrefixes.p33 0 3 :=
  ((ModeRow.Ranked.leaf (j:=0) (ids:=BetaPrefixes.p33) input10 (by decide +kernel) h10).append ((ModeRow.Ranked.leaf (j:=1) (ids:=BetaPrefixes.p33) input11 (by decide +kernel) h11).append (ModeRow.Ranked.leaf (j:=2) (ids:=BetaPrefixes.p33) input12 (by decide +kernel) h12)))


end Seven.GateBits.BetaIrreducible33Rows4
