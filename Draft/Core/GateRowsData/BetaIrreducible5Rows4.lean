module

public import Draft.Core.GateRowsData.Suffix22112
public import Draft.Core.GateRowsData.Suffix22121
public import Draft.Core.GateRankedSpan
public import Draft.Core.GateRowsData.BetaIrreducible5Modes
public import Draft.Core.GateRowsData.BetaPrefixLists

@[expose] public section

/-! # Scalar-representative centre-word blocks -/

namespace Seven.GateBits.BetaIrreducible5Rows4

def input0 : Chunk := ⟨14,
      wordBlock 18 60 0x39034e42d396b4e70a39c48e78a39e48eb8c3ae70eba44d9d9374955d2557715604d581b5654d595b571515c64575916c2d5b1916d648c89a32368cbda3a898ea863ac98eb863cd28f38a3cea9686e5a8996b266cad9b348bad93aed1576959eca3cda975b0b7b236c8ce7324d9395c6c5b5b23a9996b666c953901558038c818e7b2575b23ad9 ++
      wordBlock 18 47 0xb72a2ed2568d25b1725ab197690d4e94e66a63742dc08b7aa35b453da25b1116d5c968ce5a8196bc662449ad30b60e2dc28db0b36e3136564dd456c549688e5aa19b2966ce22ed64d4a935a44e4354e4693d22560ad66f28c87a5dac9a930b6362dc48b79236c6cdba4⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h0 : BetaIrreducible5Modes.m1260.check models[3]! input0=true := by
  apply ModeRow.check_shared (columns := Suffix22121.fits)
  all_goals decide +kernel

def input1 : Chunk := ⟨15,
      wordBlock 18 60 0xaf46ad02bb9016ec4c4d9d9574955dc558135606d59435654d595b571915d645b1916d646c1b9b0766e649ba896ea85da8976e91e0ad786b5e9927a971eb8c7ae92b0f6ad306b4c9af34abce2af44abd2ab446ed133b5326dc54b7192ecd2bb4495769745ade9b2ad366e1b54d9395c6c5b5b1b99a6ea66d12bb53a6ed227a932bd22786d6b0de ++
      wordBlock 18 51 0x1580baf42ad10b7604ee19db9036e58d59ccad123bb255362e4d91956d1560cd59135a4096c1d5b571b9026e6a9bb617644de08d7a912b066af68ad481b7112e01dbb112ecca4d83936164d95937515b0556c54bb1b2ed2a4d8195dac59bc96c056e469bb59740add80376a45dbb4780d5ea74⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h1 : BetaIrreducible5Modes.m1260.check models[3]! input1=true := by
  apply ModeRow.check_shared (columns := Suffix22121.fits)
  all_goals decide +kernel

def input2 : Chunk := ⟨17,
      wordBlock 18 60 0xd50435490e348536414dd0538414e9054c11552459431654c595b18d9063a41961465ad1a30868d21a648699a8c89a32368cb1a3a898ea863ac98f34a3ce28f3aa5a1b96a265ac99b0b66cadac1bab076ad326b4e9af34abd12af4aad133b5326dc54b7192ec64bb448596b196d663b48ea666c95ac17adc6c0d5a453b41a36abd2218ed2b0de ++
      wordBlock 18 45 0x52549495253948c85ad10b9684e6a5c9ae726c0db82d439aa153c4591318d725a339765262449ad326c1db53c6dc44b9236ecca9682e5a2396a665aa19b0966ca5bb4a8391a152a462741a3ca5a0396a4662749a9326c05ac07abd1ab40aed4a9b80d6ec4c⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h2 : BetaIrreducible5Modes.m1260.check models[3]! input2=true := by
  apply ModeRow.check_shared (columns := Suffix22121.fits)
  all_goals decide +kernel

def input3 : Chunk := ⟨21,
      wordBlock 18 60 0xd89d366f26c1b9b0766e609ba896ea85da6476a25dba4786b5e9827a649ea5c7a991eb8c7ae71eba4ac1dab4c1ad326bcd2af3aabd2ab44ced4c1b7152dc64bb192ecd2bb44b3689cdc4b3749d446f5344d4d9356b1d5d275771d82776344d8d93670ad9c49d16bb86d730de6e669ba9976932d4e9b71b2ed22cda476374d9cc9ea4caf48b5691 ++
      wordBlock 18 35 0x1d8137654ddb84b9036e58dbb30b3226ccb9b374178236bda2b76535113d491356d1d8913635cd9b29daa1bb153370a6c079b91a6ed65dbb4780d6b01eb40aed4a9b76b2e035bb36b3769d40af6035⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h3 : BetaIrreducible5Modes.m1260.check models[3]! input3=true := by
  apply ModeRow.check_shared (columns := Suffix22121.fits)
  all_goals decide +kernel

def input4 : Chunk := ⟨22,
      wordBlock 18 60 0xd89d366f20cb9832f60d32434e90d50435490e34839820e648537414e9054c11532455491650c59531656c636418e9065851963468c21a34869921a66a32268cb1a3a898ea863ac98f34a3ce296b266cadcda273712cdd27511bd4d935689d5ac75749d5dc7609dd9c2b6712165ac65b598ed3536c8ea665ad99b2573691d9cc8356914ed23ad9 ++
      wordBlock 18 38 0x1a42b600d94e5360a59ae326c0dcc89a5c6ccc17839aa153c4635c8c8ba5d949b0773266cdd87601dd8d7367029688e5aa196b866c159b0966ca59b388391a14eb253b49680e5a91976b26a4ccdc8b502bd5aa76035⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h4 : BetaIrreducible5Modes.m1260.check models[3]! input4=true := by
  apply ModeRow.check_shared (columns := Suffix22121.fits)
  all_goals decide +kernel

def input5 : Chunk := ⟨24,
      wordBlock 18 60 0x35a44da0336ed0e6f24d8193d22576b16c4ccc07b3206cdc8b502bd5aa766f22de48da1b36c6cdba439034e42d39e48eb8c3ae70eba44d9d957715604d581b5650d5953571515c64575916d64cda27511bd44cf5364d5a2756b1d5d27609dd82b76364d9c28bad93aed138da55da567b2cc37b536c4d9395c6c5b5b360b5d8dd3569139ec95d6c ++
      wordBlock 18 44 0x5a62968ca5602f60a52eb24bae1396953ce24f3a968c25a60b306ecc3b8ba99353a5399acc178b7aa35204da3339074e48539234eb4c4f6893daa5a4096c1d5b5733246cc99b3681d444f5244d49d0b60e36c2cdb8c4d85936565b1516d542ed64d4a9⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h5 : BetaIrreducible5Modes.m1260.check models[3]! input5=true := by
  apply ModeRow.check_shared (columns := Suffix22121.fits)
  all_goals decide +kernel

def input6 : Chunk := ⟨0,
      wordBlock 18 60 0x84a4212de84c621b1b8744895282585896d626d70ab592ad84c48831420c52831b28c6f231c28c7323282ccb4b45b591858471511c6c475511dac49bc528584b0952da551b2946f286d721d94876b222a088ac22a998aa862ae18ad662ca58b6964a0b92d2e4daa251a096562ab6518984b29547b288cc24b0b31ec91d6c8ab64c448462422320 ++
      wordBlock 18 45 0xcb7345bb9199a88dd22d9d294c0a59d32b251d92521a1497384a6212ee870561d928a88cc5694636a23b425e48c7aa458b91d5c4b5914833530b61a1b8abc62c1d928ce4ac9930b4aaa151cca1c6c29180a470296d4a6762ac8d464e5222148a8525ad4cad⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h6 : BetaIrreducible5Modes.m1584.check models[3]! input6=true := by
  apply ModeRow.check_shared (columns := Suffix22112.fits)
  all_goals decide +kernel

def input7 : Chunk := ⟨1,
      wordBlock 18 60 0x464411918475511d94476b127714a16129184b69546ca51bc9901e640b9906e661419858662619910664619b9c680d5a09d68675aaa1700adcb4ba407a902ea417a906ea43ba9468a52a29528a71529d94a76b2a01da80d6ada5b00aec033b04aec468b12a2c508b36a91c956837926b14a2612ca5643b9c16ba86d6c173475b19890a437990de ++
      wordBlock 18 42 0x66c4d49336a88dc93347649460e6666aa530b042dab23b06d527614b5914749520cd494b530b590ad6a991c87051c29478a704cdca0b72c2d468952221496b532b5a0f672121c8f272b26a15ba9366a520a9566a561b052d16164595916d6⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h7 : BetaIrreducible5Modes.m1584.check models[3]! input7=true := by
  apply ModeRow.check_shared (columns := Suffix22112.fits)
  all_goals decide +kernel

def input8 : Chunk := ⟨3,
      wordBlock 18 60 0x110b44569120ac4833125ac49b284a4212de84c421b1b8744aa0dea856ea520a9566a561ab592c14b052a01910064602260089c04488112a21b5c876521dac8898222708aa662aa18ad862c258b2962da5909c242b09282e4b4b936aa901ea40ba905ea54a29c54a80d6ada5b04aec133b11a2c488b1422cd2a06240444888cc24b0ba7552c16b ++
      wordBlock 18 48 0x8b6761b130666823741262a1d9288a622a23a415a9d92a8178181308898440db06d4135c093c445ad1252e4236928ce4c2da734aa4f1b03dac47006140189808ac02858114a21a5c86e721c54871b21d54a8276a0b5a8676aca504878122e04b78136c090742435096d4281b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h8 : BetaIrreducible5Modes.m1584.check models[3]! input8=true := by
  apply ModeRow.check_shared (columns := Suffix22112.fits)
  all_goals decide +kernel

def input9 : Chunk := ⟨7,
      wordBlock 18 60 0xc5e4b21a5641b99850662619910664619a5c66d719b9c68075a09d682d5a19d6aa85c02b700cdcb4ba40ba905ea51a294a8a54a29c54a71b29d94a8076a035ab696c033b1222c508b33aacdaac407b102ec5b5b201dc89832270c8a832330c9bc72771d04cf4173d09c342b0d1c2ac569c8ed190ee66242c448c8c8190de6ab669d6cb05af21b5 ++
      wordBlock 18 23 0x1ca89ab19317127282dcb0bab096aca5c585b1656706d5c848723c9c9b272b26a0dea9482a559a9586ad64c45af1290c4e5313ac⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h9 : BetaIrreducible5Modes.m1584.check models[3]! input9=true := by
  apply ModeRow.check_shared (columns := Suffix22112.fits)
  all_goals decide +kernel

def input10 : Chunk := ⟨8,
      wordBlock 18 60 0x108d8442d115a4482b125ac49b284b7a1b1b872561d12c45af1290c4e5313acc5e4b21a5d06b747aa0644019180898022701122044a886d721d948898222b08aa662aa18b0962ca58b69642709282e4b4b933ab101ec40bb16d6c827720b5c898322a0c8ac32330c9dc7412bd04cf4173d1b2b41b5062402320111224d2ac86762ad9d05af21b5 ++
      wordBlock 18 30 0xc4a6024f1116b448f284b5a1cd292b264ccad1d241468061602858114204528871521c6cc417b106ec585b165604878136c050b4181b06368223608ed0241d090d425b5⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h10 : BetaIrreducible5Modes.m1584.check models[3]! input10=true := by
  apply ModeRow.check_shared (columns := Suffix22112.fits)
  all_goals decide +kernel

def input11 : Chunk := ⟨10,
      wordBlock 18 60 0x51a254848522a1496b532b7116bc4a43136cc4eb321a5252a0952825b589b9c29bc4ab592ad84c50831bc8c73231e28ca0b32c2ccb4b45859165645b591858464411d9449bc529184b09546f2c407b102ec5b5b209dc82d72260c8a832330c9ac726f1d00af412bd1c2b23b4d06d4946825958aad9462612ca5475b32320d05acc4484624321b5 ++
      wordBlock 18 25 0xa49d4705712982546097922686cca33458b9181b4b075482b520cd494b530b7215bd1d24aaa151ccb105e29180a520296d4aa642ac8d464e⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h11 : BetaIrreducible5Modes.m1584.check models[3]! input11=true := by
  apply ModeRow.check_shared (columns := Suffix22112.fits)
  all_goals decide +kernel

theorem span1260 : BetaIrreducible5Modes.m1260.Ranked models[3]! BetaPrefixes.p33 6 12 :=
  (((ModeRow.Ranked.leaf (j:=6) (ids:=BetaPrefixes.p33) input0 (by decide +kernel) h0).append ((ModeRow.Ranked.leaf (j:=7) (ids:=BetaPrefixes.p33) input1 (by decide +kernel) h1).append (ModeRow.Ranked.leaf (j:=8) (ids:=BetaPrefixes.p33) input2 (by decide +kernel) h2))).append ((ModeRow.Ranked.leaf (j:=9) (ids:=BetaPrefixes.p33) input3 (by decide +kernel) h3).append ((ModeRow.Ranked.leaf (j:=10) (ids:=BetaPrefixes.p33) input4 (by decide +kernel) h4).append (ModeRow.Ranked.leaf (j:=11) (ids:=BetaPrefixes.p33) input5 (by decide +kernel) h5))))

theorem span1584 : BetaIrreducible5Modes.m1584.Ranked models[3]! BetaPrefixes.p33 0 6 :=
  (((ModeRow.Ranked.leaf (j:=0) (ids:=BetaPrefixes.p33) input6 (by decide +kernel) h6).append ((ModeRow.Ranked.leaf (j:=1) (ids:=BetaPrefixes.p33) input7 (by decide +kernel) h7).append (ModeRow.Ranked.leaf (j:=2) (ids:=BetaPrefixes.p33) input8 (by decide +kernel) h8))).append ((ModeRow.Ranked.leaf (j:=3) (ids:=BetaPrefixes.p33) input9 (by decide +kernel) h9).append ((ModeRow.Ranked.leaf (j:=4) (ids:=BetaPrefixes.p33) input10 (by decide +kernel) h10).append (ModeRow.Ranked.leaf (j:=5) (ids:=BetaPrefixes.p33) input11 (by decide +kernel) h11))))


end Seven.GateBits.BetaIrreducible5Rows4
