module

public import Draft.Core.GateRowsData.Suffix311111
public import Draft.Core.GateRowsData.Suffix31112
public import Draft.Core.GateRankedSpan
public import Draft.Core.GateRowsData.BetaIrreducible18Modes
public import Draft.Core.GateRowsData.BetaPrefixLists

@[expose] public section

/-! # Scalar-representative centre-word blocks -/

namespace Seven.GateBits.BetaIrreducible18Rows20

def input0 : Chunk := ⟨342,
      wordBlock 18 60 0x37650e01d39234e5ad39c08e81a3a408e91a3a86cea8c4d8a937494dd8537624e0a938404ed853c2d4f195503354911527455d2557915606d58335610159035664d5c44573515d9459b2968405a5296c2dcc2b73280cdc0b3712cdd2b3762ced875113d446f5712d640f60add9217648dd9c0b6b4c2ee84d79159d29695ad4a13611dd8a13674a ++
      wordBlock 18 44 0xcd1c354703b23530754f415535ccc0d730752d214b6f12f694dda439ea8ed953b6b536f14de4537aa5406d6364cd2033485cdbc736f2d52035549d6d736264d9527694a2d414b5a12d8c8b7aa2e408bb612f688bdaa340ccd9933686cdb0336c4cdba3⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h0 : BetaIrreducible18Modes.m3268.check models[3]! input0=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input1 : Chunk := ⟨343,
      wordBlock 18 60 0x2ed84d48135c58d91336c0cdb9436e90dd94396b4e6ca3a468ea8c3ac64eba44c99936464d99937494e4093b614f1093c65549115274559d957495644d595b571115d945891166ca59d2569025a5616c64cc2b73360cd20734a9cd4073681cdc5b3b61d444f511bd456f5280d52075689d5c5b608dd846f615bd92176689d9b2b67025a10b3306 ++
      wordBlock 18 51 0xdc845852cb6812daa4b6f62ea04bda52f6b4d68135a24da833aa10ea8b3ad2ced953b694edad4c1d936ce4f3493d024f44956d656341599056d2d5b5b56d8d66625b4096dadcc9933666cd9db36f6d41db514bd5b5b595bd6d6f614bd95236549daa136a8bdad2cb4812d2a4b5002dc18bb01⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h1 : BetaIrreducible18Modes.m3268.check models[3]! input1=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input2 : Chunk := ⟨344,
      wordBlock 18 60 0x2f688bdaa358d8d91336864da3136c0cdb1337650e01d390b4e48539234e6ca39e48eacc3ac6ceba44d8b936364dd2537614dd89574955e4559035656d5cd45759166ca5a52969585b0b73360ccd933481cda073686cdc473b61d444f511bd456f52f4d52075689d5b475749d82b7611bd8d936485d923766892d404bba159d2b30aecca1b674a ++
      wordBlock 18 56 0x58eb0d68654d7153942dbd8d6d636a0ce7aa3aa2ceda23b690edaa3b6b130364c8d933604de4539924e6a9503654d9156d65652d599256d71635c5a52169925b6ab34a8cd4033900cec075310d5a1b56d6d656f5b03d6c4f5b5cd80b76883da4036903da4636a89daa2f6b192c0b8b5002d8d8b7012de44b7a92dea8bb01⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h2 : BetaIrreducible18Modes.m3268.check models[3]! input2=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input3 : Chunk := ⟨345,
      wordBlock 18 60 0x2ed84bdaa340ccd7163664cda1b368ccdb0336c6cdd9438074e11d396b4e81a3a408e91a3a86ceb4c3ae9132664d919374a4dd8537624f6a9503355bc5574955e45581b5664d5cd459b2968405b0b56c62cc99b3364cdc1b3712ced875113d4bd35300d4c1b56d1d5c4b5716d94176702da568bba135e45384259d2968425a56b3306d8477674a ++
      wordBlock 18 41 0x334603a6a93d0554d736b032dbd8bda537690e1ad39ea8ec1d3b654eda43b6b53076549195b5c58d933076cc45b32f6cd4173549cd99b36f6d41db5500d55275672d5b5b56f6d6d335b5cd947765492d414b5a12d8c8b7062de44b792⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h3 : BetaIrreducible18Modes.m3268.check models[3]! input3=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input4 : Chunk := ⟨346,
      wordBlock 18 60 0x36e4cdba3390b4e51d396b4e70239e48e9023a468eb193ac6d33664d8b936364d91936664dd39382a4ed853c64540cd5244549d1563255d25581b5640d595b571115d6458075624459d2568435b1933166cc91b3266cd20734a9cd4073681cdc0b3b61d41cf5113d446f5274d52075689d89136505d9a276749da40b6b4c3a8715843d5c47611d ++
      wordBlock 18 49 0xdc1c5a6ab56462ea04bda539ea8ea8b3b654edad4c1d931664e6a93da5559195b5c59e49682a5a52169925ad2d6da55b6b73676cec075b5cd82af614bd92236489daa2f6b4b2d204b62e2d8d8b7012de48b9022ec04bda22f6a8d481358c8d63635c04d99336870da3436c0cdb13⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h4 : BetaIrreducible18Modes.m3268.check models[3]! input4=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input5 : Chunk := ⟨347,
      wordBlock 18 60 0x368ccda3436e50dba137650e48d396b4e6ca3a86ceb4c3ae9133664d8b936464dd3937664e1013c65540cd5244549d156d155e45581b5656d5cd457651624459b29681b5a10168435a5296a1c5b0b3302ecc2b73166cc91b3266ccd933762cdd9b5073d456f5234d4a0356d1d82b7615bd9217648ddaa336b4c2ee84d7914f589584359d2b5284 ++
      wordBlock 18 49 0x35666d9194ec8dd591b6065da10cb4853606ce7aa3a648eb4b3b694edad4c599394a4e6495992568715b4c56d716dadcc8bb3236cd2033485cd2a334adcd5873666cd9db36d2cdbc75480d55275676d5d3b5b5cd852f6549dad2cb5a12d8d8b7922dea4bb612f688bdaa358d8da1c⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h5 : BetaIrreducible18Modes.m3268.check models[3]! input5=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input6 : Chunk := ⟨348,
      wordBlock 18 60 0x358d8d9933686cda3336c0cdb1337650e01d390b4e485396b4e7023a068ea193a86cea8c3ac6ceba44d8a9362e4d8d938404e4093c654f6a95244549d1581b5610159035664d5c445765162445a1016c1a5b0b732aecd2073681cdc4b5033d444f511bd49d35481d5a275712d82b76485d92376689da40b691a2d0a55631cc2bb3286d84776284 ++
      wordBlock 18 50 0x5a6a0ec8d4c1d53d054f45567a259ea969aacc1d4b4312dbd8ba312ea04bda535b58e7aa3ac0ceda53b6b532364de8937aa4f4095240549c1626459e49682a5a6496ccdcc8bb3236cdbdb3a81d5a1b568ed5b5b5a84d6a335b1bd80b4b5052d8b8b6362dc48b7a22e408bba42f6a8d481⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h6 : BetaIrreducible18Modes.m3268.check models[3]! input6=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input7 : Chunk := ⟨349,
      wordBlock 18 60 0x4d999374e4dd9939024f1095073549115274559c9581b561cd595b57111624459b29681b5a10169025a56d6c1c5b0756c2c5b0b56c64cc0bb3166cc99b3364cd20734a9cdd9b5073d456f5274d4c035306d4d935481d5a075689d5b475716d82b7615bd8d736485d92376689d9b2b67022d0a4d6313a87138425610d6842cc2bb3286ccc1b3366 ++
      wordBlock 18 50 0x2f214d68635a38dc1c3b234b68e2e8c4bc2d2f448d6813606cda893aa24ec1d3b0b0ec2d4c1d931664cd91574e56d7163645998b3666cd9db3a81d447b614bdad2cb4812d400b6292d8d8d48135b44d71235c58da1c368cce42d39214e6ca39c08e9023a468ea1b3ad3133664d9193662⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h7 : BetaIrreducible18Modes.m3268.check models[3]! input7=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input8 : Chunk := ⟨0,
      wordBlock 18 60 0x25c4897922a870aa3131e48c7aa460691d5c47591295b4b1912d64518a94631520ad484384a1a12ae870721c2a888d22ac98abc62c1d908da42f692a264ac9259d89a64299d8aa64319d8ca7345ab91cad49a252cad51a254cad86c6e1d12874562b1b8b4764d1225b589b5c29bc4cb4b45b592da5536aa1b5c8b6964b4b936a8a631518ca1a1c ++
      wordBlock 18 20 0x29334ab5c31a24c6c931bc4c6f6474491daa476b546f15264d4d125364a1366876aa2a648ad722b638ad9095ad⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h8 : BetaIrreducible18Modes.m1810.check models[3]! input8=true := by
  apply ModeRow.check_shared (columns := Suffix31112.fits)
  all_goals decide +kernel

def input9 : Chunk := ⟨1,
      wordBlock 18 60 0x4b591481b520cd495b848ba12a88734a2234888da2280928ce4cad29114a6762a98caa6431100c470329cd28804b2b54880522214cad84c5a131e8744a231890c024d12252a096d626d70c4c831b28c6f232d2d16d6464411918466411dac4a4612da551b2946f2876b2227088e822c65909c24b4b256a09716316a14672870b21cac88bc242f0 ++
      wordBlock 18 12 0x888b896662ad7148d05244149908ad70a5182a870aba44a06d295b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h9 : BetaIrreducible18Modes.m1810.check models[3]! input9=true := by
  apply ModeRow.check_shared (columns := Suffix31112.fits)
  all_goals decide +kernel

def input10 : Chunk := ⟨3,
      wordBlock 18 60 0x8b5924b4925460962e25e48a41d2a8c4c5a931ea92c1d518c5487052529495a848ba123684a1a1cd28b0762cad92a264ac9930b4944029180a470299d8c440311c116ae472b5468951a394cad84c1a131084c7a1d1288c022318934489b5c2ad64c4c831b291716463411910473511d94476b126f14a4621dac8ad862ba1909c1467288bc242f0 ++
      wordBlock 18 13 0xc41d4b234a4cd2ad70ab6432d251daa534494d92876aa2b5c8ad922ba4⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h10 : BetaIrreducible18Modes.m1810.check models[3]! input10=true := by
  apply ModeRow.check_shared (columns := Suffix31112.fits)
  all_goals decide +kernel

def input11 : Chunk := ⟨7,
      wordBlock 18 60 0x92c4e4d1a29234a4c85244d49908499a136029460aba432c6d287051d2612a890aa24cad291d4aa6449a25288051a254883522a213068744a231890c024b1b9344894a825b58ab6131220c4c831b28c6f232d2d16d6464411990476511dac4a46146ca87652227088d822b618b6964270256a09716316a119584a5612c65519ca22f090bc24a8b ++
      wordBlock 18 4 0x25998aa744b23546a9⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h11 : BetaIrreducible18Modes.m1810.check models[3]! input11=true := by
  apply ModeRow.check_shared (columns := Suffix31112.fits)
  all_goals decide +kernel

theorem span3268 : BetaIrreducible18Modes.m3268.Ranked models[3]! BetaPrefixes.p331 128 136 :=
  ((((ModeRow.Ranked.leaf (j:=128) (ids:=BetaPrefixes.p331) input0 (by decide +kernel) h0).append (ModeRow.Ranked.leaf (j:=129) (ids:=BetaPrefixes.p331) input1 (by decide +kernel) h1)).append ((ModeRow.Ranked.leaf (j:=130) (ids:=BetaPrefixes.p331) input2 (by decide +kernel) h2).append (ModeRow.Ranked.leaf (j:=131) (ids:=BetaPrefixes.p331) input3 (by decide +kernel) h3))).append (((ModeRow.Ranked.leaf (j:=132) (ids:=BetaPrefixes.p331) input4 (by decide +kernel) h4).append (ModeRow.Ranked.leaf (j:=133) (ids:=BetaPrefixes.p331) input5 (by decide +kernel) h5)).append ((ModeRow.Ranked.leaf (j:=134) (ids:=BetaPrefixes.p331) input6 (by decide +kernel) h6).append (ModeRow.Ranked.leaf (j:=135) (ids:=BetaPrefixes.p331) input7 (by decide +kernel) h7))))

theorem span1810 : BetaIrreducible18Modes.m1810.Ranked models[3]! BetaPrefixes.p331 0 4 :=
  (((ModeRow.Ranked.leaf (j:=0) (ids:=BetaPrefixes.p331) input8 (by decide +kernel) h8).append (ModeRow.Ranked.leaf (j:=1) (ids:=BetaPrefixes.p331) input9 (by decide +kernel) h9)).append ((ModeRow.Ranked.leaf (j:=2) (ids:=BetaPrefixes.p331) input10 (by decide +kernel) h10).append (ModeRow.Ranked.leaf (j:=3) (ids:=BetaPrefixes.p331) input11 (by decide +kernel) h11)))


end Seven.GateBits.BetaIrreducible18Rows20
