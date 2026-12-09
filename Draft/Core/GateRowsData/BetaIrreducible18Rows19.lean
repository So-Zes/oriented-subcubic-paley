module

public import Draft.Core.GateRowsData.Suffix311111
public import Draft.Core.GateRankedSpan
public import Draft.Core.GateRowsData.BetaIrreducible18Modes
public import Draft.Core.GateRowsData.BetaPrefixLists

@[expose] public section

/-! # Scalar-representative centre-word blocks -/

namespace Seven.GateBits.BetaIrreducible18Rows19

def input0 : Chunk := ⟨320,
      wordBlock 18 60 0x1891063a41911464851932465051a408691a1a64a30ae8c8ba32368d20634a98ea063c2d8f68a5033948da524494a0256d19686e5a8496b465af197652601d9a8666a1b9ab266c2d9b2366cd5cc0bb3686cdaa73712ce40b5481d58c75712d640f5913d823760add92176505d9a276712da40b691a1664c64cd8ca1a528498a133286d4a13611d ++
      wordBlock 18 52 0xd1d7521eda0a85a84998ab38a8d435b662adac0c34450d69436f60eb243da516e5069aa1b6546da51b6b633a08e8c63af18ee923c658f69660adcc8bb3236cd417362ecd8db36d6cea075236d5a3b56d6d6c6f602dda20032f60ce8034810d6b439920f6a8527414bd853941532456d11640c5d94⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h0 : BetaIrreducible18Modes.m3268.check models[3]! input0=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input1 : Chunk := ⟨321,
      wordBlock 18 60 0x1921464c919b2868421a4086b5c8c2ba32368c99a32ae8d2a63a818eb263c2c8f0b6503394912528694bda5a1c968d25a8196a265ac996b465cd298076621c9923664cd9a86e6a899b0766c2d9b32b302ecc99b3364cd20734a9cda3b3706cdd3b3766d48d35244d4c035481d58c75689d5c5b60add8d936485d9c0b6902193363286cca1b3366 ++
      wordBlock 18 52 0xda0ac531e0f40863181b40832d60d3c435000dd983cd214c18550016d305b64173486b4b1b3346cd28da1a36f68e8c63c859406e521c958da568196d72608d982b6622ccc0db3264cea07511ed5b5b595bd6d73614bda4036918dad2c32f60cc1834c90e34839021491052f01610c58d01656c6244⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h1 : BetaIrreducible18Modes.m3268.check models[3]! input1=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input2 : Chunk := ⟨336,
      wordBlock 18 60 0x39234e4cd396b4e70239e48e9023a468eb1b3ad3133664d8a936364d919374e4dd9939024f1913d64549115274559d9581b5644d595b5664d5c445891168435a56d6c1c5b193302ecc59b3266ccd933481cd2a73766d40cf5073d444f511bd49135274d52075689d5c4b60add89136364d9217648dd9a2769022d0a4d6313a87330aecca1b611d ++
      wordBlock 18 47 0xdc1c3b23569aa2ea04ba892f694e7aa3b654eda23b6b530764c59937a24f6955a7456d715d9259e49682a5a6496b4b5b3356da55b6b73236cd9db3a81d5a1b56d6d6c6f6b4b2d414b62e2d8d8b7a22e408bdaa35204d63635bc4d99336870da3336c4cdb1b36e4ce42d⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h2 : BetaIrreducible18Modes.m3268.check models[3]! input2=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input3 : Chunk := ⟨337,
      wordBlock 18 60 0x36870da33368d0db9437650e48d39400e5ad39b28e7023a468ea1b3aa30eb4c3ae9133664d919374e4dd9939024f1093c65540cd5244549d156725606d58335656d5c4457651624459b29695b5b0b16c45cc2b73266cdc5b3766d40cf5073d456f5274d4c1b5712d5c5b60add856f6364d9217648dd9b2b6702daa30ea1c4e10958435a10b3306 ++
      wordBlock 18 54 0x3b235682b2d214b9122f694bdad3606cd91237690eb4b3b654eda53b6b0edad4c1d931664cd913dad566415d1258d9166625b3496d025b6556daccc0db3076cc3db3264ccbdb3485cd2a33662cd99b36f6d447b5310d54035672d5bcb5706d5d3b614bdad2cb5ad2d8b8b6362e408bba435400d63635c48d716⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h3 : BetaIrreducible18Modes.m3268.check models[3]! input3=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input4 : Chunk := ⟨338,
      wordBlock 18 60 0x2d8d8bb012ed84bba435204d6363644cda19368c4db0336c4cdb9437650e01d390b4e4cd396b4ea193ae9136294d8d937494dd8538404f1913c65549115274558d957495644d595b571115d9458075624459d25695b5b0b73300cd20734a9cda1b3701d444f511bd456f5481d5a275749d82b7611bd9217648dd9a276a8c2d0a4d711cc2bb3286 ++
      wordBlock 18 57 0x368ab35a1961adcc1d4b6f62e8c4ba812f694d6d636a10da8b386b4ea843aa2ceb4b3b654eda53b6b530364c8d932644cd8150365456d5240549c15990580b562645a40d69485a52d6b5b5b3356daccc99332f6cd2a33500cec075686d5a3b56d6d656f5b1bd80b76264d95276883da4036a8bdad2f6b592c0b8b4812d8a4b62e⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h4 : BetaIrreducible18Modes.m3268.check models[3]! input4=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input5 : Chunk := ⟨339,
      wordBlock 18 60 0x38074e48539234e4cd39b28e71239e48e9023a864eacc3ad30eba44c99936764dd2937624e4093b61559d9574955e4558405765166ca5a1016c1d5b0b56c625b56b302ecc99b3364cd20736a9cdc5b3761d4c035306d52075681d5a2756d1d5c4b5716d5d27608dd82b76364d92176702da408bba14e1093c6259d2968425a56b30aeccc1b674a ++
      wordBlock 18 46 0x34478d6863b235535cd435b531e2ea24db5c39ea8eda23b690edaa549195b5c5757163645b6ab3036cd99b3676cdbdb3a81d41db5116d4d7356d6d6d736489da460b4812d684b6362de44b7a92dea8bb612f688bdaa358d8d71636864da3136e50dba136e90dd94⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h5 : BetaIrreducible18Modes.m3268.check models[3]! input5=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input6 : Chunk := ⟨340,
      wordBlock 18 60 0x2ed84bdaa340ccd7163664cda1b368ccdb0336e4cdba338474e42d396b4e6ca39e48e81a3ac64eb1b4c91932664d8a936464d99939024f0b55672559d957495606d58335610159035656d599359b2967495a10169025a5616c2dcc99b3481cd2a73716ced875113d456f5306d52075689d5c5b6505d9a2767022d40538424f0a96842ccc1b611d ++
      wordBlock 18 48 0x4f41569aa2da04b6a92dbd8ba812f694d68936a2cdd9239ea8ea8b3b074eda23b6b530764f695524656d6d5cd25764962405998b3676cdbdb3b01d59db56d6d6c4f5b1bd82af614bd92236489d95236549daa2f6b19dad276b4b2d204b4a92d8c8b7062dc58b7922de88b902⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h6 : BetaIrreducible18Modes.m3268.check models[3]! input6=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input7 : Chunk := ⟨341,
      wordBlock 18 60 0x36c0cdb1336e50dba137650e6ca3a86ceacc3ae91302e4cd9936664d9d9374e4ed853daa540cd5244549d1563655bc5574955e4559035656d5c445765166ca5a10d694a5a5616c1c5b0b33166cc91b3266cca033481cda0736a9ced875113d446f515bd49135280d52075689d5d27611bdad336b5c2d404bba135e45584359d2b3366d5c47674a ++
      wordBlock 18 42 0x3a20f564639ea8e9033aa2ceda23b690edaa4e64969035a5216daacd91b3666cd9db3b01d59db5b5cd822f60abd852f6488d92276500da40f6a89daa2cb02e2d204b5002d8d8b7012de44b7922dea4bda22f6a8d6363644cda1c368ccda34⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h7 : BetaIrreducible18Modes.m3268.check models[3]! input7=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

theorem span3268 : BetaIrreducible18Modes.m3268.Ranked models[3]! BetaPrefixes.p331 120 128 :=
  ((((ModeRow.Ranked.leaf (j:=120) (ids:=BetaPrefixes.p331) input0 (by decide +kernel) h0).append (ModeRow.Ranked.leaf (j:=121) (ids:=BetaPrefixes.p331) input1 (by decide +kernel) h1)).append ((ModeRow.Ranked.leaf (j:=122) (ids:=BetaPrefixes.p331) input2 (by decide +kernel) h2).append (ModeRow.Ranked.leaf (j:=123) (ids:=BetaPrefixes.p331) input3 (by decide +kernel) h3))).append (((ModeRow.Ranked.leaf (j:=124) (ids:=BetaPrefixes.p331) input4 (by decide +kernel) h4).append (ModeRow.Ranked.leaf (j:=125) (ids:=BetaPrefixes.p331) input5 (by decide +kernel) h5)).append ((ModeRow.Ranked.leaf (j:=126) (ids:=BetaPrefixes.p331) input6 (by decide +kernel) h6).append (ModeRow.Ranked.leaf (j:=127) (ids:=BetaPrefixes.p331) input7 (by decide +kernel) h7))))


end Seven.GateBits.BetaIrreducible18Rows19
