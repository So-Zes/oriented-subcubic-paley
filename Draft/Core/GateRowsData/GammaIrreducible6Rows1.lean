module

public import Draft.Core.GateComputedColumn
public import Draft.Core.GateRankedSpan
public import Draft.Core.GateRowsData.GammaIrreducible6Modes
public import Draft.Core.GateRowsData.GammaPrefixLists

@[expose] public section

/-! # Scalar-representative centre-word blocks -/

namespace Seven.GateBits.GammaIrreducible6Rows1

def input0 : Chunk := ⟨0,
      wordBlock 15 60 0x4a9aac715ce45498e631dc6469c99b20dc46b8bab189a35c86c70e561cec3a28754904ea0ed42ba8cd12a2a7714f12a9855722b095632ae65672ad6581e704ce0bb419b88d319ca3b947899135230e565cb8b98d532aa6754d52233c5958e961d5442eaa965570aca581d71aca3c54b0b ++
      wordBlock 15 6 0x9d318d2395473a91d224ed⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h0 : GammaIrreducible6Modes.m1058.check models[2]! input0=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input1 : Chunk := ⟨1,
      wordBlock 15 60 0x91a7266e61511ae244c5858b5b179630246b90d8e1c1439d87450e951d5242ba866d1122334481290352a2a7895442ab91584ab195732b095696ad658267066e0d5c409881b182a34546b18e151e26409489a91872b2e5c5ccaa9aa44678e961d5442ea9ac5570c0eb8d651e2a585cd2a ++
      wordBlock 15 4 0x394472a958e2b9c⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h1 : GammaIrreducible6Modes.m1058.check models[2]! input1=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input2 : Chunk := ⟨3,
      wordBlock 15 60 0x90a644b8913146d2c2c5d58bcb181231366c70e521cac3a2874a8ea9205d413a82d519a246d4ee29e2544daa2154b8a985584ab195732b4b6059c12b826705da19b440988d311b630546b18ee51e26409489a9137296e6354caa9aa44678b2b1a5c3a589ac552caca58d651e2a585cd2a ++
      wordBlock 15 6 0x115222b44a1aa9915862b1c⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h2 : GammaIrreducible6Modes.m1058.check models[2]! input2=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input3 : Chunk := ⟨7,
      wordBlock 15 58 0x9d31caa5539214e469c953951641b8897175631a06a70e969d5240ba8cd91b8246d4a8a9ad94602a5b55c6ab91672ad2d5acb02ce099c2b086e113a22a045488f1d226e46148c394b72b2e5c5ccaa99d534b66a910ee233c5958c4c1d5442ea867544c2ca581d705ce3594b0b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h3 : GammaIrreducible6Modes.m1058.check models[2]! input3=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input4 : Chunk := ⟨8,
      wordBlock 15 44 0x5618ac7089712202f2c74a8ea9215d4810903540c299855c6b0956b2c0b3826708c215844288b11204a409c89b95972e2e6554d5221dc4678c0818983a5875510baa19d4440a262075c4088d651e2a585cd2a⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h4 : GammaIrreducible6Modes.m1058.check models[2]! input4=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input5 : Chunk := ⟨9,
      wordBlock 15 47 0x1264d58e2c6580e7234e4a998133a54754902ea13544608b81206a8585180a96d571ac255acb08c2236c4e88c151e3a409c8c39417296e565cb8b99d535488cf14682cac6040e961d5442ea867511040eb82e710222344d2a⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h5 : GammaIrreducible6Modes.m1058.check models[2]! input5=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input6 : Chunk := ⟨10,
      wordBlock 15 48 0x39552a2c83711ae24405d58bcb1d143a5482d509aa15d470095154cc2a5b54b8b596035c0b385610e0221445888c15204e44dca0b94b72e2e6354caa233c5958c08189834b874b10baa19d4440a261652c17388111aca3c54d2a⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h6 : GammaIrreducible6Modes.m1058.check models[2]! input6=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input7 : Chunk := ⟨11,
      wordBlock 15 52 0x95164880bab185035c87290e561d5246e090212a2a6b650b0a3014cc2a5b55c6ab91672ad6581670ac21b844e88a91162230548139137230e505ca5b95972e2e6354caa9aa443b8a341810313075510baa2205130b296075c173881111a2359478a⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h7 : GammaIrreducible6Modes.m1058.check models[2]! input7=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input8 : Chunk := ⟨12,
      wordBlock 15 48 0x932701ce46996522f2c604ce95205d413a866d17023364810a30152daa5c55c6b396079c133846113a232946728f1d204e44d4a0b94b72b2e5c5ccaa99d443b88cf146830206970e96219d4440b296075c40888d11aca585cd2a⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h8 : GammaIrreducible6Modes.m1058.check models[2]! input8=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input9 : Chunk := ⟨13,
      wordBlock 15 59 0x4b98e5548d392a72a2cbab181231a06b90e0a1ca43a2874a8ea923704a80951535b28c054b8ab8d5722c2559cab4b56b2c0b381e70ac21b844e88a81152230546728d151c2a3b948129137230a461cacb98d532aa6754d5221dc6260d2e1d2c3aa885d544c2ca581d705ce3594d2a⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h9 : GammaIrreducible6Modes.m1058.check models[2]! input9=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input10 : Chunk := ⟨21,
      wordBlock 15 55 0x72a958e467191a125425c491ae29d054a0bcb18503aa4817504ea3804f12a161460299854c2ab91672ad6581db05d61b8438088db142229445408a911a2a3b947898f1d226a46048c2995533aa6a910ee233c51a0e961d5442ea86751982a59594b0cc223446b2⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h10 : GammaIrreducible6Modes.m1058.check models[2]! input10=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input11 : Chunk := ⟨22,
      wordBlock 15 51 0x44b891317963a54754919b2370481a9ad946029985442ab91584ab19584ab291696ad658561103621444e88a1114a22a045888c151ada38547328ee51e3a408481291812c266a910ee233c6040c4c1d2c3aa885d5110233051310cc22044d2a⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h11 : GammaIrreducible6Modes.m1058.check models[2]! input11=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input12 : Chunk := ⟨23,
      wordBlock 15 54 0x158e2c6528505d58c68199836387050e951d5240ba8b81206a54550b0a3014cc2b9959cab596076c17582ed08c2206c42888db13a229445888c151c2a39947728f13204240948c096133548a3418103a5875510baa19d44408cc152caae1866110222344d2a⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h12 : GammaIrreducible6Modes.m1058.check models[2]! input12=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input13 : Chunk := ⟨24,
      wordBlock 15 49 0x467192a12e24b29179632a074a92a2a6714ee29e2552e2a615732b5960bac370870110a2236c5408a91194a339468a8e151cca3c4c78e9021226a6354caa233c51a0c08189834b874b10baa19d4440a26152caca5881111a23594d2a⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h13 : GammaIrreducible6Modes.m1058.check models[2]! input13=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input14 : Chunk := ⟨25,
      wordBlock 15 60 0x95924898a14179630a06340e0a1ca4395873b0ea920ed41ea88c11582380481a951535b28585180a661510aae4584ab3956b2c0ed82eb08c21584380885111b627445888d151dca3c74810913523024614caa99d535488cf146830206260eaa21754440a26152caae1594b102223446b2 ++
      wordBlock 15 3 0x11946338c8d0⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h14 : GammaIrreducible6Modes.m1058.check models[2]! input14=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input15 : Chunk := ⟨26,
      wordBlock 15 54 0x2328c67195925948bcb1cec3a54817504ea19e481a99c54cc2a5c55c8b095672ad2d81db08c21c0442888db13a228445288b11194a339468a8e151cca3c74810913523026354caa21dc4678a34181034b874b1110233054b2ab85652c330881111a23594d2a⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h15 : GammaIrreducible6Modes.m1058.check models[2]! input15=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input16 : Chunk := ⟨27,
      wordBlock 15 60 0x2ca45d58c0c1ae436387290e561cec3a54754902ea09d42ba8dc1206a5414ee2a061510aa5c55c8ac2558cac2559cab4b56b2c0ed846110a2236c5088a51150230546728d151c2a3b948109025226a4614b0998d532aa6754d5230206970e961d5442ea88811982ca5866110223594d2a ++
      wordBlock 15 5 0x47318ee325408971226⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h16 : GammaIrreducible6Modes.m1058.check models[2]! input16=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input17 : Chunk := ⟨49,
      wordBlock 15 48 0x62ecd605d30bca5a3374b129a25656af23634ed71dae4b6176c32e8a60edca9b9a2b42d6942d305a66b5666ae4d617ac735ce6ca5da59b5559c334696a82e309d70bca2a6694e12aa0d651b18775531c26545cf15a26b4616b0c⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h17 : GammaIrreducible6Modes.m1058.check models[2]! input17=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input18 : Chunk := ⟨50,
      wordBlock 15 43 0xd515ac0b6b67543466e9625344ad6d634ed725b0bb8297453112650dd025a06b461e942d305ac2f58e6b8cd739b28b696ed55644cce19d70bca27a554cd29c256b1b18775531c2640dca8b9e2b44d6b0c⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h18 : GammaIrreducible6Modes.m1058.check models[2]! input18=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input19 : Chunk := ⟨52,
      wordBlock 15 48 0x6b02dad9d30bca5acad5adabc4d853b107626ed2e5b0bb6197152e525d14baa582771826445c8db9437345681ad285a60b4cd6a5bd539ac2f58e6ca5da5bb549913338668d2d505e513d2aa6695506b28d6b1cf15a26b52e6b0c⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h19 : GammaIrreducible6Modes.m1058.check models[2]! input19=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input20 : Chunk := ⟨56,
      wordBlock 15 60 0x666cce99aa2b6566d6ce209d723ca57954f4b5ea93d62a5894d129ba5540acad5acab5b5853b137634eca1d953b307696ed71dae4b61772931a2646dca1b95372c6e68ad105a2634606942d4b7aa735666ae4d617b293652ed2ddaaac3b99c338c2794545cec61dd54c33b951744d68c2 ++
      wordBlock 15 3 0x15dcb3a56752⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h20 : GammaIrreducible6Modes.m1058.check models[2]! input20=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input21 : Chunk := ⟨57,
      wordBlock 15 54 0x1b9b3d65b546ccd99d335457024e209e113d527ac542ce879d19ba6894e1ac095883b137634ecc1dae3b6176c32e0a5d14ca1b9a2b409681ad187a50b4c1699ad419ac2f58e6ca2da5bb55587733867944f4aa99a5813b18775530cee40dca8b9e2b44d6b0c⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h21 : GammaIrreducible6Modes.m1058.check models[2]! input21=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input22 : Chunk := ⟨58,
      wordBlock 15 53 0x3676784ac5d99d335456f1ce049e353d527ac5466e9125344aca5604ac29d953b307696ed71db0cb82974531126344ca1b96373056652ce15a04b40d685ad181a50b5066a5bd639b4b76aab3867184f4aa8b9d334b027630eeaa619dc81b95174616b0c⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h22 : GammaIrreducible6Modes.m1058.check models[2]! input22=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input23 : Chunk := ⟨59,
      wordBlock 15 59 0xd9db5c5b176674cd515b5938127104f089e353ca5795542ce9825652ad65604ac29d883b137650eca9d983b4b96c32e2a5ca4ba299117236e54dcb1b994b345670ad025a06b4416898d305a66b52deb1cd949b297696ed55670cf289e955173a669604f0cee545cf15a26b52e6b0c⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h23 : GammaIrreducible6Modes.m1058.check models[2]! input23=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input24 : Chunk := ⟨60,
      wordBlock 15 60 0x654ccb1997335456d6ce209cc13c6a794af2a9ea93d62a6894dd29c05540aca55acab5b5812b0a7626eca1d953b307696ed71dae4b94983b71a26380c8119537345685ad105a2634606942d305a66b52dea9cd599ab936526ca5daaac3b9c613ca2a2e7604ec61dd54ca8b9e2b44d68c2 ++
      wordBlock 15 3 0xd315e72b176⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h24 : GammaIrreducible6Modes.m1058.check models[2]! input24=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input25 : Chunk := ⟨61,
      wordBlock 15 53 0x34c56e6ccc1999b33a67024e209e113c6a794af3aa8cdd386b025614ec69d983b4b96b8ed85db0cb8a97292e8a646dca1b96172c6e60acca59a2b40d6882d181a96f54e6b0bd949b297696b0ee670ce309e513d2aa669604ec61e19dd135a30b52e6b0c⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h25 : GammaIrreducible6Modes.m1058.check models[2]! input25=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input26 : Chunk := ⟨62,
      wordBlock 15 60 0x6ca4dad9c413ae47844f1a9e52bd527ac54c129a25540ad6d620ec4dd943b2a76972d71dae4b6197052e2a5ca4ba2991b7286e54dcc15994b345670ad025a06b42d6882d131a50b5066a9cd5c9ac736526ca5da5bb55587738c27944f4aa8b9d334b1877553206e545d135a30b52e6b0c ++
      wordBlock 15 8 0x784af396bab3176654ccb199733545⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h26 : GammaIrreducible6Modes.m1058.check models[2]! input26=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input27 : Chunk := ⟨70,
      wordBlock 15 52 0xa5095e5ad4e5b1cb739735199b33a66b02e985e52d2c4a6094cc29a25789af236302d725b0cb9497453076e46dca9b963734568c0d285ab335726b1cd94bb4b36aab0ee670cd1a5aa0b8c279454cd29c25541aca375530cee384ca8ba26b4616b0c⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h27 : GammaIrreducible6Modes.m1058.check models[2]! input27=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input28 : Chunk := ⟨71,
      wordBlock 15 60 0xa5095e5ad4e5b1cb7397353096e42d666cce99b5b39427442ec25eb152c4a6895adabb8d810b1816b92d84db0cb8297292e8a615dc6099027286e54dcc159c2b409681ad181a50b5066a9cd5c9ac735c66b9cd949b4b76aab0ee644cce19aa0bd2aa6694e12aa0dd54c70990372a2eb0c⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h28 : GammaIrreducible6Modes.m1058.check models[2]! input28=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input29 : Chunk := ⟨72,
      wordBlock 15 57 0x5a1cac2d5d5ad8e3176666cd305aa035817180e509d10bd527ac545da91a5304a6895106bc4d810b1816b86d84db0cb82974530aee46dc98b94372a6e58dcc159c2b409681ad181a50b5066a59d639b4b76aab22668d2d505d70bd2aa6695506b28dd54c33b90372a2eb0c⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h29 : GammaIrreducible6Modes.m1058.check models[2]! input29=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

theorem span1058 : GammaIrreducible6Modes.m1058.Ranked models[2]! GammaPrefixes.p32 0 30 :=
  (((((ModeRow.Ranked.leaf (j:=0) (ids:=GammaPrefixes.p32) input0 (by decide +kernel) h0).append ((ModeRow.Ranked.leaf (j:=1) (ids:=GammaPrefixes.p32) input1 (by decide +kernel) h1).append (ModeRow.Ranked.leaf (j:=2) (ids:=GammaPrefixes.p32) input2 (by decide +kernel) h2))).append (((ModeRow.Ranked.leaf (j:=3) (ids:=GammaPrefixes.p32) input3 (by decide +kernel) h3).append (ModeRow.Ranked.leaf (j:=4) (ids:=GammaPrefixes.p32) input4 (by decide +kernel) h4)).append ((ModeRow.Ranked.leaf (j:=5) (ids:=GammaPrefixes.p32) input5 (by decide +kernel) h5).append (ModeRow.Ranked.leaf (j:=6) (ids:=GammaPrefixes.p32) input6 (by decide +kernel) h6)))).append ((((ModeRow.Ranked.leaf (j:=7) (ids:=GammaPrefixes.p32) input7 (by decide +kernel) h7).append (ModeRow.Ranked.leaf (j:=8) (ids:=GammaPrefixes.p32) input8 (by decide +kernel) h8)).append ((ModeRow.Ranked.leaf (j:=9) (ids:=GammaPrefixes.p32) input9 (by decide +kernel) h9).append (ModeRow.Ranked.leaf (j:=10) (ids:=GammaPrefixes.p32) input10 (by decide +kernel) h10))).append (((ModeRow.Ranked.leaf (j:=11) (ids:=GammaPrefixes.p32) input11 (by decide +kernel) h11).append (ModeRow.Ranked.leaf (j:=12) (ids:=GammaPrefixes.p32) input12 (by decide +kernel) h12)).append ((ModeRow.Ranked.leaf (j:=13) (ids:=GammaPrefixes.p32) input13 (by decide +kernel) h13).append (ModeRow.Ranked.leaf (j:=14) (ids:=GammaPrefixes.p32) input14 (by decide +kernel) h14))))).append ((((ModeRow.Ranked.leaf (j:=15) (ids:=GammaPrefixes.p32) input15 (by decide +kernel) h15).append ((ModeRow.Ranked.leaf (j:=16) (ids:=GammaPrefixes.p32) input16 (by decide +kernel) h16).append (ModeRow.Ranked.leaf (j:=17) (ids:=GammaPrefixes.p32) input17 (by decide +kernel) h17))).append (((ModeRow.Ranked.leaf (j:=18) (ids:=GammaPrefixes.p32) input18 (by decide +kernel) h18).append (ModeRow.Ranked.leaf (j:=19) (ids:=GammaPrefixes.p32) input19 (by decide +kernel) h19)).append ((ModeRow.Ranked.leaf (j:=20) (ids:=GammaPrefixes.p32) input20 (by decide +kernel) h20).append (ModeRow.Ranked.leaf (j:=21) (ids:=GammaPrefixes.p32) input21 (by decide +kernel) h21)))).append ((((ModeRow.Ranked.leaf (j:=22) (ids:=GammaPrefixes.p32) input22 (by decide +kernel) h22).append (ModeRow.Ranked.leaf (j:=23) (ids:=GammaPrefixes.p32) input23 (by decide +kernel) h23)).append ((ModeRow.Ranked.leaf (j:=24) (ids:=GammaPrefixes.p32) input24 (by decide +kernel) h24).append (ModeRow.Ranked.leaf (j:=25) (ids:=GammaPrefixes.p32) input25 (by decide +kernel) h25))).append (((ModeRow.Ranked.leaf (j:=26) (ids:=GammaPrefixes.p32) input26 (by decide +kernel) h26).append (ModeRow.Ranked.leaf (j:=27) (ids:=GammaPrefixes.p32) input27 (by decide +kernel) h27)).append ((ModeRow.Ranked.leaf (j:=28) (ids:=GammaPrefixes.p32) input28 (by decide +kernel) h28).append (ModeRow.Ranked.leaf (j:=29) (ids:=GammaPrefixes.p32) input29 (by decide +kernel) h29))))))


end Seven.GateBits.GammaIrreducible6Rows1
