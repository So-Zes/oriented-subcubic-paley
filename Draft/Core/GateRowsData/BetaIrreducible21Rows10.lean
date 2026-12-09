module

public import Draft.Core.GateRowsData.Suffix211111
public import Draft.Core.GateRowsData.Suffix31121
public import Draft.Core.GateRankedSpan
public import Draft.Core.GateRowsData.BetaIrreducible21Modes
public import Draft.Core.GateRowsData.BetaPrefixLists

@[expose] public section

/-! # Scalar-representative centre-word blocks -/

namespace Seven.GateBits.BetaIrreducible21Rows10

def input0 : Chunk := ⟨7,
      wordBlock 18 60 0x6ad65ab61700adc033706adc840721c1c88072221c8a872649c9aa72a2dcb4ba43ba9440a54029528a71529c64a73529d94a76b2a01da80d6a0f5a8476a440a91c2a4c9a9402a518ab196ada5b00aec033b04cec440b1322ccd2b344acd2ac40bb10aec447b115ec4a031300c4d9316d6c5c5b2280c8d832689c9bc72749d00cf414bd0ac34712 ++
      wordBlock 18 22 0xa93a6ac25b340b12aec4dd31616c595b1756c9a074632d1c09902e666419a5c66d71a01d68695a8406a161a8806aa65aaa1⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h0 : BetaIrreducible21Modes.m1009.check models[3]! input0=true := by
  apply ModeRow.check_shared (columns := Suffix211111.fits)
  all_goals decide +kernel

def input1 : Chunk := ⟨8,
      wordBlock 18 60 0x109c04488116a048ca12348494b1256c4992126aa121e848da128084aa212d6868721b5c870b21cd4876521dac8898222708a8662a998ab262ae18ad862c1d8b0962da590a0242b09282e4a1b92d2e4c2a9334a4ceac407b102ec42bb115ec4c031364c5b5b1716c80772035c82772260c89c322a0c8c632330c9a2726b1d00cf412bd05cf470a ++
      wordBlock 18 26 0x49981900113c0499a84aba1da48b2371266c5d5b208dc84d726a1d1c0812d604d7015a80644019180932424f10952425590958425a50a4602958⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h1 : BetaIrreducible21Modes.m1009.check models[3]! input1=true := by
  apply ModeRow.check_shared (columns := Suffix211111.fits)
  all_goals decide +kernel

def input2 : Chunk := ⟨10,
      wordBlock 18 60 0x31c28c73231e28c79231ea8ca0b328cccb0b32c6ccb4b45859162e45b591840461411858471511c64471b11d54475711d94498c5274949d8527714a10128704b07546f252101494b530a94daac407b10aec447b115ec4c031364c5b5b1716c8277211dc89832280c8a8322b0c8cc32689c9bc72761d04af4173d09c34280d0aa34300d1b2b474a ++
      wordBlock 18 19 0x320a5d01cf4113268709ba429400a5a5298c4a6f12a864ab192ad64aba131220c4a831400c52831b28c6f2⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h2 : BetaIrreducible21Modes.m1009.check models[3]! input2=true := by
  apply ModeRow.check_shared (columns := Suffix211111.fits)
  all_goals decide +kernel

def input3 : Chunk := ⟨14,
      wordBlock 18 60 0x39634e5ad39b28e70239c28e7123a870eb4c3ad70eb9c3ae91362e4d8d936464d99936764dd2539024f0a93c6255b4556f155d2557715604d59135650d59535656d5c44571515c64575915d9459b2968425a4696c1d5b0b632668cb1a32e68cbda3a818ea863ac98ed863cd28f3aa3daa949d2528494bd25a1b96a265d949891262849b2b66cd2 ++
      wordBlock 18 39 0xbae136e1136324f4493d92575116c2c5b4096da55b6b63c2294d125a1996d6e5c14975926a449a9926c259b0b26cc29b694b4a92d404b7922ed84d48135404d6d135bc4d71135e44da3336c6cdba439074e42d39234e585⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h3 : BetaIrreducible21Modes.m1009.check models[3]! input3=true := by
  apply ModeRow.check_shared (columns := Suffix211111.fits)
  all_goals decide +kernel

def input4 : Chunk := ⟨15,
      wordBlock 18 60 0x5a4696c1d5b0b56c445b1916d646c199b06e6c1d9b0ae6e109b9826e649ba896ea85bb61740cdd0737610dd8837644dd99376a25dba478075e08d786b5e9027a469ea447a971ea647aa31eb8c7ae72b02eac19ab0f6ad206b4a9ad326b4e9ad406bceaaf44abd2aaf68ad033b446ed133b5326d501b7112dd94b8076e445b9216ecd2bb40aed1a ++
      wordBlock 18 40 0x5b035d17376a31db5b76e31db9378695e98aad386b5a9b9036e58db96b6eccdbb6b5362e4dd2537614f1893daa558c556d155bc5574955d4557715604d58335610d59035650d59535656d5c54571915d5459b29674a5a1096902⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h4 : BetaIrreducible21Modes.m1009.check models[3]! input4=true := by
  apply ModeRow.check_shared (columns := Suffix211111.fits)
  all_goals decide +kernel

def input5 : Chunk := ⟨17,
      wordBlock 18 60 0x18e90648d1933465851963465ad1a30868ca1a408691a1a66a32268c8da32468ca1a32e68cbda3a818ea263aa18eb863b618f34a3cea8f68a3daa949d25a1b968ce5a899765262849ad326c1d9b2366cca9b34ab02eac19ab0f6ad206b4a9ad306bc62af38abd02af44abd2aaf6aad033b41ced113b446ed133b5326dc54b7192dcd4b8076ec64 ++
      wordBlock 18 33 0x25a8c96a665d649ae926da5b8176e40dbb18aecc2bb336ece2bb6b432c60d3a435490d58438d20e648527414dd0538414e5054811530454f11552459031650c59531656c599318910635c⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h5 : BetaIrreducible21Modes.m1009.check models[3]! input5=true := by
  apply ModeRow.check_shared (columns := Suffix211111.fits)
  all_goals decide +kernel

def input6 : Chunk := ⟨21,
      wordBlock 18 60 0x7a109e99a7a911ea5c7a991ea8c7ad31eb5c7ae31eba4ac0bab066ac1dab0f6ad2a6b4c1ad3a6b501af18abcd2af3aabd02af44abd2aaf68abdaab446ed4c9b53c6d501b7152dc64b7652e01db9236e4cdbb112ec64bb32aed12bb46b302ecca1b3306ccd9b3681cdc4b3749d40cf5113d44cf515bd49135284d4d135689d5ac7601dd82b766ca ++
      wordBlock 18 30 0x76a31db4cbb18aecc2bb38aedadccb9b36d6cdc473741d48d352b4d4d5366d26e109b9926ea25baa16ed85bba1740cdd0737620dd99376991da8176e51e01d78235e1ad⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h6 : BetaIrreducible21Modes.m1009.check models[3]! input6=true := by
  apply ModeRow.check_shared (columns := Suffix211111.fits)
  all_goals decide +kernel

def input7 : Chunk := ⟨22,
      wordBlock 18 60 0x1650c59531656c599318910636418e9064cd19614658d196b468c21a328691a8c89a32368c99a32e68ea063aa18ed863cd28f68a3daa9491252749686e5a8196a265ac9976526a8c9ab326c1d9b0b66c859b2b66cca9b34b302ecc91b3266cca1b3306cda2736a9cdc4b3749d40cf511bd44cf515bd49d35689d5c47601dd8237609dd8d736702 ++
      wordBlock 18 24 0x9b6566da5cd99b36f6d41cf514bd58c432f60d3a439020e608399214910527414d90537414e5053a41530454c91550455491640c5913⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h7 : BetaIrreducible21Modes.m1009.check models[3]! input7=true := by
  apply ModeRow.check_shared (columns := Suffix211111.fits)
  all_goals decide +kernel

def input8 : Chunk := ⟨24,
      wordBlock 18 60 0x39c48e78a3a870eb8c3ae70eba44d8b936664d9d937494dd8538424e4093c2a4f1893d624f6893daa55b4556f155d2558135610d59435654d595b571515d545765166ca5a109691a5a5696c1d5b0b56c645b59330aecc91b3266cca1b3306ccd9b3689cdd875033d444f515bd45cf5244d49d35284d4d935689d5ac756d1d5c47609dd82b7611d ++
      wordBlock 18 30 0x36bc53cd24f649694a5b0b16dadcc4bb3226ccb9b52b42d204b4a92d404b7922dea8bb6135204d6f1368ccdb0336c6cdb9436e90e40d390b4e48d39614e6ca39c08e70a⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h8 : BetaIrreducible21Modes.m1009.check models[3]! input8=true := by
  apply ModeRow.check_shared (columns := Suffix211111.fits)
  all_goals decide +kernel

def input9 : Chunk := ⟨0,
      wordBlock 18 48 0x26d70c7aa471b11d5c49bc52da5518a94daa86d721c14870722a998aa862af1936a8968e25b389b4c29b45160e49b452d154b6554c228b0562d959298e4b639308a4da229414a5ad3286d16765210d495b84a1a12f68ab262cad298c4aa19518c94c2a868721c2c32e8d174e⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h9 : BetaIrreducible21Modes.m1252.check models[3]! input9=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

def input10 : Chunk := ⟨1,
      wordBlock 18 52 0x29235290090b009b5c45d591d5c4a461482b520cd494b8707222e088e822ca59282e4cea258389b4c31680cb634583928d04a4412c554b6561b4c88b422d9590e824a2325400963629400c50031c491676461011c644a101481b5210e128484bda4280256a09a1c316a11c2c4b1961a1c88bc1174e⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h10 : BetaIrreducible21Modes.m1252.check models[3]! input10=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

def input11 : Chunk := ⟨3,
      wordBlock 18 54 0x31320c7aa464611d544757126f14a161494a8487a22608ad664cea936a8950825a389b4c26e31160e4753129104b05622d08b056426090b824d62936889500258d89ba4290b4a500296a4c50031e49167649d2528404b0b548425256a123684a1a2a898ab249716298c4aba1519c9474a88bc242f0531894d62⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h11 : BetaIrreducible21Modes.m1252.check models[3]! input11=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

def input12 : Chunk := ⟨7,
      wordBlock 18 53 0xc4c831bc91918466411dac4a461494b889c223608ad862da5909c24cea2522094c825620970e32d8d16ce4652127514a14128d04a4412c554b6562d959098242e090e824aa392d8c950026e90a501296b5184049d25495b84a1212f690a024cd225c58c5a8465612c65519ca1cac88bc24a8b29c454c62⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h12 : BetaIrreducible21Modes.m1252.check models[3]! input12=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

def input13 : Chunk := ⟨8,
      wordBlock 18 55 0x116164644119184654146f251dc94daa8487a12d6873b22a318abc62c25936a8950825a3896ce26b30c7a232d8d160e465211d4c49b4527914a5412c155368a1b4c92a8e4b63933889500258d89ba4290b4a50131400c79232c6d163649d25495b84a1a12f68ab262c2d90a00aa192ae851958498c5474a92a2e2cd5⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h13 : BetaIrreducible21Modes.m1252.check models[3]! input13=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

def input14 : Chunk := ⟨10,
      wordBlock 18 57 0xa58d29c04ab0984918c7aa459591c6c49dc52da5518a94daa86d721c1c8ad662b618b0962da5936a8948825421160e4652129504b4552d955368a2c158b65642a090d824a6392a8e4b6325400963629414a5ad31e48ca1b32c6d1676471911d644b0b5481b5210e12808aa264a1b26870ab19318c92958530aa1c2c32e8d174e⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h14 : BetaIrreducible21Modes.m1252.check models[3]! input14=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

def input15 : Chunk := ⟨14,
      wordBlock 18 56 0x7296eacadab4b6cd02471b12da5518a9901e64279915e668719b5c680d5a1a56aa85cb8ba417a90d6a43ba9c54a71b2a135a9475160e4984526d14b4552d95530894da2642399b4c6865690ceb018ecda2458d9167647591481b5210daa897210dc993a7192a4cda9416cd12498c54632530a990ae706aea0f5a8475174e⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h15 : BetaIrreducible21Modes.m1252.check models[3]! input15=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

def input16 : Chunk := ⟨15,
      wordBlock 18 51 0x12da566d71a1a56a461c9a872d2ea4f0b12a2c508b31aaccea4a34129104b6559b8c6a1429508ab656c063b33891636461011d644a101481b5210d495b641d9984066201a0ad6a101a880a43da9440a54029c64a9116c440b1402cd12470b12c6566641a075a447aa075b1321174e6a641ca63⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h16 : BetaIrreducible21Modes.m1252.check models[3]! input16=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

def input17 : Chunk := ⟨16,
      wordBlock 18 52 0x471511dac666a19a5c66e71ab59726a2901ea7652a065b04aec470b14a1160e45b3919484984526d14a141a91072a8dcb63a5222ad95b11811636461011c6449d2528404b0b59880669919ba4686b5c8407264290f6a51029500a9116a4cda9406c11bb140126314b1959990681d5c0ab72a2da990⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h17 : BetaIrreducible21Modes.m1252.check models[3]! input17=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

def input18 : Chunk := ⟨17,
      wordBlock 18 53 0x14c424a4614daa66e71ab596ad86905ea80d6a518b11c2c4f0b1422cc6ab34aacdaa45839261149d4528d04a4412c15642399b4c66e31a8506a441ab91a5422cce2458d91676461011d644a1012c2d525699076661019ba4682b5a8406aa25c992a5402c500498c590ae6ae86911ea73514d62a5322cc62⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h18 : BetaIrreducible21Modes.m1252.check models[3]! input18=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

def input19 : Chunk := ⟨18,
      wordBlock 18 50 0x518a9905e6ad65ab6172d2dcb8ba417a9528a8076a035a9182a4f0ab696cdaa45b39194849d4528d04a5412d156a141a910a522116764610127494b0b59076686b5a8406a201aa897264e90f6a51029500a9102c11bb1102c500b34491958518c94c2a702ae911e53189cba3a5322cc62⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h19 : BetaIrreducible21Modes.m1252.check models[3]! input19=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

theorem span1009 : BetaIrreducible21Modes.m1009.Ranked models[3]! BetaPrefixes.p33 3 12 :=
  ((((ModeRow.Ranked.leaf (j:=3) (ids:=BetaPrefixes.p33) input0 (by decide +kernel) h0).append (ModeRow.Ranked.leaf (j:=4) (ids:=BetaPrefixes.p33) input1 (by decide +kernel) h1)).append ((ModeRow.Ranked.leaf (j:=5) (ids:=BetaPrefixes.p33) input2 (by decide +kernel) h2).append (ModeRow.Ranked.leaf (j:=6) (ids:=BetaPrefixes.p33) input3 (by decide +kernel) h3))).append (((ModeRow.Ranked.leaf (j:=7) (ids:=BetaPrefixes.p33) input4 (by decide +kernel) h4).append (ModeRow.Ranked.leaf (j:=8) (ids:=BetaPrefixes.p33) input5 (by decide +kernel) h5)).append ((ModeRow.Ranked.leaf (j:=9) (ids:=BetaPrefixes.p33) input6 (by decide +kernel) h6).append ((ModeRow.Ranked.leaf (j:=10) (ids:=BetaPrefixes.p33) input7 (by decide +kernel) h7).append (ModeRow.Ranked.leaf (j:=11) (ids:=BetaPrefixes.p33) input8 (by decide +kernel) h8)))))

theorem span1252 : BetaIrreducible21Modes.m1252.Ranked models[3]! BetaPrefixes.p331 0 11 :=
  ((((ModeRow.Ranked.leaf (j:=0) (ids:=BetaPrefixes.p331) input9 (by decide +kernel) h9).append (ModeRow.Ranked.leaf (j:=1) (ids:=BetaPrefixes.p331) input10 (by decide +kernel) h10)).append ((ModeRow.Ranked.leaf (j:=2) (ids:=BetaPrefixes.p331) input11 (by decide +kernel) h11).append ((ModeRow.Ranked.leaf (j:=3) (ids:=BetaPrefixes.p331) input12 (by decide +kernel) h12).append (ModeRow.Ranked.leaf (j:=4) (ids:=BetaPrefixes.p331) input13 (by decide +kernel) h13)))).append (((ModeRow.Ranked.leaf (j:=5) (ids:=BetaPrefixes.p331) input14 (by decide +kernel) h14).append ((ModeRow.Ranked.leaf (j:=6) (ids:=BetaPrefixes.p331) input15 (by decide +kernel) h15).append (ModeRow.Ranked.leaf (j:=7) (ids:=BetaPrefixes.p331) input16 (by decide +kernel) h16))).append ((ModeRow.Ranked.leaf (j:=8) (ids:=BetaPrefixes.p331) input17 (by decide +kernel) h17).append ((ModeRow.Ranked.leaf (j:=9) (ids:=BetaPrefixes.p331) input18 (by decide +kernel) h18).append (ModeRow.Ranked.leaf (j:=10) (ids:=BetaPrefixes.p331) input19 (by decide +kernel) h19)))))


end Seven.GateBits.BetaIrreducible21Rows10
