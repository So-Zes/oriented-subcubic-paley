module

public import Draft.Core.GateRowsData.Suffix21221
public import Draft.Core.GateRowsData.Suffix32111
public import Draft.Core.GateRankedSpan
public import Draft.Core.GateRowsData.BetaIrreducible23Modes
public import Draft.Core.GateRowsData.BetaPrefixLists

@[expose] public section

/-! # Scalar-representative centre-word blocks -/

namespace Seven.GateBits.BetaIrreducible23Rows11

def input0 : Chunk := ⟨10,
      wordBlock 18 60 0x254a095ad25c489a1b26c6c9b9c298d8aa1b2ac6caba4310b4c508314a0c5ad318d8c70a31cc8c78a32c2d16564606d185046161195b471511c6c47551267649dc528584b0952c644b591463651d27209dc82d7215bc8a8322b0c8cc32364c9ac740add04af4133d05cf4689d1c28956925a4527b24a368ab2332e31464ec45acc7b2c8c831691 ++
      wordBlock 18 29 0xc4a84b697111ec457b1716c847746ca31637109d256a49a1929bc8a7b12ab64cb4c45b45291a4a56947b2535a94dacc437b116ec5a5b16d1c5c4726f2d09d0942d⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h0 : BetaIrreducible23Modes.m910.check models[3]! input0=true := by
  apply ModeRow.check_shared (columns := Suffix21221.fits)
  all_goals decide +kernel

def input1 : Chunk := ⟨14,
      wordBlock 18 60 0x9765662469a9326adc2d400b5ad2ee90d50035e48e40d39400e58539634e78a3ac6ceb8c3ae7138404f591567655d4557715604d58405650d5d5459d2568405a56e32268ca0232c68eb863cad8f38a3cea94a0252f698a00b4052e88cd58535ec8e60e4e50d3d6c57055660e5a00e3a239481a5c1598b1a6ad93901558038c818bb235993a5c95 ++
      wordBlock 18 30 0x35bc53daa5a46a52749ad70b5285585968588f09652b09a82e6a992d5a4bba335004d48535a44d7b139b3938024e40d3d224f5a95d9559d3968da8ed8e53b4972525cd5⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h1 : BetaIrreducible23Modes.m910.check models[3]! input1=true := by
  apply ModeRow.check_shared (columns := Suffix21221.fits)
  all_goals decide +kernel

def input2 : Chunk := ⟨15,
      wordBlock 18 60 0x55d4557715604d59435755167495a56db0ad6c6b5b8406e201b9826e991baa16ee91d07676101d88076649e09d7a101e8807a609ea5c7ae31eb9cac1bab440ad3a6b500af38abceaaf4aad0f6b44ced440b5306d500b7152dcd2b744ae11bb9401b16b6e00dbb23b5016dc954e50d5c15598396803742d558037a932bd224e00d664e746d6e0de ++
      wordBlock 18 26 0x4e50957b2af6893c2576142b468af1b139034f48966ce59d3968026c2adbba3746cde01eb40d6d445b5216dcd5b807ae11eb9016e44d4f0b55636⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h2 : BetaIrreducible23Modes.m910.check models[3]! input2=true := by
  apply ModeRow.check_shared (columns := Suffix21221.fits)
  all_goals decide +kernel

def input3 : Chunk := ⟨17,
      wordBlock 18 60 0xb847ae405b913432e60ce9034e90e30839821550459431654c599219614658d1a308695b1a608699a8c89a32808ea863ae18f2b652f69734a62809aa26b06eac3bab440ad306b500af192bce2af3aabd2ab41dad133b5102d500b7152dcd2b846ee4c9b46d6d405156163a239481a5c1598b1ae05eb9120356914ed068da8c81abd22972566206 ++
      wordBlock 18 31 0x52768c9826a8b162423d6c0c9985274152066b4c9ad72b481ad2a6bda2b520652b09a82e6a99b94223b6394ed262869a9326adcac0aed035b43d6d445b7456dd95b807ae0dd⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h3 : BetaIrreducible23Modes.m910.check models[3]! input3=true := by
  apply ModeRow.check_shared (columns := Suffix21221.fits)
  all_goals decide +kernel

def input4 : Chunk := ⟨21,
      wordBlock 18 60 0x78675e8407a201e9827a669ea5c7aa25eb8c7ae72b06eac3bab440ad306b4e9ad402bc64af38abceaaf4aad076b734add12b846ee440b9326e500cc2b73280ccd935133d45cf5280d4c035344d4dd356b1d5c4b5751d5dc7609dd846f6689d9d25b16b6e00dbb23b46d6d405b725760ded881b664e742d5d890b817ae448cc4af3320af489d1b5 ++
      wordBlock 18 17 0x1d8037807add15b807ae405cc0af3206d40d762466e609ba646ea85bba4741d9d84076649e09d⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h4 : BetaIrreducible23Modes.m910.check models[3]! input4=true := by
  apply ModeRow.check_shared (columns := Suffix21221.fits)
  all_goals decide +kernel

def input5 : Chunk := ⟨22,
      wordBlock 18 60 0xe60852f614d1053741530455411634859431654c634418e1064c919524658d1a308695b1a66a32808cb1a32e68ea863c2d8f2b63ce28f3aa52369734a62809aa266ac9cc2b73300d44cf5173d4c035374d5ac75751d5dc7609dd846f6280d8c036344d9a27670ad837b6206d9938558518b1a3a2397057312bccc80356914ed23206d5a465c95 ++
      wordBlock 18 24 0xd4900691a8f6aa6a1c94ac26a0bcca825204972525cd59765662869a93330abcc81b5035d857b674e0cb9833a40d30434e90d6b438c2⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h5 : BetaIrreducible23Modes.m910.check models[3]! input5=true := by
  apply ModeRow.check_shared (columns := Suffix21221.fits)
  all_goals decide +kernel

def input6 : Chunk := ⟨24,
      wordBlock 18 60 0xcc0af30abcc81b601ed847b615ed8a18b42d2d6b4bba435400d63639400e58539c28e78a3a86ceb1b3ae30eb9c4e1013c644f591567655dc5581356101595359d25681b5a56f30adcca033300d44cf5173d4a035374d5ac75751d5dc7609dd8a036344d9a27670ad9938ba2335614e60e4e50d5c15d42d4e4055600f56912ec8cd4054e00d664e ++
      wordBlock 18 18 0x4f18b52744f09558505a1633344d4cc0d48535414d6914e00938434f4893d6a5765566ce59d3968da⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h6 : BetaIrreducible23Modes.m910.check models[3]! input6=true := by
  apply ModeRow.check_shared (columns := Suffix21221.fits)
  all_goals decide +kernel

def input7 : Chunk := ⟨0,
      wordBlock 18 58 0x2a8c4c62a32c6d1c64475912c1d518a948735256d4daa84a1a12d686d721c1c8aa262ac98abc62c1d8b2b64a3325a58a405296d4aad932ecd176e4b49547b25200d484b525ae12de875b22cdd9292cc60a31c28c73231e28cb0b45859165645d591c14471b11d544b0962a218aa862ae18b2962ce5268714c2a86870c7b2475b22ad9⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h7 : BetaIrreducible23Modes.m1018.check models[3]! input7=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input8 : Chunk := ⟨1,
      wordBlock 18 56 0x8b234a58d296761ca4258b89ba429400a5a5312a0ca33475711d644a4614833889c2228090a024b4b9332a4cd2296d4c5b045db928d85200d496b8481a22d890ec09528258589b9c31420c52831c28c7323282d1756461411858470511d5486a7222a0933a895a825c589a1c470b12c65519ca1a1c88bc11d6c5192a1c94⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h8 : BetaIrreducible23Modes.m1018.check models[3]! input8=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input9 : Chunk := ⟨3,
      wordBlock 18 53 0xc7aa464412c1d52109495a86d722ac98b0762cad909c24cd225a589adc29014a5202ab64abb149ec5476a5212a120684a5a1cdc875b22cdd935a8952826e70aa2131420c52831cc8c78a458591850475512c25531aa2a218ab862ca525c58a6312a864aba1498c5467251d2a22f031ec91d6c535aa1adc⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h9 : BetaIrreducible23Modes.m1018.check models[3]! input9=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input10 : Chunk := ⟨7,
      wordBlock 18 60 0x26e90a50131320c6ca31bc8c71246461199047651274949d8528404a4612da552109494b84a1212d6889c223608ad662b618b696428092d2e4cca93348956829484a5b5315a0c5b0465a128d852129496b84b7a22d890ec0952826e70a731314a0c58831c291850465411c6c49dc54c6a86a7222e0933a895a8465614672872b222f092a2e1c94 ++
      wordBlock 18 8 0x29ac4ab095254d4d2a869721ca42540096d6⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h10 : BetaIrreducible23Modes.m1018.check models[3]! input10=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input11 : Chunk := ⟨8,
      wordBlock 18 53 0xc792464411d644b0752c2d536aa121e8a8c62a898abc642a892d2e4cca933489adc29014abb149ec5476a51eca120684a5a1cdc875b22cdd254a0a73131420c52831e291616475521cec8a8862a998aa862ae18b2962ce5933a8a6312ac64aba146561263151d2a1cd492a2ca7b131ec91d6c535aa1adc⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h11 : BetaIrreducible23Modes.m1018.check models[3]! input11=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input12 : Chunk := ⟨10,
      wordBlock 18 58 0x2967612a0869721d5488dc0a5ad318a8c792458b9167647191274949d852da55206d4843521cd4daa84a021c1c8aa262b598ad862c1d90aa0a40529494a5b532ecd176e51ec948038481a1d6c9292c952829cc4c60a31c28c73231e28cb8b458591656465411c54471b1460a8705222a08aa6642b02ac651958530a8ab2131ec91d6c⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h12 : BetaIrreducible23Modes.m1018.check models[3]! input12=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input13 : Chunk := ⟨14,
      wordBlock 18 50 0x5202d494b66871aa19700cdc8437264e9c64a9416cd124b495480364259c16b726cea125a9376c04bb06cd1616459591756471511d544b095460a64179906e642799a5c682d5a19d6aa65aaa172e2e906ea43ba9c6cb04aecd2a470b12631701cdc1aba83d6a11d475b1a1b5a437aad25⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h13 : BetaIrreducible23Modes.m1018.check models[3]! input13=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input14 : Chunk := ⟨15,
      wordBlock 18 52 0x686b5a8406a201c03372641cb4ba5402a500ab696c4f0b16a2cccab3449176e4a3614803645b9a9b0705adc9b0a7252a1b5a9136a4d8a9481161645d591850475512858531a99898666619a5c66a71a05d68675a898701ae905ea51a294e8b1422c528b33a91c2c4b195c073ab195464a686d690de⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h14 : BetaIrreducible23Modes.m1018.check models[3]! input14=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input15 : Chunk := ⟨16,
      wordBlock 18 53 0x2c11349825162e4b0b5487068695ab6172101c99072d2ec11bb1402c5a8465a1c16b72121c893726c2a44da9376a521458591850461611c54471b127714b0959898666619a9c68175a19d6a161aa996aa8690eea54a29c54a71b2ace5b04aec133b11a2c50846561295866641ca8ba83d59890686d690de⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h15 : BetaIrreducible23Modes.m1018.check models[3]! input15=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input16 : Chunk := ⟨17,
      wordBlock 18 52 0x531492c2d536a9907672109c9aaa51029500b344acdaa51da990966aec5c84a726caa448a9376a520b31291616459591d5449dc52c2551dc9905e641b9985066e71a09d682d5a8586aa85ab99a44ba9cecab396c468b13a2c508b14a12631519c9474a642b9aba1a447aa0f5b13211d6c5192a90de⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h16 : BetaIrreducible23Modes.m1018.check models[3]! input16=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input17 : Chunk := ⟨18,
      wordBlock 18 49 0x1494b6a101ab597264dcb4ba91012d255200dc16ba86d6a448a9362c1b3b312916564654127714a1612c2551829905e641b9985066161a19d6a161aa996aa85c0b372e2e906ea43ba9468a54a2a135b11a2c528465614632530a9c1ab72a2e911eb13219890686d5c1b3a437aad25⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h17 : BetaIrreducible23Modes.m1018.check models[3]! input17=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input18 : Chunk := ⟨19,
      wordBlock 18 60 0x47092a4e1a94c526f14a461483366e51ab6172649c9aaa407aa4c9a93c6a501a9466c033b332accd25200d484b6ac85abb17012dc16b7224dc9b2a9366a521b012d1616459591950470511c6c475512771641799898669719b9c6a261aaa16ae65c0b3a41ba9528a71529c6ca73b2c12bb04cec508b33a91c2c51d29aba1701cec073475b19890 ++
      wordBlock 18 1 0x11606⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h18 : BetaIrreducible23Modes.m1018.check models[3]! input18=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input19 : Chunk := ⟨20,
      wordBlock 18 49 0x146f26a101c033a56a2cd1251da94803722429c94a7372a125a86d6a4d9b06cd1850471511c6c4755127714a1619850661619998669719a9c66e71a05d68275a0b56a661ab9972e2e9c54a71b2a05db04ad2c65518c9474a530a9c1aba7352a11d475b19890686d5c1b3ab496c448⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h19 : BetaIrreducible23Modes.m1018.check models[3]! input19=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input20 : Chunk := ⟨21,
      wordBlock 18 59 0x12c4553149984066e51a1ad6a101ab6172641c9a872d2ea4f0b332919684a3619a94705adc84a7224dc9b0a86d6a44da9486cc4a461411950471511c6c49dc52858531a9906e662619b9c68175a19d6aa65aaa1702ce905ea43ba912ea53a29528b04cec4e8b1422c5284656129584b1954672681d5c0aba447ac4c8519299890686d690de⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h20 : BetaIrreducible23Modes.m1018.check models[3]! input20=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input21 : Chunk := ⟨22,
      wordBlock 18 59 0x2a5b149825494372609c98a458b916d6464411d64476b1291851bc9988066e519ba468075a8806aa25ab596ad85c992726a9cb4ba407a902ea52a29500a54629d94a76b2a4cda9406a519b046ec4a8b332acdaa51ec9ab216aec5c16b7224d1616475512c2551dc9989866e71c0b3ab396c133b142119586ae85ca8ba73511d6c66242a0dd⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h21 : BetaIrreducible23Modes.m1018.check models[3]! input21=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input22 : Chunk := ⟨23,
      wordBlock 18 51 0x29ce4680d5a8406ad65c0337264e9076a445a9440a5402a440a9182ada5b14012d255200dc9b3a8496a1b5a9122a4d9b312916564755128584b095460a51dc9905e641b9985066e71a19d6a161ab9972e2e906ea44ba9468a53a29cecb14a1463251d294c2a6ae86911ea73511d6c686d6ad25⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h22 : BetaIrreducible23Modes.m1018.check models[3]! input22=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input23 : Chunk := ⟨24,
      wordBlock 18 50 0x4650127495206daa89a54029c64a8076a505b1402cdaa4b49548035212dc16b726cea1b5b012ec1b3458591656465411c14471511d544b095460a641799a5c68675aa996aa85c06b702cdcb8ba417a906ea54a2c508465611c2c518c9c0ab706adca8ba84751d6c66241a1b57292ead25⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h23 : BetaIrreducible23Modes.m1018.check models[3]! input23=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input24 : Chunk := ⟨25,
      wordBlock 18 58 0xa5661485351bc9a840700cdc992726aa901ea56a29c64a76b2a065a9116a4c9a93c6ada5b00aec033b1102c488b12a2c5a8b332accd251da9480366a51a9b07012dc890726ca9cdca9136a4d9458591850461611d5449dc5906e662619a5c66a719b9c68175a09d682d5a898a41791c2c51d29aba1701cd1d6c535a99890686d6c448⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h24 : BetaIrreducible23Modes.m1018.check models[3]! input24=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input25 : Chunk := ⟨26,
      wordBlock 18 52 0x5202d4d2a66e91a1a56a101c033721c1c993a56a29c64a8196a445a9336cd124b49548036a6c1c848726cea125a9376c1b3458591850461611c6c4b095460a661419858666619a5c66a71a05d682d5a9986aa65cb8ba43bac12bb34a92631518c94c2a642b9c1aba83d59890686d690deab496c448⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h25 : BetaIrreducible23Modes.m1018.check models[3]! input25=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input26 : Chunk := ⟨27,
      wordBlock 18 56 0x66851c833534a9aa21705cdc853458b91d645206d482b6457999106a101a8706aa25c03372d2e9500a54629c64a9336a500a9462c4f0b1402cd125200d9096645b9c16ba5362a520458591756461411c54471b11d544a1612c25682d5aa996aa86905ea44ba94e8ab396c468b13a2c508498c590ae701cea0f57292e90de⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h26 : BetaIrreducible23Modes.m1018.check models[3]! input26=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input27 : Chunk := ⟨42,
      wordBlock 18 59 0x21d64a4258259d1250c49831262c499b875522ab1a931412d6093d425a51264c49ab84a1a12ae84b5a12f68ab262cad92d2e4daaa42ba9c64a80d6a4cda9416a51db00aecd12b36a8136e096d449b38481a12de875b22cdda8496c04bb06ce1c148a8862a998aa862ae18b2962ce59282e905ea43ba9c54a71b2ace5868722a19a8476c073⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h27 : BetaIrreducible23Modes.m1018.check models[3]! input27=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input28 : Chunk := ⟨43,
      wordBlock 18 48 0x113c2128486d7222809332a9500a7192a4c8a9462c440b13c2cccab3348136e08b604448116c0496b8481a129488b62a44db31281998113a21a9c8705222a08b29642b09282e4ceaa71b2a05db11a2c508b14a2cd2a056a0199008bc023a088bc2ac65b132028d810ec21c94⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h28 : BetaIrreducible23Modes.m1018.check models[3]! input28=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input29 : Chunk := ⟨44,
      wordBlock 18 48 0x84bda4280a5402a501b1102c4708481a23b08b37643b0a7252a44da9376a52106540199810dc0458886a722a998ab862c258b39642b0a43ba9468a54a29c6ca8176ace5b04aec50806560236008e802958116a22a1992a2ea0f5ab194156808ec043b0872522ad9a437ac448⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h29 : BetaIrreducible23Modes.m1018.check models[3]! input29=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

theorem span910 : BetaIrreducible23Modes.m910.Ranked models[3]! BetaPrefixes.p33 5 12 :=
  (((ModeRow.Ranked.leaf (j:=5) (ids:=BetaPrefixes.p33) input0 (by decide +kernel) h0).append ((ModeRow.Ranked.leaf (j:=6) (ids:=BetaPrefixes.p33) input1 (by decide +kernel) h1).append (ModeRow.Ranked.leaf (j:=7) (ids:=BetaPrefixes.p33) input2 (by decide +kernel) h2))).append (((ModeRow.Ranked.leaf (j:=8) (ids:=BetaPrefixes.p33) input3 (by decide +kernel) h3).append (ModeRow.Ranked.leaf (j:=9) (ids:=BetaPrefixes.p33) input4 (by decide +kernel) h4)).append ((ModeRow.Ranked.leaf (j:=10) (ids:=BetaPrefixes.p33) input5 (by decide +kernel) h5).append (ModeRow.Ranked.leaf (j:=11) (ids:=BetaPrefixes.p33) input6 (by decide +kernel) h6))))

theorem span1018 : BetaIrreducible23Modes.m1018.Ranked models[3]! BetaPrefixes.p331 0 23 :=
  (((((ModeRow.Ranked.leaf (j:=0) (ids:=BetaPrefixes.p331) input7 (by decide +kernel) h7).append (ModeRow.Ranked.leaf (j:=1) (ids:=BetaPrefixes.p331) input8 (by decide +kernel) h8)).append ((ModeRow.Ranked.leaf (j:=2) (ids:=BetaPrefixes.p331) input9 (by decide +kernel) h9).append ((ModeRow.Ranked.leaf (j:=3) (ids:=BetaPrefixes.p331) input10 (by decide +kernel) h10).append (ModeRow.Ranked.leaf (j:=4) (ids:=BetaPrefixes.p331) input11 (by decide +kernel) h11)))).append (((ModeRow.Ranked.leaf (j:=5) (ids:=BetaPrefixes.p331) input12 (by decide +kernel) h12).append ((ModeRow.Ranked.leaf (j:=6) (ids:=BetaPrefixes.p331) input13 (by decide +kernel) h13).append (ModeRow.Ranked.leaf (j:=7) (ids:=BetaPrefixes.p331) input14 (by decide +kernel) h14))).append ((ModeRow.Ranked.leaf (j:=8) (ids:=BetaPrefixes.p331) input15 (by decide +kernel) h15).append ((ModeRow.Ranked.leaf (j:=9) (ids:=BetaPrefixes.p331) input16 (by decide +kernel) h16).append (ModeRow.Ranked.leaf (j:=10) (ids:=BetaPrefixes.p331) input17 (by decide +kernel) h17))))).append ((((ModeRow.Ranked.leaf (j:=11) (ids:=BetaPrefixes.p331) input18 (by decide +kernel) h18).append ((ModeRow.Ranked.leaf (j:=12) (ids:=BetaPrefixes.p331) input19 (by decide +kernel) h19).append (ModeRow.Ranked.leaf (j:=13) (ids:=BetaPrefixes.p331) input20 (by decide +kernel) h20))).append ((ModeRow.Ranked.leaf (j:=14) (ids:=BetaPrefixes.p331) input21 (by decide +kernel) h21).append ((ModeRow.Ranked.leaf (j:=15) (ids:=BetaPrefixes.p331) input22 (by decide +kernel) h22).append (ModeRow.Ranked.leaf (j:=16) (ids:=BetaPrefixes.p331) input23 (by decide +kernel) h23)))).append (((ModeRow.Ranked.leaf (j:=17) (ids:=BetaPrefixes.p331) input24 (by decide +kernel) h24).append ((ModeRow.Ranked.leaf (j:=18) (ids:=BetaPrefixes.p331) input25 (by decide +kernel) h25).append (ModeRow.Ranked.leaf (j:=19) (ids:=BetaPrefixes.p331) input26 (by decide +kernel) h26))).append ((ModeRow.Ranked.leaf (j:=20) (ids:=BetaPrefixes.p331) input27 (by decide +kernel) h27).append ((ModeRow.Ranked.leaf (j:=21) (ids:=BetaPrefixes.p331) input28 (by decide +kernel) h28).append (ModeRow.Ranked.leaf (j:=22) (ids:=BetaPrefixes.p331) input29 (by decide +kernel) h29))))))


end Seven.GateBits.BetaIrreducible23Rows11
