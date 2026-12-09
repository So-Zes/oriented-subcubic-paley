module

public import Draft.Core.GateComputedColumn
public import Draft.Core.GateRankedSpan
public import Draft.Core.GateRowsData.GammaIrreducible7Modes
public import Draft.Core.GateRowsData.GammaPrefixLists

@[expose] public section

/-! # Scalar-representative centre-word blocks -/

namespace Seven.GateBits.GammaIrreducible7Rows3

def input0 : Chunk := ⟨21,
      wordBlock 15 60 0xda55b54981734817204ed86819d244a903765300ee244cd95a40b48d312e668cd4a5ac0b9427442ea85e113c6a79c4f3aa859d2b4a5895606b08d731aea35dc6cc1dc14b8a9817716264c5cc159c2b42d6942d419aa735c66b9c644cd505c613d2aa7095506b58d813c70990374616a5c ++
      wordBlock 15 40 0x698ad405b9b3776784af3969425346ac2d5d5ad4e5b9cd085a60f505eb8bd8dbb3b5876b176660cccd9b2936b16f1345da8cdd336b107626ed2e5ae4b61383b70cde445c8dba26f5726ca4⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h0 : GammaIrreducible7Modes.m1138.check models[2]! input0=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input1 : Chunk := ⟨22,
      wordBlock 15 60 0xb617754b076e380c8db95034096ae4d617b297696ed52648cc999ed13daaa48949d2c81d913c03b8913242e48dcd94c1b989732a67284e609e113c6a79c4f3aa859d133a589614eca1d953b3077052e2a605dc13b8b13262e50dcc15a16b4a16982d335a831c615173c81b9e2b4616a5c ++
      wordBlock 15 36 0x6a0af195a22b67664ecc2d989b34c56e6cf095e72d612aee5610ed4ddb9bd085b1b7676b0ed660cccd9b5b378a7024f295eb1519ba4694e02b295812b107626ed2e5ae4⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h1 : GammaIrreducible7Modes.m1138.check models[2]! input1=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input2 : Chunk := ⟨24,
      wordBlock 15 60 0xb4b96c26e5260edc8db994b40968c0d949b4b76aa5244a4e95b46b78e01dc4899b2b5a66b5c654ccb1997333466982d3a5a94b5817844f1a9e713ceaa5694b129a25374a9835606b98dc14b8a981771626344c98b94372c2e58dcc15a16b5066a9c61dce309d70dd54c33b90374616a5c ++
      wordBlock 15 34 0x284f5a1c688af696b6b5b5cdb5ad301bbb3ba1784af3969425756b3016832d125a9cb5497353036e842d8dbb3b58bb35406d6cde25d84bd2daa815adabc4d791⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h2 : GammaIrreducible7Modes.m1138.check models[2]! input2=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input3 : Chunk := ⟨0,
      wordBlock 15 60 0xa16748d295a52c4ab035846b98d791b0a7620ecc1dc14c0bb8b13222e4c5ca1b982b40d685ad285a83354e6acc22dc55a0b4b18d835b8725106ea3b04f62a361590ad2562dccc99a00b8027642f5aa0d9c3b08ad1192a525cd6aa3674812a00d7b1b127725306ee204c89b992b4016adc ++
      wordBlock 15 60 0x9005224e9d85696b4976b72d90e8d8d497b253692ed6a213c44b88af14e82eac6340ca8199835387050e561cec40ba83d509aa2e046e08e81398a9985442ac655ccace5625cca9998333466852d4a5ac0b9427442f089e353d6280d702ce0d5c37089d115222c4460a8ce51dca5c5cc6a ++
      wordBlock 15 60 0x40ea847517823604c62a56150cac65615cca199b335017084ee85e153c6280e702ae17844c88b5118ca545cc2aa0e74a1297a5501ac635c46c21d993b9a9847714264cdca0b9d2b421695ad439aa3086e9204264c624ceb521b3464c9005226aadc6ad0d929b4b37b17a4b05ba226c7b1 ++
      wordBlock 15 60 0xd107a60f5c5eb99d8a5b3936766ceddac4466cb2916b63024696d0bb2224470090252a026b65948b4b58bb33366700dad9c6040ed8813150235b48129137230252dcb099a5b354a8cdd540b1376302d2ddae4b61383b71c0646dca819e276526d2ddaa442b888f15a82e2c6640d0e1c2c ++
      wordBlock 15 59 0xc1d688f60ab78cb5c5b54592e027405848c291c1238a471a915225484b10a89154e2aa45848c2d995b32e4688ad315bbb379172a4ea91e72c2b68a131826398c85391a125024a84a099825314a82dd306a68d5626bab5772b0b7654ad525accb7136e6ee29612dc5c994b72c4e709⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h3 : GammaIrreducible7Modes.m1140.check models[2]! input3=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input4 : Chunk := ⟨0,
      wordBlock 15 60 0x5612b291696c0ed81dd05da0cdc38088d7194a35846b68f13230252dcb099a5b354884f14e82a505d58c28185832a06660d4e1cec426a8a8115822e046e09cc542c29985732b396035c2b086e113a228445288b111dca5c5cc6a21dc51a0c4c1d54433a8cc144c2ae182e70cc2234478a ++
      wordBlock 15 60 0x30a46548ca9999b38d48a9117225084a1a94b52c2a5884b1a9cd542da99d554901aa284c5898e132142429c85a90b7250a4a1c95092a5254e4c149839335266e6294c6b21da466c9c015402ca46278d2d9ae4394874a0e969d5241da85cd0bb219b466a950135b27895180a96152daae4 ++
      wordBlock 15 6 0xd7027889aa04a9897012e6⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h4 : GammaIrreducible7Modes.m1144.check models[2]! input4=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input5 : Chunk := ⟨1,
      wordBlock 15 60 0x5136a3015702ca15948b4b6076c17282ed0cda1c0440988171ac63c4c8129027226e4604b09961534a2696cd52225c53a0a9416162eac6660d4e1b9c382884d517027314ee2a661510aa995542ae65672c0b389d1142229445888c151c2a399477294172e2d0cea3304d62ab861984d2a ++
      wordBlock 15 54 0x1584417126ec5848cab23764a109435296a5804b1096355122aa45730ae6d5ce2c2459db0dda276c5298a5b1c264c1ca0995372e2667410ed233a489899b13843024604cc0b189b31807290e941d2a3a5a7549076a176433688911132336470090252a0a789⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h5 : GammaIrreducible7Modes.m1144.check models[2]! input5=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input6 : Chunk := ⟨3,
      wordBlock 15 60 0x5136a27552c2a5b5942b291696c333866d1026205c46d8ca51ac635b47899027226e696cd5220bc41b884f112e30a06160ca8199835386e70e0a205d413a82d509aa37050b0a661510aa995542ae66035c0b3825704ce1b845888ee5282e5c5cc6a28d05959358aca582e711a23c54b0b ++
      wordBlock 15 35 0x4a98ba9195238d496215522b985738b0921a048539305266e504ca9b266c4e10a3715402ca4604cc4d9a5b3a5a7540ea92224466a8cd91c0240948da950135b2789⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h6 : GammaIrreducible7Modes.m1144.check models[2]! input6=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input7 : Chunk := ⟨7,
      wordBlock 15 60 0x444c8cd9204a40d48da950544daa5c55c8b28565240ea81db05ca0bb419b866d1026205c40d88db1ac63c4c8129027226e4614b099615354889716162eac6a70dce1c1438a871b0e76205d4e629dc5510aa995542ae65612ace58167182a38547328ee5282e5c5cc6a99d46971358cd2a ++
      wordBlock 15 60 0x2a5c5848ba9185232ac666ce091c6d45488ad1172a4c550baa891551aaa45848b1b5672406a85671426294c58b8c131c2639b485290b5254a4c1c99b94132a6e5c4cc1298a533b487610ed233648909131336270851b4b2916543024604cc0b189b3a547549076a1764332866d1122225 ++
      wordBlock 15 6 0x87515464338a3160b8c383⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h7 : GammaIrreducible7Modes.m1144.check models[2]! input7=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input8 : Chunk := ⟨8,
      wordBlock 15 60 0x513aa96152daa5c55c8b4b6199c336870111b62a046b68f11204a44dc8c294b734ae696cd5220bc41b884f112e30a06160ca8199838287150e361cec40ba827505aa13546e0a1614cc2c2559cb01ae059c12b82670dc22c4460a8ee52e2e6354cea28d05958d2e2ca582e711a23c54b0b ++
      wordBlock 15 44 0x98a7194095316122ea47048e75205b49dab092159c3408a171dc2428485392a1254e4c1c99b9536489099b138028dc5948c09189b34b66b90e969d503aa485cd0cda225466a8cd91c0240d48da950135b289b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h8 : GammaIrreducible7Modes.m1144.check models[2]! input8=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input9 : Chunk := ⟨10,
      wordBlock 15 60 0x55c8ac2565240ed82ed0e02206c46d8ca51ac235b47888f13204a46048c296112c266944d2d213c53a0a94175632a06660d4e1c1438a871b0e76205d426a8a8115822e046e09cc54cc2b99584ab396158437089d1142229445888c1531aa67510ee31306970eaa219d4660a261570c330 ++
      wordBlock 15 53 0x41319aa04a8095312e025cc5848c291c6a39d4960139aa99d5530b092035406d89d31426294c52d8b131c26398c85290b525425054b899825314a6741224270051b4b29165430246278d721d283a5a75410bb219944489035236a5404d6c9e254602a5c⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h9 : GammaIrreducible7Modes.m1144.check models[2]! input9=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input10 : Chunk := ⟨14,
      wordBlock 15 60 0xb5c96c26e525d53c1db8e031c16540cca59e273c6e898d181a31752d6a5bd613b293696ed52daa8ca9996332e6668cd305a74b5296b02e509cc13c6aa5694b129a25374a9835606b98d853b287654ecc1e2c4c6899317286e585cb1ba16b4a16982d335aa718773ae1a2e775530cee78a ++
      wordBlock 15 44 0x670ae316aa358c6c707950da62b5856e62e519d533ce5a58d4d1abab5a9cb737714f4a1e983d717b1ab676b17668d0d519b5b37896f14e301c60bae67612f4a5e96bd52a3374cc29c1d540aa895ad2b5b5a5b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h10 : GammaIrreducible7Modes.m1144.check models[2]! input10=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input11 : Chunk := ⟨15,
      wordBlock 15 60 0xbaa583b70cde19cc4498e031c2e789cf1ba04b44de8c0d18bac275856ca4da55b4b76a9312e668cd305a74b5296b02e509d10baa1784542ce95a54c1ab035846b98d751aee3660ee0a64c5ca1b96172c6e60ace15a50b5066a9cd719ae71913354175c2f4aa9c25541ad63604f0cee384 ++
      wordBlock 15 52 0x6eacddd9d133c2179cb4d1ab0b5736aead6a6ed4e5aa4b7176e32dcddb9cb8278b174c06985d417aa6f5c5eb9bd9cbb3b58bb3224666cdac5bc4b8127180e305d84bca17a5af54a8bb519ba4494cc299b5409ad69604ac4dd8c0b1836b86d84dca4⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h11 : GammaIrreducible7Modes.m1144.check models[2]! input11=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input12 : Chunk := ⟨17,
      wordBlock 15 60 0xaca5595ab5b5789b4b76c2ee525d53c33988931c06382c8139033236e540cca59e2752deb0bd949b297696ed5260dcc4b995335817284e609d10baa178d542ce899d2b4ab035846c29d943b2a7660ee0a605dc13b943742d6942d305a66b5066a9cd719ae728b9d384ad63604f1c2678a ++
      wordBlock 15 49 0x3135a13d8e0d89b3736754cf08684dd343ac295cdad4dda9cb5496e72e09dc53c0db84b71a1660cce1ba50f4c1e998d417aa6f5c5ec55d8d5b1b5912333668d0d949b2b36b16d6cde25bc53ca17948f295e96bd52a3374cda9c05540⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h12 : GammaIrreducible7Modes.m1144.check models[2]! input12=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input13 : Chunk := ⟨21,
      wordBlock 15 60 0xb6137293076e19bc44991b73296789d137a31752d6b0ad949b4ab6a9312e668cd4a5ac0b9427442ea85e113c6a79c4f3aa859d2b4a5895606b08d731aea35dc6cc1dc14b8a9817716264c5cc159c2b42d6942d419aa735c66b9c644cd505c613d2aa7095506b58d813c70990374616a5c ++
      wordBlock 15 40 0x6e6cddd9d133c2579cb585abab5a9bb5396e2edcddb9cb8277393172658cd417aa6f5c5ec6dd9cbb3ab676b176666cd1b5b2936b16f12e049e50d176a3374cda9c1d654ad69626ed2e5ae4⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h13 : GammaIrreducible7Modes.m1144.check models[2]! input13=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input14 : Chunk := ⟨22,
      wordBlock 15 60 0xacad5adad2dda5cb5c96c2eea95d53c1db866f1126380c7059033236e540cca5a26f462ea5bd5c9ac2f652ed2ddaa4c1b989732a67284e609e113c6a79c4f3aa859d133a589614eca1d953b3077052e2a605dc13b8b13262e50dcc15a16b4a16982d335a831c615173c81b9e2b4616a5c ++
      wordBlock 15 59 0xc2d5952b225718b503185b3136698adcd9c293aa67848f095e72d09bac295dcac285852b2a16602d125a9bb73773932626588d331a82b54deb8bd829b1ab6366c6dd9c9b3ab6766ced6448ccd9a3435406ca4d959b5b378a75c8f295e96d19ba4494cda9c05383aa81550eb295654⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h14 : GammaIrreducible7Modes.m1144.check models[2]! input14=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input15 : Chunk := ⟨24,
      wordBlock 15 60 0xb5c96c26e5260edc7018e172a06544cca59e273c6e812d131a303462ea5ad613b293696ed54654ccb1997333466982d3a5a94b5817844f1a9e713ceaa5694b129a25374a9835606b98dc14b8a981771626344c98b94372c2e58dcc15a16b5066a9c61dce309d70dd54c33b90374616a5c ++
      wordBlock 15 60 0xa98d655aaa358c6698ad615b98b946754cf095e72d2c6a68d5312a84d614aead6892d4e5aa4b9c981b7386e940d30ba82b60aec55d8d5b1b76716ce5d9d5b3b58bb35406a8cd949b5b37897180e305d723ae67612f291e94bd2da6614e02aa05544aca95ad2b5b5789b1816306d2e5ae1 ++
      wordBlock 15 3 0x1627a82e509e⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h15 : GammaIrreducible7Modes.m1144.check models[2]! input15=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input16 : Chunk := ⟨0,
      wordBlock 15 60 0x55c8ac256522d2d5ac103d61c046528d6d1e223c4c8839181296e5644b099a5b3548dac1b5e3b2076a137826f556b0ad8236446f09b5136ac89714e82b505d58ca8195833206660e76205d45c08bc11b0237052b0a6615ccace581670bc21b844c889d116222d447729716457907ac1ab ++
      wordBlock 15 42 0xc29195238a48b91286a85b50baa665551aaa48a1314a62c4c7099087214a429c94292a1254a4ad4993933646ac98316522d6c5e40d2d9ae4394874b4ea81d5242bc91152a026b64f12a30152daae0⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h16 : GammaIrreducible7Modes.m1146.check models[2]! input16=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input17 : Chunk := ⟨1,
      wordBlock 15 60 0x88131a3a3c4c8129035226e4604ac8961334b66a9101c322c76a100ca0315b40b686019448b8d912d225a54da89b56427889714e82b505c58bab195033306870d4e1c1439d884d51b826314e62a66150caa215732ae861b844c889d116222d4460a8c651d2a3b94a8b97168e820d5c548 ++
      wordBlock 15 45 0x26cd56904a98b091c1245489335286a7355448aa915d02c248a131626318c731941243b48d59224266c4e80c091d2d3aa485d90cca19b444888d119b24094a909e2540ca89b5180ac256522d2d81db05da1194336⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h17 : GammaIrreducible7Modes.m1146.check models[2]! input17=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input18 : Chunk := ⟨3,
      wordBlock 15 60 0x8a811ada3c44789995734b66a914ac295c6478dac1b5e3b20806513aa919523aad616d02da184e509ce245c4ab213c42b888f112e2eac6540cac199033306870d4e205d40ea847509aa73152b0a66150caa215732ae86035c073815702ce2c4460a95172e2e635115e39588e8158cc672 ++
      wordBlock 15 33 0x4d5030a471a95522ba090a725424a9499094132e2491213a02a805948bc8189b34b66c78e969d5244489025222a5404cea9e2540ca89b5948b4b619b4409⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h18 : GammaIrreducible7Modes.m1146.check models[2]! input18=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input19 : Chunk := ⟨7,
      wordBlock 15 60 0x88db1a3a3c447899025206a44dc8d09613354881616d0322c8065018a2655b4100aa019448b96904278a7417162eac6540ccc1a1c35387050e161cd439d884d517023704c629cc54cc2a195442ae655d0ac6559cb01ae1b844e88b11182a319474a8ee52a2e5c5cc2a98d463411d04548 ++
      wordBlock 15 53 0x185232a470a8e351ce845488b91286aa245548ae8161245098b1318c6429c9509413282a63590ed23364e80a16146d2ca46048c4d989e3a2a7540ea920ed42ec866d1122234466c91b52a428195136a98d5702ae45612b292076c17683370cda204c429⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h19 : GammaIrreducible7Modes.m1146.check models[2]! input19=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input20 : Chunk := ⟨8,
      wordBlock 15 60 0x90252342655cd2d9aa440b0a5614ae2da05b50c8f1b5836bc7641132a2755232a4755ac427284e712ac857111e225c53a0bab195032b06640ccc1a9c382870b0e6a1cec40ba81d508ea13545c09cc54ac29985442ae65632ace580d701ce055c0b389d130aa635115e31a072b158cc672 ++
      wordBlock 15 46 0x26c8c1318f2335423684d909b265848dcd9c6a50baaa7161242b38e63214e4a849909327304a6291224270050b0b2917903024696cd721d2d3aa488912a026754d6ca26d531aae055c8b4b619b4380885311b62a046b6⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h20 : GammaIrreducible7Modes.m1146.check models[2]! input20=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input21 : Chunk := ⟨10,
      wordBlock 15 60 0x81eb05ca0bb4380885311ae236c6528d6d1e223c4c812910723024684ac8961334b481616d02da876a1132a6f04deaad8201546c88de136a26d5912e29d056a0e0a1c2c39a873b117022f046c08dc1510ac6559cb01ae059c2f086e1132227445888b511dca5c5cc2a98d4634107ac1ab ++
      wordBlock 15 51 0x6d989b31852385471a8e7422a445e89335286a5884b12a8915522c2459c914262c4c58b8e13214a429c94298a531ac8d59224260c4e00a16146d2ca45ad8c091ae4394874b50bb222448da950135b27895180a98d5722b095948b4b56b040ed⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h21 : GammaIrreducible7Modes.m1146.check models[2]! input21=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input22 : Chunk := ⟨14,
      wordBlock 15 60 0x6484d219c80b90676c4ed99ed4d243a9075212b7a5901bb23764f1216245c9099b33366e905d6b4c4b994332a6668ccd99a80b5296b02d6a5c213942a1674a1295a52c4a5e95406ac0d843b0a7660ecc9e05dc5098b13262e4cdca0b9437421685ad285a5699833d62af23620f222eacc ++
      wordBlock 15 38 0x1c82d486b20d890f241b4c56a0af3969435346aeada10f4c1eb8b62ecd115b5b3791710ce3028cdd306a8875502b5b5a5bb5996c26e5260edc60b8e03441e8c5d4b7b293696ed62⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h22 : GammaIrreducible7Modes.m1146.check models[2]! input22=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input23 : Chunk := ⟨15,
      wordBlock 15 60 0xc1db866f182e380ca919a3344de8c5d949b457696ed527202e419ed0bda9a06340d2c80d911c035807324666cccd9ba4175a5312e654cd405a94b5816b52e885dd0bc22a5895406ac0d611ac635c46b98d983b8298b13262e4cdca0b9437305674ad419a8735466a9c660d48d340d6acc ++
      wordBlock 15 47 0xd315b18b7316e6cddd9cc0baa67843560eb9b5756aee55ddaca95a1cb4496a6ed4e5aa4b7376e8f2646a8bd716c3b58bb32226740de25c0938c07612f4b5ea95176a3374c1a99b5383b023604ac4dd8c0b5996c26e525d11⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h23 : GammaIrreducible7Modes.m1146.check models[2]! input23=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input24 : Chunk := ⟨17,
      wordBlock 15 60 0xc2b5866f112640cca819e2752deb19d949b2b3696ed526484d2b9ed0d243a4e77646ec9e01cc4858917246691dd6b4c2b989732a6668cd4a5ac0b8427284e885dd0bc2278d541ce859d2b4ab035cc6c21d853b307664f02ee11dcc15a10b42d6942d2b5a83350e6a8cd5395e47222e81a ++
      wordBlock 15 36 0xa23d457989b3736728cea99e10d346aead6872d4e5b9bb8a7a60f5056a8bd717ae6f6356c6d666cd115aa3368e6d6cf4b68cdd224a7075026a21d540ad6d626ed2ddca4⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h24 : GammaIrreducible7Modes.m1146.check models[2]! input24=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input25 : Chunk := ⟨21,
      wordBlock 15 60 0xaf136046c4dd8d0b4c76b92d84dca4ba23754b076e19bc81991b72a46652cd199e2744deae4d613b29368aed526052c0a99313da1a06340d2b6a5911c03580732466b4a654ce885dd0bc227854f189e355611ac635c46b98d853b8297353286e60ace95a83350e6a8cd538d0a691a681a ++
      wordBlock 15 49 0x3265b22d922db18b7366eecea99e32bce5ae2d5d5accdda1cb5376a72d51db9bb747714ee72670dd337aa2f54deb8bd737b0ab62aec65d8d5b1b7672eced61dac5d999b33a068dad949b4737897024e989d84bca47aa545da8cdd336⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h25 : GammaIrreducible7Modes.m1146.check models[2]! input25=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input26 : Chunk := ⟨22,
      wordBlock 15 60 0xc2b5866f1126380ca81994b44dea5bd5c9ac676566d2ddaa4c0a58153262695d490e939d6d4bb23764f1216245d23bad69857312e668cd4a5ac0b8427284e885e113c2a78c4f1aa839d0b3a5695606b08d731b087614ecc1d993b829735302ee11dd085a16b4a1695ad538d0a6bc8e445 ++
      wordBlock 15 48 0xcb078e0f221b731728ce605e10bc6579cb5852bab5991b5398d0b296e843d307b0ab6316c6ad8dbb3b3676b2226448ccd9a22b5466d6cde45c093a6275c8f4a5e96d19ba4494e0ea21d540ad6d6046c4dd8d0b4b7698ed7260ed⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h26 : GammaIrreducible7Modes.m1146.check models[2]! input26=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input27 : Chunk := ⟨24,
      wordBlock 15 60 0xd949b4b76b130296054c989a433901720ced89db33da9a9075212b6a56f4b203921336666cdd20ac4b994332a6668ccd99a80b5296b02d6a5ca13a217844f0a9e313c6aa1674a1295a52c4a5e95406ac0d611b0a7660ee0a5cd4c5098b13262e4cdca0b94374a133066852f58ac41eacc ++
      wordBlock 15 47 0xe416a435906c906d315e10bc6579cb5312ac1d614b8a79623386e983d717b0ab6356ce5d9dac5d9b5b388674c54c1a9c05383af13604ac685a63b5996b92d84dca4c1db8893182e380c8db95033296812d107a303462eb09⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h27 : GammaIrreducible7Modes.m1146.check models[2]! input27=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input28 : Chunk := ⟨0,
      wordBlock 15 60 0x29305bb8c941b5444b0926125024b04dc2a4c16cec26889612422494493096e7362884f14e82a505d58c28185832a06660d4e1cec426a8a8115822e046e09cc542c29985732b396035c2b086e113a228445288b111dca5c5cc6a21dc51a0c4c1d54433a8cc144c2ae182e70cc2234478a ++
      wordBlock 15 52 0x214c843602990e6431b054cb732d8d96a64a989731c524a1a96352ceaaa48b1b214e4a1c9539307262c8ab13282ca4696ce4e1ca43aa4839522c25404ae09ad93c4aae45612acc5652418b8ca519aa3c4c8b0918123a252dcb099a5b35489281268⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h28 : GammaIrreducible7Modes.m1162.check models[2]! input28=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input29 : Chunk := ⟨1,
      wordBlock 15 60 0x83371ac63c4c813913722ce4744b099aa44058c941d9c494292c5370a93056e2b676005c908925124aa4984932225c53a0a9416162eac6660d4e1b9c382884d517027314ee2a661510aa995542ae65672c0b389d1142229445888c151c2a399477294172e2d0cea3304d62ab861984d2a ++
      wordBlock 15 37 0x4751431aa420bbb1c124a1a96355122a9c5548ae71612460995672e6c8bb1226265c4e109cc18c031d074a8e969d5241ca83b51122380473095c54602b09594903b60bb418b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h29 : GammaIrreducible7Modes.m1162.check models[2]! input29=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

theorem span1138 : GammaIrreducible7Modes.m1138.Ranked models[2]! GammaPrefixes.p31 9 12 :=
  ((ModeRow.Ranked.leaf (j:=9) (ids:=GammaPrefixes.p31) input0 (by decide +kernel) h0).append ((ModeRow.Ranked.leaf (j:=10) (ids:=GammaPrefixes.p31) input1 (by decide +kernel) h1).append (ModeRow.Ranked.leaf (j:=11) (ids:=GammaPrefixes.p31) input2 (by decide +kernel) h2)))

theorem span1140 : GammaIrreducible7Modes.m1140.Ranked models[2]! GammaPrefixes.p0 0 1 :=
  (ModeRow.Ranked.leaf (j:=0) (ids:=GammaPrefixes.p0) input3 (by decide +kernel) h3)

theorem span1144 : GammaIrreducible7Modes.m1144.Ranked models[2]! GammaPrefixes.p31 0 12 :=
  ((((ModeRow.Ranked.leaf (j:=0) (ids:=GammaPrefixes.p31) input4 (by decide +kernel) h4).append ((ModeRow.Ranked.leaf (j:=1) (ids:=GammaPrefixes.p31) input5 (by decide +kernel) h5).append (ModeRow.Ranked.leaf (j:=2) (ids:=GammaPrefixes.p31) input6 (by decide +kernel) h6))).append ((ModeRow.Ranked.leaf (j:=3) (ids:=GammaPrefixes.p31) input7 (by decide +kernel) h7).append ((ModeRow.Ranked.leaf (j:=4) (ids:=GammaPrefixes.p31) input8 (by decide +kernel) h8).append (ModeRow.Ranked.leaf (j:=5) (ids:=GammaPrefixes.p31) input9 (by decide +kernel) h9)))).append (((ModeRow.Ranked.leaf (j:=6) (ids:=GammaPrefixes.p31) input10 (by decide +kernel) h10).append ((ModeRow.Ranked.leaf (j:=7) (ids:=GammaPrefixes.p31) input11 (by decide +kernel) h11).append (ModeRow.Ranked.leaf (j:=8) (ids:=GammaPrefixes.p31) input12 (by decide +kernel) h12))).append ((ModeRow.Ranked.leaf (j:=9) (ids:=GammaPrefixes.p31) input13 (by decide +kernel) h13).append ((ModeRow.Ranked.leaf (j:=10) (ids:=GammaPrefixes.p31) input14 (by decide +kernel) h14).append (ModeRow.Ranked.leaf (j:=11) (ids:=GammaPrefixes.p31) input15 (by decide +kernel) h15)))))

theorem span1146 : GammaIrreducible7Modes.m1146.Ranked models[2]! GammaPrefixes.p31 0 12 :=
  ((((ModeRow.Ranked.leaf (j:=0) (ids:=GammaPrefixes.p31) input16 (by decide +kernel) h16).append ((ModeRow.Ranked.leaf (j:=1) (ids:=GammaPrefixes.p31) input17 (by decide +kernel) h17).append (ModeRow.Ranked.leaf (j:=2) (ids:=GammaPrefixes.p31) input18 (by decide +kernel) h18))).append ((ModeRow.Ranked.leaf (j:=3) (ids:=GammaPrefixes.p31) input19 (by decide +kernel) h19).append ((ModeRow.Ranked.leaf (j:=4) (ids:=GammaPrefixes.p31) input20 (by decide +kernel) h20).append (ModeRow.Ranked.leaf (j:=5) (ids:=GammaPrefixes.p31) input21 (by decide +kernel) h21)))).append (((ModeRow.Ranked.leaf (j:=6) (ids:=GammaPrefixes.p31) input22 (by decide +kernel) h22).append ((ModeRow.Ranked.leaf (j:=7) (ids:=GammaPrefixes.p31) input23 (by decide +kernel) h23).append (ModeRow.Ranked.leaf (j:=8) (ids:=GammaPrefixes.p31) input24 (by decide +kernel) h24))).append ((ModeRow.Ranked.leaf (j:=9) (ids:=GammaPrefixes.p31) input25 (by decide +kernel) h25).append ((ModeRow.Ranked.leaf (j:=10) (ids:=GammaPrefixes.p31) input26 (by decide +kernel) h26).append (ModeRow.Ranked.leaf (j:=11) (ids:=GammaPrefixes.p31) input27 (by decide +kernel) h27)))))

theorem span1162 : GammaIrreducible7Modes.m1162.Ranked models[2]! GammaPrefixes.p31 0 2 :=
  ((ModeRow.Ranked.leaf (j:=0) (ids:=GammaPrefixes.p31) input28 (by decide +kernel) h28).append (ModeRow.Ranked.leaf (j:=1) (ids:=GammaPrefixes.p31) input29 (by decide +kernel) h29))


end Seven.GateBits.GammaIrreducible7Rows3
