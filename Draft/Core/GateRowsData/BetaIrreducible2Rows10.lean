module

public import Draft.Core.GateRowsData.Suffix32111
public import Draft.Core.GateRankedSpan
public import Draft.Core.GateRowsData.BetaIrreducible2Modes
public import Draft.Core.GateRowsData.BetaPrefixLists

@[expose] public section

/-! # Scalar-representative centre-word blocks -/

namespace Seven.GateBits.BetaIrreducible2Rows10

def input0 : Chunk := ⟨145,
      wordBlock 18 60 0x2b69516d64719127494b69540335216149435254d4b4bc407b1364c5b5b1918c6d732260c9a272749cad874270d14234b4b25b449a9929e28a91a45b45291a4b689437452d33270ad09d34b4c2686c9b1b298d8aa1b2ac6cc58d318d919534656d26764a06d295b51dc7109dc446f211bd1dc4c78a461611d5449dc52858d1c28cb8c45d471751 ++
      wordBlock 18 10 0xc92072485c94009ae12688f2676d0277467626e90aae1⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h0 : BetaIrreducible2Modes.m3330.check models[3]! input0=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input1 : Chunk := ⟨146,
      wordBlock 18 60 0xd00bb406ed12a4a5282aa84aae1304ad201d489812da551e2948405254d4b4b534ab12a0c5b5b201dc9d272918caa8746cad1c4896d129e28a91a2a668cb4c336b116d14a469299a4b6894d54d2d30942d256b49a1b26c6caa1b3163518134606d19534a06f10adc446f112bc5c4b211bd02b49528258589b9c31e291c6c47550cb8c45d454c6c ++
      wordBlock 18 12 0x5266b2481c9217491026a871481276b5199a4899b191ac899b402d⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h1 : BetaIrreducible2Modes.m3330.check models[3]! input1=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input2 : Chunk := ⟨147,
      wordBlock 18 60 0x2aa84ada5336a9106e46441226049d252b594b69546f25210148505250d4b4bc41bb12a0c595b16d6c9a272749caa872b59d122346f2d2d2c94a926a649b5929c28ada2336b116d14a4692da2509d14b4cc52a71b59c9bcb270ad09d34b4c26c6cc5ad4656d26764a56f109dc5c4b40add1a24c50831cc8cb0b4595918504715322a0d04cf4732 ++
      wordBlock 18 16 0x449932488c95049aa12644c9daa32a2519134744922744a50f46f625b589ba429614a918⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h2 : BetaIrreducible2Modes.m3330.check models[3]! input2=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input3 : Chunk := ⟨148,
      wordBlock 18 60 0xc8b9b46f626e90a5002aa64aae1440b916d649d252da5500ad478a5254d495bc40bb16d6c6d732689c9d2494e926a64a6f229e2916d146d6526f24a4692ce24b6894d54c52a7270ad2d30942d298d8c42d318d919534656d1c2d4a56d4636530b7109dc42b7111bc846f40add02d7468931420ca0b32c2f22b0c9ac742b0d1c28cb8c45d471751 ++
      wordBlock 18 7 0x1278a50d131b61330b5199248d912943⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h3 : BetaIrreducible2Modes.m3330.check models[3]! input3=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input4 : Chunk := ⟨149,
      wordBlock 18 60 0x49d252da5509c1478a52101495352d2f1364c54a31656c5b5b201dc9bc72b61d14a346f2d2d2c96d129e28a91a32d30cdac45b45291a4a6692ce2509d14c54535514dacc9bcb291ad2d3095ad25e489a1b26c6caa1b31635181b470b52676c446f112bc5c4b211bc84cc961626e70c73231e291656461411c54d04af4330d1cc8cb8c45d471751 ++
      wordBlock 18 9 0x126c9276b722e6c8bdb267629634aae12b695201d⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h4 : BetaIrreducible2Modes.m3330.check models[3]! input4=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input5 : Chunk := ⟨150,
      wordBlock 18 60 0x2aa64ac2531e48cdaa471911dac49d2548135250f1364c89832689c9d272b61d09c34488d14a34b4b26a64a70a2a668cdac46d65291a4a6694374c9c2b4274256b49792298d8aa1b2a88cc6364604d1c15470b52636499d94749c4277111bc44af115bc5c4b211bd1a274771254a0961631420cb0b4585918584a1612c25c8277412bd1c2b4374 ++
      wordBlock 18 15 0x11260449994992336511b61c6d8499132688cca89466492943530571913c99d8a19d⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h5 : BetaIrreducible2Modes.m3330.check models[3]! input5=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input6 : Chunk := ⟨151,
      wordBlock 18 60 0xc889b2676d01bb44a9d19d89b5c26e90aaa12ab8527494b69546ca51e2948405254d4b4b536ab101ec41bb12a0c4d9314a8c5b5b2035c9d272aa1d09c346ca252a4a78a32d30cdac45b4543745355314a9c6d674b4c2686ca6362a86cc58d316b51953499d9281b4a56d2d64518db215bd02b4c78a461611c6c4a16322a0d05cccb8c45d471751 ++
      wordBlock 18 8 0xc92072485c52049a23276b5201ec807b205e⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h6 : BetaIrreducible2Modes.m3330.check models[3]! input6=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input7 : Chunk := ⟨152,
      wordBlock 18 60 0x489994c15c80cf4035d1bdb4a8926e90a40d2aa84ada531c48c792441b91840480d5226051bc948405282d4d2ac80772689ca4632aa1d1c4894a9253a4a6f22a468a99a2b68926f24a469299a4b6889a1b298d8aa1b31034c5ad318d918134705526364a06d4636c42b7111bc44af1712d02d74689d1ac4961626e711616c82d7412bd0ac14c6c ++
      wordBlock 18 16 0x4491912604499949925266b248826a84cd944a6094244c6a84a60e32a251992474a9201e⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h7 : BetaIrreducible2Modes.m3330.check models[3]! input7=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input8 : Chunk := ⟨153,
      wordBlock 18 60 0x498394035c807b205e25b58a40d29ac4ab612b094c6ca441792b6152103102ec417b1364c595b1910c6d73201dc9a272b61d1bc894a9253a496d145b4543745315314a9c9bcb427425c48a63631034c6364656d281b4a56d2c64518d94771c42b740add02d746893282d1656461411c5449dc528584b0974133d05cf42b0d0cc3473229ccb2732 ++
      wordBlock 18 11 0xaa8944d90a6cac9b289a23270b4a60e32a24cc2d489992364⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h8 : BetaIrreducible2Modes.m3330.check models[3]! input8=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input9 : Chunk := ⟨196,
      wordBlock 18 60 0x5616159108c98232b09922264c92d2a4b6362ed84da1b36e70e6ca4d83936364ddc553745656d5d645a469699a5b0b56d648cbda34e98eb263daa949d253749686e5ac99b0b66cea35034e6ce4e04d5d955985a3b639709662262d4a0b5ad35858ea0b4f0953c645585956768f0966a0b39034eb9c5604e32262e88ce60e57055660e8e88e5c15 ++
      wordBlock 18 15 0xb6f23406d30365b6b25b59980b4d19d4c5ce60ee36440d99239220e5284c9813364⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h9 : BetaIrreducible2Modes.m3330.check models[3]! input9=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input10 : Chunk := ⟨197,
      wordBlock 18 60 0x5644969005a40cb4a92e608d6d13686cdba439c48e9823ae9132264d8d939024f68953745b0956c6c5b59234c18f34a3da29530656d19686e5aa197152624498e126ca59b2b66cd22e40cd0354e40d5c255807a3b63940d6548598898bba435c48e5004e1013c6c5595958405a16232808f096523694b18e5858c89a3aa12e88cd5858e88e62c6 ++
      wordBlock 18 14 0x3b6a8edac3b6b55b5c5b6aa5b5c9b6a939135407562262f6b0e4803a40d5910⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h10 : BetaIrreducible2Modes.m3330.check models[3]! input10=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input11 : Chunk := ⟨199,
      wordBlock 18 60 0x8c0ccb4a836648e4885644169008cac0b4a92dcc8d4c13682cdba439e4938c24e4093ce24f68959038d3063da29530656d196b865c54990366c2d9b2b4b9033563539034e54d3b63540d55d958c0ae3b639765662e62d0b4bba435400d79239401384055959584059d256840948da52c69734a6a0b39034eb8c55d455d548f388e60e5983a62c6 ++
      wordBlock 18 1 0xe992⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h11 : BetaIrreducible2Modes.m3330.check models[3]! input11=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input12 : Chunk := ⟨203,
      wordBlock 18 60 0x2ea84bda235204d54135b44db0b36c6cdba439234e9823ae9137494e30939024f689534455d2563445a409691a5ad316c6c8d3063a898f34a54c195b465a9997152624498e126b4c9b2966cd22e40cbb0b5891a548597294b5002d614b5ad39400eb0b4f191565656101585059d2569435a56e32808f29652c694bda5cd239c28d5854e50e62c6 ++
      wordBlock 18 23 0xb6f136a25391256d716daa8dbc65b5c9b1926daa35235391398998eb59564415cd25ad6632608f6b256f298a80b4a92dc48b982⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h12 : BetaIrreducible2Modes.m3330.check models[3]! input12=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input13 : Chunk := ⟨204,
      wordBlock 18 59 0x230339503660ee2d200b4853846ce48897388b4a935204d54135b44d7513682cdb8c3921536364e4093ce254d1156d155bc5634459e296c2d5b55234e98f68a5a99990366cd29b3a8bb6335214dd9539b39395357656302b9521662e62d400bba435400e5003ac6d67495a50e523697348eb8c55d4559438eb863ce28f3a8e60e4e50d660e⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h13 : BetaIrreducible2Modes.m3330.check models[3]! input13=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input14 : Chunk := ⟨206,
      wordBlock 18 60 0x8f19252702d204b63635204d8133686ce9023a66936764e40953445719163445a4096b4c5b0b56d648f6aa52749686e5a8996a6663449ad326c2d2e40cd4853985938135765566168ed8e54859709662262d4a0b5ad35400d61635c48e5083a86ceb0b4f591561659d25681b8ca023c258f0b6628039c2957715604cba234e50d5c158e88e5c15 ++
      wordBlock 18 10 0x5b6aa6c649b6a8d48d380b9602e980b8b480392223260⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h14 : BetaIrreducible2Modes.m3330.check models[3]! input14=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input15 : Chunk := ⟨210,
      wordBlock 18 60 0x6c981b5ad79221ea0baf096d05eb5c4ae12bb9226e5284d8d937714f3a953745719166ca5b0b56c646c1d9b9926ed85d27476971da6476a25db9c786b6b076ac3dab266ad2a6d11bb49d2d6f1b9036ed12bb4a9302b4e88d5d956e88dbb6374675e01eb40d6d0b5b7656e0ee4f591561676649e8587aa26b528b846d57717a9715c155983ab12b ++
      wordBlock 18 19 0x2b6b1ac2d55a1b5b6a96dac7686ddb1b76d65db63796b6b6f2b9c4aedac6c0cdb173ac0cd326056161b0b5⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h15 : BetaIrreducible2Modes.m3330.check models[3]! input15=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input16 : Chunk := ⟨211,
      wordBlock 18 60 0xb417ae9034d9d956d155bc56c255b1b16d646ed85e38479615eba4ad2a6bda2b5206e485b9616ec644e40d3a2357095624659959ba236ed8dd03575615e06eac4ced585b81bae246b8b1938404f0953c644f59156565614168586c6b5b84076101d85076201e8407a161e880ad402bc64b43dad500b9401577157151b982ac1bab4c1b44cee05e ++
      wordBlock 18 6 0x740755cd25a40dd05e74902b4ad⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h16 : BetaIrreducible2Modes.m3330.check models[3]! input16=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input17 : Chunk := ⟨212,
      wordBlock 18 60 0x4d8d93cea4f68956f155d255c6459b29670a5b1916c6c7ad31eba4ad2a6d481b5326e40db9b2ae91a4c0ad503558919b94374275d5857891ab02bb42d6d485b5616e06eb83bae246b9b3938404f0b53c645610167496c2b5b8406e201bba476101d88076609e8407a201e8987aa25ea99ad402bc64b5102d500b846ee500b9422b0ee4e50d660e ++
      wordBlock 18 19 0x136f14dbc95b5976d2ddb4c4e82eb0335491956f26c2d5b2606d6b5d24074919eb59ad216b585b491ad902⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h17 : BetaIrreducible2Modes.m3330.check models[3]! input17=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input18 : Chunk := ⟨213,
      wordBlock 18 60 0xb595ad712b9226e9034d8d93ce255b4556f159b296c2d5b591bb616f689d03376e91e0ad79635e9027a64ab4a9af44ad274b9236e6caba4093b635765562466c0adb9036ed8ddd957891ab02bac4ced035b42d6dd95b89193d645610168406e101d07676101d9927a102b440ad402d440b5402e440b930557515654d5c5457551eb8caf389660e ++
      wordBlock 18 9 0x13ae16c0cd5cd25a40db0b56ee31d246ad2b6d246⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h18 : BetaIrreducible2Modes.m3330.check models[3]! input18=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input19 : Chunk := ⟨214,
      wordBlock 18 60 0x7ad26b485b84ad36564d9d938c24f6a956d155bc5574959c296c2d5b151b2466e649d27476a25eb4cacb1ad481b9236e70a4e04d66566e40db94375215dd957891ab133b7656e01eb89193c2d5585956565610167495a06d68405a50db8406e201d84076201d9927a101e8807aa25ea99ad402b528b5402dcd2b846ee50057151e99a4e50eb12b ++
      wordBlock 18 12 0x4db4536f14dbc9373276d25db59780bae02e55bc96a1b6c901b485⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h19 : BetaIrreducible2Modes.m3330.check models[3]! input19=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input20 : Chunk := ⟨215,
      wordBlock 18 60 0x7ac2eb485b5422e900ba40d32664f3893da255b455c6459e296c255b191b2666ed85bda27650dd95376971da9976e31dba4ac99ad481b640edc64b9236e70aba4093a235765566ce6e40db9436e88dbb63740d5d09d75216b903b5216dd95b9b393c254f59167495a06d69436e201e8587a202b500b41dad500b846ee500b942157517ae32bce2 ++
      wordBlock 18 8 0x4db295a5c76d66b0335616169006ee31bda5⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h20 : BetaIrreducible2Modes.m3330.check models[3]! input20=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input21 : Chunk := ⟨216,
      wordBlock 18 60 0x4eb85b2a0ad216b585af296d7124f38956d159b29678a5ad316c645b1b1b26679635ea64ad2a6d481b5b46ed2a4ed8d601e58919661659b39bb6375215d58577655e01eb5216d585b7656e06eb891ae6ce4e1013d645585958406c6b5b8406e201bba476101d88076649e8407a202b440ad1a2bc64b846ee44055d45b9827ae32bce257056b12b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h21 : BetaIrreducible2Modes.m3330.check models[3]! input21=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input22 : Chunk := ⟨217,
      wordBlock 18 60 0xb542138c255b45574957191670a5a309691a5ad316c545b1b1e38479615eb4c7ae92b4a9af68ad481b9616e70abb19166566e50dd09d75615e246ac4ceb903b5216e06eb891ae2c64f19156565610167495a50db1ad6e201ba646ee91d07676141d88076609e8407a201e8987aa26b500b43dad500b734ae11bb91015c546e60ab06eb53053943 ++
      wordBlock 18 13 0x136d14dbc536f24dcc93cd276d3156f257349b2606e141d2407491abca5⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h22 : BetaIrreducible2Modes.m3330.check models[3]! input22=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input23 : Chunk := ⟨218,
      wordBlock 18 60 0xad2b6d508ba40ee9184d8d93ce24f689534455b4556f159b29678a5a4096b4c5b0b56d545b591bb616f689d9037650dd95376a25da9976e31dba47a64ab4a9b5206d6d1b5bc6d903b9236e70a4ed8d503557655b02b6e50dbb6374275d485ac0aed035b42d6d485b7656e0ee5a50db0ad6e201e880ad402d500b846ee50055d45eb8caf389660e ++
      wordBlock 18 13 0x13ae176d65db5c4e82d66d6ac0cee6d657349b0b56ca01bb8c7ac2eb485⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h23 : BetaIrreducible2Modes.m3330.check models[3]! input23=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input24 : Chunk := ⟨219,
      wordBlock 18 60 0x6ee32d246b595ad712b5ccae12b4e3093ce255b4556f159e296b4c5b0b56c546c919bb617604ddba479635e9027a46ad2744e40d3b6359b39b12b6e40dbb6374676b133b7656e246b8b1ae6ce4e1013c2d4f59156765610167495a06d68406e101bba476101d9927a102b440b41dad440b744ae11bb9101575178675e99a7ae32bce257056b12b ++
      wordBlock 18 8 0x4dcc93ae1ad95ab7126c4cde02e55cc96903⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h24 : BetaIrreducible2Modes.m3330.check models[3]! input24=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input25 : Chunk := ⟨220,
      wordBlock 18 60 0x7ac2eb485af096e12b4d9d93902549d15c6459c296c2d5b191bb617650dda6476a25da9976e71e1ad7ad32b02eac1dab266ae40ad033b49d2d481b9236e70a4e88d5c255765566166e50dba236ed8dd03574676dc154f0b53c6455859563659d2568585a50db88076201e8807aa26b500ad4a2d500b744ae11bb940158137a669394357056b12b ++
      wordBlock 18 8 0x5686d6daa76d25db59bb6b1e02eac0cee02e⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h25 : BetaIrreducible2Modes.m3330.check models[3]! input25=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input26 : Chunk := ⟨221,
      wordBlock 18 60 0x55b455c6459b296b4c5b0956c645b1b1b26679636b4a9ad326d274b5206d6d1b9216e585b9636ec6c4e54d3a234ed8d5c255891966ce6e88dbb63740d5d48575615dd957891ad035b5216d585b7656e06eb9b3938404f1b1563656101681b6c6b5b8406e201ba6476101d88076649e8407a202b440ad1a2bc64b41d9575157551b9827ae32e05e ++
      wordBlock 18 8 0x56971e280ad216b4adad616bca54d8d93ce2⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h26 : BetaIrreducible2Modes.m3330.check models[3]! input26=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input27 : Chunk := ⟨222,
      wordBlock 18 60 0xad616bca54e6093da255bc55c6459b296c155b1916c6c79616b0f6ad2a6bda2b5206d4c9b9236e585bb191624659859d58577655e06e7891ad0b5b5216d585b81bae0eeb891938404f191561656101681b5a101b8406e201bba476101d88076649e8807aa26b440ad4a2bc64b5102dd12b846ee440b9325b9826ea85e9827ae72b4e957055660e ++
      wordBlock 18 12 0x4dbc536f25686eb6f14e82db0b56c981b4686d6b5d24074a02b485⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h27 : BetaIrreducible2Modes.m3330.check models[3]! input27=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input28 : Chunk := ⟨223,
      wordBlock 18 60 0xb417ad246b5ccae489ba40d36364e30956d15b0956c2d5b591b2466c999ba896ed85da64782b5e24479236b266ad2a6b902b644ee48db9b2aed124e40d3a234ed8d5c255891966566c0adba236ed8de01eac0aeb133b42d6e0eeb891938404f19156565614168586e101d8507a101e858ad402d0f6b5102d500b9401577157152d4c15983ae05e ++
      wordBlock 18 11 0x1da1b76d65db6374075690374179d2467a82deb597ad6eb4ad⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h28 : BetaIrreducible2Modes.m3330.check models[3]! input28=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input29 : Chunk := ⟨238,
      wordBlock 18 60 0xac0ced01db467459101922232b0992226b5bac982bc25b417ad910b84aee4880cbd83992153245913176506364196b46b9c8c3ba5a1b96b265d949b2b66ceaac1dad6f1b7192e40dbb192ed12bb4a83b631765466ce8e82e3b63942d65c259983a66ceac0aed0b5b7056dd95b83b835ad193266a89ad4a2bc640d3a453741a66a3cea8e88ee05e ++
      wordBlock 18 23 0x6528ac2d436f10dbc85b5916d706d951b6b236f696d665b5b96d7260ad9b6b2b6f1adbcad01bbb0b6edac0e44c548d9407660ee⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h29 : BetaIrreducible2Modes.m3330.check models[3]! input29=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

theorem span3330 : BetaIrreducible2Modes.m3330.Ranked models[3]! BetaPrefixes.p331 59 89 :=
  (((((ModeRow.Ranked.leaf (j:=59) (ids:=BetaPrefixes.p331) input0 (by decide +kernel) h0).append ((ModeRow.Ranked.leaf (j:=60) (ids:=BetaPrefixes.p331) input1 (by decide +kernel) h1).append (ModeRow.Ranked.leaf (j:=61) (ids:=BetaPrefixes.p331) input2 (by decide +kernel) h2))).append (((ModeRow.Ranked.leaf (j:=62) (ids:=BetaPrefixes.p331) input3 (by decide +kernel) h3).append (ModeRow.Ranked.leaf (j:=63) (ids:=BetaPrefixes.p331) input4 (by decide +kernel) h4)).append ((ModeRow.Ranked.leaf (j:=64) (ids:=BetaPrefixes.p331) input5 (by decide +kernel) h5).append (ModeRow.Ranked.leaf (j:=65) (ids:=BetaPrefixes.p331) input6 (by decide +kernel) h6)))).append ((((ModeRow.Ranked.leaf (j:=66) (ids:=BetaPrefixes.p331) input7 (by decide +kernel) h7).append (ModeRow.Ranked.leaf (j:=67) (ids:=BetaPrefixes.p331) input8 (by decide +kernel) h8)).append ((ModeRow.Ranked.leaf (j:=68) (ids:=BetaPrefixes.p331) input9 (by decide +kernel) h9).append (ModeRow.Ranked.leaf (j:=69) (ids:=BetaPrefixes.p331) input10 (by decide +kernel) h10))).append (((ModeRow.Ranked.leaf (j:=70) (ids:=BetaPrefixes.p331) input11 (by decide +kernel) h11).append (ModeRow.Ranked.leaf (j:=71) (ids:=BetaPrefixes.p331) input12 (by decide +kernel) h12)).append ((ModeRow.Ranked.leaf (j:=72) (ids:=BetaPrefixes.p331) input13 (by decide +kernel) h13).append (ModeRow.Ranked.leaf (j:=73) (ids:=BetaPrefixes.p331) input14 (by decide +kernel) h14))))).append ((((ModeRow.Ranked.leaf (j:=74) (ids:=BetaPrefixes.p331) input15 (by decide +kernel) h15).append ((ModeRow.Ranked.leaf (j:=75) (ids:=BetaPrefixes.p331) input16 (by decide +kernel) h16).append (ModeRow.Ranked.leaf (j:=76) (ids:=BetaPrefixes.p331) input17 (by decide +kernel) h17))).append (((ModeRow.Ranked.leaf (j:=77) (ids:=BetaPrefixes.p331) input18 (by decide +kernel) h18).append (ModeRow.Ranked.leaf (j:=78) (ids:=BetaPrefixes.p331) input19 (by decide +kernel) h19)).append ((ModeRow.Ranked.leaf (j:=79) (ids:=BetaPrefixes.p331) input20 (by decide +kernel) h20).append (ModeRow.Ranked.leaf (j:=80) (ids:=BetaPrefixes.p331) input21 (by decide +kernel) h21)))).append ((((ModeRow.Ranked.leaf (j:=81) (ids:=BetaPrefixes.p331) input22 (by decide +kernel) h22).append (ModeRow.Ranked.leaf (j:=82) (ids:=BetaPrefixes.p331) input23 (by decide +kernel) h23)).append ((ModeRow.Ranked.leaf (j:=83) (ids:=BetaPrefixes.p331) input24 (by decide +kernel) h24).append (ModeRow.Ranked.leaf (j:=84) (ids:=BetaPrefixes.p331) input25 (by decide +kernel) h25))).append (((ModeRow.Ranked.leaf (j:=85) (ids:=BetaPrefixes.p331) input26 (by decide +kernel) h26).append (ModeRow.Ranked.leaf (j:=86) (ids:=BetaPrefixes.p331) input27 (by decide +kernel) h27)).append ((ModeRow.Ranked.leaf (j:=87) (ids:=BetaPrefixes.p331) input28 (by decide +kernel) h28).append (ModeRow.Ranked.leaf (j:=88) (ids:=BetaPrefixes.p331) input29 (by decide +kernel) h29))))))


end Seven.GateBits.BetaIrreducible2Rows10
