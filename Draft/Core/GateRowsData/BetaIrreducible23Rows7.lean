module

public import Draft.Core.GateRowsData.Suffix32111
public import Draft.Core.GateRankedSpan
public import Draft.Core.GateRowsData.BetaIrreducible23Modes
public import Draft.Core.GateRowsData.BetaPrefixLists

@[expose] public section

/-! # Scalar-representative centre-word blocks -/

namespace Seven.GateBits.BetaIrreducible23Rows7

def input0 : Chunk := ⟨122,
      wordBlock 18 60 0x96342898114221a5cd1c2414a80644019180664819930952025ad0a46049921264e1c2a888da2a1c8b0b64a1b936ab101ec40bb10abc4c031366c80772280c8d9b2689c9d274280d1c4b47498481a4a4bc4c80237088a8222b08aa662aa18b09642b09282f1756c8cc32731c9dc740b3d04af4173d0cc02958868724a8bc84772360055a32320 ++
      wordBlock 18 3 0x21266889da4276⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h0 : BetaIrreducible23Modes.m1072.check models[3]! input0=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input1 : Chunk := ⟨123,
      wordBlock 18 60 0xc5958136604e8014a806348226008bd023640932442701122044c91152448d2126421cd2888da2a1b8a8722c658b696427090a024cad936ab101ec40bb1284c81d72366d00af4033d01cf40add056f46cad1bcb474906368256911122120688ec22adc90ec24a4b0a6621c148b2964a0bc5d5b209dc8a832771056a0199008ec043b087253116e ++
      wordBlock 18 6 0xc889022e40963612a08aa73106e⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h1 : BetaIrreducible23Modes.m1072.check models[3]! input1=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input2 : Chunk := ⟨124,
      wordBlock 18 60 0x963612a684b9a2a9cc5858227009334427010bd844c9113344993870aa1cd5876b2223688a024a8992b264cad936ab101ec40bb111bc5c4b201dc83d72260c9a2726f1d00af4033d1a2413b411122120688ec243b0c837419980a66045888a8862a998b0962ca58b3964a0bc827722a0c8ac3412bd04cf42b0056a019908a867211d872531696 ++
      wordBlock 18 4 0x876a8244d051a01850⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h2 : BetaIrreducible23Modes.m1072.check models[3]! input2=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input3 : Chunk := ⟨125,
      wordBlock 18 60 0xa16043301254e122684a9b46b104d98191008bd8236408d9848d2888da2260889c22a1c8b0b62cad908da42709286e4a89930b64cadc40bb201dc847b2260d056f4300d19cb468908c8044488481a1d6c9292f1320d192814e88aa662ca58b3964a0b933ab20b5c8cc34173d0cc018d010bc044c88a86710aec447b17160636028d8c45bb1696 ++
      wordBlock 18 1 0x22a5c⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h3 : BetaIrreducible23Modes.m1072.check models[3]! input3=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input4 : Chunk := ⟨140,
      wordBlock 18 60 0xd1b27469129434a58d4b3954953c41b895ad29414a5ad2a870c6313286d167645b59181b4656d1c2a499d92c644b5912da5518c548435256d4daac446f1712c846f2364d01cf468925a58aad92ac8d47b25200f20ddd05b8aa2131c28c7323282ccb0b32e2d1656470511c544b097209dc82d72135d04cf4173d1c2b10aec8474c7b2c45bb1696 ++
      wordBlock 18 4 0x476a946f15264f2264⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h4 : BetaIrreducible23Modes.m1072.check models[3]! input4=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input5 : Chunk := ⟨141,
      wordBlock 18 59 0x14990471a948135214d4953c41bb205d298d8aa1b2a870aba431220ca1b499d928404a461295b4b5912da5c4d9b16d6c857b2300c8d9b415bd09c118d85200f10dec4c9b2326d1928961631420c52831620c70a31cc8ca0b458591756461411c6c475512858c44bb209dc8a834173d0ac34330d1cc895a826870c5a8470b12c65475b32320⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h5 : BetaIrreducible23Modes.m1072.check models[3]! input5=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input6 : Chunk := ⟨142,
      wordBlock 18 58 0xc4980a40d29420a58d31cc52c6d5182548505254d4c6dd1c249500290b4aba4312a0c631318d91dac4b6954840c40bb1300c4d83201dd1a27468e255a0969629014aad9c4c8320dd254a09b9c29cc4aa2131620cb0b458591850461611c5449dc52858c427b209dc8a8322b0c8cc340b3d04af4133d05cc95a8465612c65c42bb2360⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h6 : BetaIrreducible23Modes.m1072.check models[3]! input6=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input7 : Chunk := ⟨143,
      wordBlock 18 60 0x4b69346c9d1a44a40d29420ab9c32e251c6a518254850c41bb10eec8b80aba4318c516764a4612c2d4b5914749c80772260c8d934300d1a2746f2d1c48969626b70a40531ec51d6a49ec528d8c4c9b464a254a0ab9931420c52831e2916164595918584a1612c2551dc94c6ac427b209dc82d72330d0cc34732c447b474a31ec91d6c5192b1696 ++
      wordBlock 18 1 0xa4ad⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h7 : BetaIrreducible23Modes.m1072.check models[3]! input7=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input8 : Chunk := ⟨144,
      wordBlock 18 60 0x29634c731471a947715204d48505254f22e0d1c2494a825b5897922686ca42d296b4c4a83286d16764656d1c2a499d92da5c42af1280c4d8316d6d09c346892901518d84a36310dec4c9b2326d19289528314a0c78a3282ccb0b45959185046161195049dc528584b097112ec8a8322b0c8cc32370d02cf4173d0cc0ab19318cb211dd02af2320 ++
      wordBlock 18 3 0xa4c829034a50d⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h8 : BetaIrreducible23Modes.m1072.check models[3]! input8=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input9 : Chunk := ⟨145,
      wordBlock 18 60 0x31cc548535254f106ed1c2494a82a870aba432a2d16764b1914676c4d9b2689c9bc72749d01cf411bd1a2746f226b70aad931ec51d6a49ec5464e51ec94803c4c83416e254a096162ae64c508314a0c78a3282d1616459591950475512771c5d5b22a0c8ac32330c9cc740b3d04cf4370470b12958c8d8340ab2ac84c7b2475b3116ec8c83416b ++
      wordBlock 18 4 0xc5b48aadc29420ab9c⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h9 : BetaIrreducible23Modes.m1072.check models[3]! input9=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input10 : Chunk := ⟨146,
      wordBlock 18 60 0x25848a40d4a66148135214312a0c5d4b205d25c4897922ae90ca1b32c6d181a465691c2a4b0b52d6451d2710adc4a131364c846f2260d00af40add09c34280d1d249adc29014aad931ec51d6a49ec52d2551ec9480226e70ab993282ccb0b32e2d1850461611c54471b12858c827720b5c84d722a0c8ac3412b256a0aba1318c92c65c84751d6c ++
      wordBlock 18 5 0x3475131bc71260c5b4b46c9⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h10 : BetaIrreducible23Modes.m1072.check models[3]! input10=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input11 : Chunk := ⟨147,
      wordBlock 18 60 0x29420c731471a94771521414953c41bb205dd1c2494a82540096d62ae90c4a832a2d1676463411dac499d92da5c4a031360c5b5b2749d09c34689d1d2518d84a36310dec45af1326c8c9b464a254a09b9c31cc8cb0b461411858465411c544a163209dc8a832330d02cf412bd05cf4330d0dc095a82ac64c5a84656129584b19723605192b2320 ++
      wordBlock 18 2 0x2932148d0⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h11 : BetaIrreducible23Modes.m1072.check models[3]! input11=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input12 : Chunk := ⟨148,
      wordBlock 18 60 0x4b69346c9d1a44a40d29420ab9c4b39546095254f10ee252a096d62ae90c63132a2ccb1b476b12d6451d254c2dc407b1300c4d831364c5b5b4300d1b28969626b70a40131ec51d6a49ec547b2c437b116bc4c8320dd25858ab99314212c2551dcb209dc8a8322b0c8cc32731d04cf43702a864ab194a56310aed02acc7b2475b14d6ac5a5b2320 ++
      wordBlock 18 1 0x14789⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h12 : BetaIrreducible23Modes.m1072.check models[3]! input12=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input13 : Chunk := ⟨149,
      wordBlock 18 60 0x471a9481352143106ec43bb1656c5d4896d625e489ba4296b4aba4310b4ca1b459d91c2a476b126f14b0b52d644b6954749521031364c5b5b2260c8bc32300c9d27402bd09c3474929014aad931ec51d6a49ec528d85200b1320d19289528314a0ca0b32c2ccb8b459591850461611d544a1612c2551dcb112ed04af4330d1c289716c8474c7b2 ++
      wordBlock 18 9 0x3475131bc746c92ab70961229034a50d29634ab9c⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h13 : BetaIrreducible23Modes.m1072.check models[3]! input13=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input14 : Chunk := ⟨150,
      wordBlock 18 60 0x476a8a50d29634c73151dc548135214d4953c41bb4709252a09b1b296b4aa1c312a116764606d26764b1912da5519d9481b5210f1280c4d9b215ed01cf46892901547b2c4c83416e254a09616314a0c70a31e28ca0b32c2d1616459591950471511c6c49dc52c25c8a8322b0c8cc32370d02cf4173d0cc3470a4a563211dc8d8340abc45bb2320⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h14 : BetaIrreducible23Modes.m1072.check models[3]! input14=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input15 : Chunk := ⟨151,
      wordBlock 18 60 0xd1b24aadc51ec4a58d2ae7148135214d4953c41bb12a0c8177237425e48aa1c31bc92d644b69547495256f102ec4a031366c857b2260c89c32366c9d27402bd00cf40add09c346cad1bcb474926b70aad931ec51d6a49ec5464e51ec9480325858ab9931621161645d591850461611c54471b12858c5d5b209dc82d722a0256a12c6531ec91d6c ++
      wordBlock 18 5 0xaae425b48a48531bc716d2⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h15 : BetaIrreducible23Modes.m1072.check models[3]! input15=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input16 : Chunk := ⟨152,
      wordBlock 18 60 0xc498346c9d1a44a40d29434a58d4a6612c6d521409a1b26c6caba4318c4ca1b32c6d1990470a91c2d4a1012da5518c54840c40bb10adc44771284c5b5b1712c80d72260c9bc74270d1c4896962ab64ab234b49547b25200f20dd25858c7323282ccb0b32e2d1850461611c544a163109ec82772135c8a8322b0d0ac095a8316a0c632c42bb1696 ++
      wordBlock 18 4 0x31bc51daa51bc54993⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h16 : BetaIrreducible23Modes.m1072.check models[3]! input16=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input17 : Chunk := ⟨153,
      wordBlock 18 60 0xd1b274691471a948135214d49532a870c429318c4c636499d926f14a10129184b1912d6451bc948435256f2260c8d932366c9bc74270d0c034712d1d38969629014aad94a3631320c83772326d1928952831420c52831c28c7323282d161645d591850461611c14471b11d544a1612c25c427b209dc82d72330d05cf4330475b3116ec5a5b2320 ++
      wordBlock 18 4 0x29234a4ad312b546f1⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h17 : BetaIrreducible23Modes.m1072.check models[3]! input17=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input18 : Chunk := ⟨196,
      wordBlock 18 60 0x4ddd9678a975526ced2d414b79236c6ceb1b4d8d936764f6a956365644d595b5664d68435a469695b5b59232368cd9a3cad8f6aa527494a1a52f6968725ac99a86e6ac99ad726c2d9b2b4d69135ec8db234d9393d225b5b25ad99a9326c9539434e58539634e60a3a8315943570515c548cb1a32e68e8863aa18f088b4292d00558035a00a5204 ++
      wordBlock 18 2 0x2eb84db9b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h18 : BetaIrreducible23Modes.m1072.check models[3]! input18=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input19 : Chunk := ⟨197,
      wordBlock 18 60 0x55dda33468f29652b0975526cea2d400b5ad2dc58d71636e90e4853940136364d9d9374e4e4095636559d95d645a469695b5b59232368f2b652f09a86e6c2c9b2b53d224f5b168035b5b253b49a9326c9539614e58d39c28ea0c3ae7158135614d5943570515d548c89a32c68cb9a3ce28f3a938425610d684294a1262845600d664a948125c94 ++
      wordBlock 18 5 0xb5852dcd8db9c3a82d3776⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h19 : BetaIrreducible23Modes.m1072.check models[3]! input19=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input20 : Chunk := ⟨199,
      wordBlock 18 60 0x35858db9c5585956565a309698294d125d542d400bb614d8d9691a8c8da3c2d94a1a5a1996b326b5c9b0b66cad2d5a4b7b12dec93d225a3696d6a5b5b23d6a9481a5ad996b70d58139034e70a39e28eb8c3ae7139424f1a9561155d45577157551685a8c89a32a68cb1a3a218eb863ce25a10a6acc2d004d40135ec4e4054f5a9664a8c81a6adc ++
      wordBlock 18 2 0x36d70dadc⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h20 : BetaIrreducible23Modes.m1072.check models[3]! input20=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input21 : Chunk := ⟨203,
      wordBlock 18 60 0x94b1a538498b026a9b9b2966cea2d204b5a82d6b4d71636c6cdba439214e5ad39b28eba44d9d937494f19557495640d59135765166ca5a409691a5a561695b8c91a32f68ed865244949d2528094bda5cd29aa2e6cac9b2b4b56935a44db234d9393d225a36a6a4c35cc4e5854f1a957515650d59538cb1a32e69aa713c629aa30bb215992a5c94 ++
      wordBlock 18 17 0xb6f635bd8eb4b55b596dad8f6965b5b9ad6cb5412d614db8c36e7136564f1b568c25a5016943⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h21 : BetaIrreducible23Modes.m1072.check models[3]! input21=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input22 : Chunk := ⟨204,
      wordBlock 18 58 0x3ac2d678a5a309698296a6e5d549b3b4db1b39b28e7923ac6ceba45640d59135656d5d948c8da3c2d948da528696a2e6a8b9b0b66cad2dec4b7b235a44db2355ec568da9481a5ad92d4a4e40d39e28eb8c5584559435a50a32268ca9a32c68eb863ce28f3a8b42935404d7914f589695a94bd25cd49ab30b4012ec84e4054f5aa3206⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h22 : BetaIrreducible23Modes.m1072.check models[3]! input22=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input23 : Chunk := ⟨206,
      wordBlock 18 60 0x394b5377659e2a534496a6e5d542d204b4a92de48db1b39e48eb1b4d8d936764f6a95d645a10d695b5b0b56d648c8da32668ca0233668f0b63da2949d2528096a2e624498a026a8b9ad326b5c2d014b5692dec8d6914d9396d6c39434e58539634e60a39e2957715604d58535650d5953570526a0c2d40652342ec84e4054e00958035a00a5204 ++
      wordBlock 18 4 0x2dac653709ad2cdb9b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h23 : BetaIrreducible23Modes.m1072.check models[3]! input23=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input24 : Chunk := ⟨210,
      wordBlock 18 60 0x4f495b1b5b437937764f095b0b6af396ed2d4d8d9581b575916c2d76649e0ad786b5ea897ad32b076af192d11bb7192dd12bb355364e5b5b1b16e6e009d80376931e8027a92ebd25b46ceed224f08958135614d59435654d5d5459829b06e6ea85d8537660de09d7a609e99a7a972b4c1ad3a6bd2ab5306e4c5b943556317664ee4cd4e0096802 ++
      wordBlock 18 1 0x2bda5⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h24 : BetaIrreducible23Modes.m1072.check models[3]! input24=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input25 : Chunk := ⟨211,
      wordBlock 18 60 0xb416eeceabb4a936364dd393c655606d595b5759166ca5a06d69026c1d9b1ad6e201da8c76e91e0ad786b5e8407a409eb4c7ad71eba4ac3dab445af196bd12b40ced0f6b5402dd94b9216e48db9322e500bb3493d225b5b1d80376241da4cb7252ed225604d5853570515d5478275ea5c7aa71eb8cac1babce24e10958435a109b8425992abd22 ++
      wordBlock 18 8 0x7ad2eb485af695b1b57a00ed0de4ddd9db9c⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h25 : BetaIrreducible23Modes.m1072.check models[3]! input25=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input26 : Chunk := ⟨212,
      wordBlock 18 60 0x781b6b528af396e585b963536364dd253c2d4f19559035656d695b5b0b5b1ad6e101b8806ed85bba476101d99076991da8c76e91e0ad786b5ea8b7ae92b0f6ad0a6b440ad206b500af192d11bb5326dc64b7652e01db846ee4c9bb192ec656ec86b401b725156115654d5c546ea85e05d78275eb8cac3bad133b7152e4c5558c5d883ad406e445 ++
      wordBlock 18 17 0x2d01e4e54169037ad2db1b5b4379360e4dd4537714f09556165982569405b095ba2176971db9c⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h26 : BetaIrreducible23Modes.m1072.check models[3]! input26=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input27 : Chunk := ⟨213,
      wordBlock 18 60 0x6e885d0b676e25db9cac4dab581af396d1364d8d93c2d558d96c2d6c1d9b9926ed85dba4782b5e8407a409eb4c7ad71eba4ac1dab0f6ad206d0f6b5102d481b5326d500b7652e485b9236e500bb1893d22b9016e448bb48939425584557515755169426e609baa178275e85a7a609eb8cac1bab12eaf3a9674a5a109b8426ee86e4cd5992abd22 ++
      wordBlock 18 10 0x74079d05e7427ad05eb447ad0de4ddc53c25558595656⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h27 : BetaIrreducible23Modes.m1072.check models[3]! input27=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input28 : Chunk := ⟨214,
      wordBlock 18 59 0x1b1b5ad016d0de4ddc53c255595aec6abb3aaed2d4dd25581b59b2969585b0b5b0766ed85d99276a25e1ad7aa2eb0f6ad206b4a9b43dad11bb9102ec624d939d803af496e448bb4893c2255d4557715604d59435654d660a5a169baa17660de19dac1bab0eeaf38ad133b943538425a109d8837664eb501b54053802599296802746cebd22⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h28 : BetaIrreducible23Modes.m1072.check models[3]! input28=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input29 : Chunk := ⟨215,
      wordBlock 18 60 0x5b091db9cad606e508b9426ece4bb3a936365a06d68435b0b1b0766e649bb6176e85e8807a20dea1c7aa2eb076ad206b500af68ad11bb5206dc64b7652e11b4d93968035a369b16e6ec85d8037a92d57715604d58535650d5953570515c5457551baa17a609eb8c7ae72b06ead306b4e9ad4a6bceab44cd3d625610d674a6ee86b5015600dd893 ++
      wordBlock 18 6 0x4dcc6e12b4dbc56903782ad3776⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h29 : BetaIrreducible23Modes.m1072.check models[3]! input29=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

theorem span1072 : BetaIrreducible23Modes.m1072.Ranked models[3]! BetaPrefixes.p331 50 80 :=
  (((((ModeRow.Ranked.leaf (j:=50) (ids:=BetaPrefixes.p331) input0 (by decide +kernel) h0).append ((ModeRow.Ranked.leaf (j:=51) (ids:=BetaPrefixes.p331) input1 (by decide +kernel) h1).append (ModeRow.Ranked.leaf (j:=52) (ids:=BetaPrefixes.p331) input2 (by decide +kernel) h2))).append (((ModeRow.Ranked.leaf (j:=53) (ids:=BetaPrefixes.p331) input3 (by decide +kernel) h3).append (ModeRow.Ranked.leaf (j:=54) (ids:=BetaPrefixes.p331) input4 (by decide +kernel) h4)).append ((ModeRow.Ranked.leaf (j:=55) (ids:=BetaPrefixes.p331) input5 (by decide +kernel) h5).append (ModeRow.Ranked.leaf (j:=56) (ids:=BetaPrefixes.p331) input6 (by decide +kernel) h6)))).append ((((ModeRow.Ranked.leaf (j:=57) (ids:=BetaPrefixes.p331) input7 (by decide +kernel) h7).append (ModeRow.Ranked.leaf (j:=58) (ids:=BetaPrefixes.p331) input8 (by decide +kernel) h8)).append ((ModeRow.Ranked.leaf (j:=59) (ids:=BetaPrefixes.p331) input9 (by decide +kernel) h9).append (ModeRow.Ranked.leaf (j:=60) (ids:=BetaPrefixes.p331) input10 (by decide +kernel) h10))).append (((ModeRow.Ranked.leaf (j:=61) (ids:=BetaPrefixes.p331) input11 (by decide +kernel) h11).append (ModeRow.Ranked.leaf (j:=62) (ids:=BetaPrefixes.p331) input12 (by decide +kernel) h12)).append ((ModeRow.Ranked.leaf (j:=63) (ids:=BetaPrefixes.p331) input13 (by decide +kernel) h13).append (ModeRow.Ranked.leaf (j:=64) (ids:=BetaPrefixes.p331) input14 (by decide +kernel) h14))))).append ((((ModeRow.Ranked.leaf (j:=65) (ids:=BetaPrefixes.p331) input15 (by decide +kernel) h15).append ((ModeRow.Ranked.leaf (j:=66) (ids:=BetaPrefixes.p331) input16 (by decide +kernel) h16).append (ModeRow.Ranked.leaf (j:=67) (ids:=BetaPrefixes.p331) input17 (by decide +kernel) h17))).append (((ModeRow.Ranked.leaf (j:=68) (ids:=BetaPrefixes.p331) input18 (by decide +kernel) h18).append (ModeRow.Ranked.leaf (j:=69) (ids:=BetaPrefixes.p331) input19 (by decide +kernel) h19)).append ((ModeRow.Ranked.leaf (j:=70) (ids:=BetaPrefixes.p331) input20 (by decide +kernel) h20).append (ModeRow.Ranked.leaf (j:=71) (ids:=BetaPrefixes.p331) input21 (by decide +kernel) h21)))).append ((((ModeRow.Ranked.leaf (j:=72) (ids:=BetaPrefixes.p331) input22 (by decide +kernel) h22).append (ModeRow.Ranked.leaf (j:=73) (ids:=BetaPrefixes.p331) input23 (by decide +kernel) h23)).append ((ModeRow.Ranked.leaf (j:=74) (ids:=BetaPrefixes.p331) input24 (by decide +kernel) h24).append (ModeRow.Ranked.leaf (j:=75) (ids:=BetaPrefixes.p331) input25 (by decide +kernel) h25))).append (((ModeRow.Ranked.leaf (j:=76) (ids:=BetaPrefixes.p331) input26 (by decide +kernel) h26).append (ModeRow.Ranked.leaf (j:=77) (ids:=BetaPrefixes.p331) input27 (by decide +kernel) h27)).append ((ModeRow.Ranked.leaf (j:=78) (ids:=BetaPrefixes.p331) input28 (by decide +kernel) h28).append (ModeRow.Ranked.leaf (j:=79) (ids:=BetaPrefixes.p331) input29 (by decide +kernel) h29))))))


end Seven.GateBits.BetaIrreducible23Rows7
