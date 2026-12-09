module

public import Draft.Core.GateRowsData.Suffix32111
public import Draft.Core.GateRankedSpan
public import Draft.Core.GateRowsData.BetaIrreducible17Modes
public import Draft.Core.GateRowsData.BetaPrefixLists

@[expose] public section

/-! # Scalar-representative centre-word blocks -/

namespace Seven.GateBits.BetaIrreducible17Rows11

def input0 : Chunk := ⟨143,
      wordBlock 18 60 0x31234c4cd500d74035d03d7448dd2a249ba4276b0a01d31320c792336a918d0464411cd449d252840509c316d6c83d72689c9bc74270d0c0347122a468ada232b30cb4c336b1163145e454dacc52a72672c9d2b42f425c48a636310a4c42d318d92676518d94676c42b71712c847b40add02b897162ae85474ac42bb111e250a497914a5692c62 ++
      wordBlock 18 4 0x449191364336531b61⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h0 : BetaIrreducible17Modes.m3322.check models[3]! input0=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input1 : Chunk := ⟨144,
      wordBlock 18 60 0xc5b4b4035d2a274b492b694c1ab31320c54832a2ccb4b45b5927494ad852da5500ad4270521014842c5b5b2689c9d272b61d09c34488d12a346f2d1c4b4b4b252a4a81a2a468ada2c6c672672c9bc895ad25e489a1b2a86d1c2a499d9295b519db10abc446f111dc847897162ac64c632465612958519cb211dc8d8340ab25c44a6324b18b1711 ++
      wordBlock 18 10 0x33655126626e8c9dad32a2519924664d1daa500d7102b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h1 : BetaIrreducible17Modes.m3322.check models[3]! input1=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input2 : Chunk := ⟨145,
      wordBlock 18 60 0x28079201ec899b2676d12a4902e26e90a91831220c79232a2d236049d25407351bcb1300c4d8314a8c8c032689d01cf4488d12a34b4b29bc8ada232b30cb4c45e4526f2509d14dacc5b471b19c9d2b4274d2d309a1b298d8aa1b2ac6cc6364656d26764b19310abc846f2366d1a249a1c2ae851c2c51d2b40abd1d2895a925c4497914a56b1711 ++
      wordBlock 18 4 0x44d9b2488336514cd4⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h2 : BetaIrreducible17Modes.m3322.check models[3]! input2=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input3 : Chunk := ⟨146,
      wordBlock 18 60 0xd00d7407526e90c1ab312211990473511d64476b126f149d2528404ad85402b509c14840c4d9314a8c9bc72b61d09c344a8d1c48a81a2b688ca8c32b30cb4c336b116d145e451b59509d14b4cc6d67274ad09d34b4c250b497922686caa1b2ae8f10adc446f111dc5c4b40ad256a0aba1318c92c65518c9474ac8477474a25e45281a4a5692d62 ++
      wordBlock 18 11 0x11274c92032488c92a091ab276b519134664d4075c40af1913⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h3 : BetaIrreducible17Modes.m3322.check models[3]! input3=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input4 : Chunk := ⟨147,
      wordBlock 18 60 0xd1c5b4b4926e909d94276b0a9182b694c4c831520c71232a2ccb4b45b5918d0466411dac49d252b615210b1360c5b5b2689c9d272b59cad874488d1bcb4712252a4a6f2336b14274c52a71b59c99cb4274d0a109b1b2ae90c5ad499d9295bc42af10adc846f211ed1d2497162ac6519584a5612c65519cb111ec5c5b40ab25c449b194b18b1711 ++
      wordBlock 18 12 0x2b6b51264449994910336512902509114d94c9b289dad474494075⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h4 : BetaIrreducible17Modes.m3322.check models[3]! input4=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input5 : Chunk := ⟨148,
      wordBlock 18 60 0xc9a3b448dd12a74a8926e909dac28074a91831220c79232a2ccdaa473511d6448d81274951bcb102ec9a272b19d2d2cada232b30cb4c336b1179149bc94b4cc5b471b19c9bcb42f4298d8ab1b318d9195a4656d263651d2710abc42b7111bc846f215bd02b740aed1a24ab192ae85295851d2b10aec8d83474a250a4971125e45295a4b58b1711 ++
      wordBlock 18 6 0x44d932500d2440cd9450bd14035⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h5 : BetaIrreducible17Modes.m3322.check models[3]! input5=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input6 : Chunk := ⟨149,
      wordBlock 18 60 0x536509dad300d51993500d7102bd00d7471626e90c1ab4634119104735127494a1012da5509c31364c5b5b1910c9bc72749d09c34300d19c8a91a2b688cacc32d30cdac45e451b59c99cb274ad0bd0942d2686cab1b2ae8cc42d465691c2a499d94676c446f111dc5c4b211bc847897162ae84c632518c9474ac5c5b474a256a497914a069295a ++
      wordBlock 18 4 0x3264f2505d1400cd94⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h6 : BetaIrreducible17Modes.m3322.check models[3]! input6=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input7 : Chunk := ⟨150,
      wordBlock 18 60 0xd12a4902e270b0ada531220c79232a2ccdaa49d252da5501cd484352d2d4daac4d931366c9a274300d12234712d2d2c94a92a068a91a2b688cb4c330b11b594b6894274c52a7291ad08d34274d2d3095ad25e48a636310b4c636460691c2a499d9295b4b1912d64c42af111bc4477115bc5c4b2364c8d98ab19465612958518cb211dd02ac9711 ++
      wordBlock 18 13 0xcd9544d994993c92209ba3276b4ca8946649199348d912843500d71913⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h7 : BetaIrreducible17Modes.m3322.check models[3]! input7=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input8 : Chunk := ⟨151,
      wordBlock 18 60 0x4807b102bc81cf2264c899b2676240b89ba42ad84c48831e491dac49d252840501cd46f2c4d931366c52a34073d09c34488d12a34b4b29bc8ada232a30cacc32d30cdac45b451791509d14b4cc5b47274ad08d34b4c298d8aa1b2a870c5ad318d9181b46569195b498d926764a06d2d64c42b7115bc85789a1c2ae85474ad1d2895a925e45295a ++
      wordBlock 18 10 0x44d9b1266c52032488c92349b6129b294d9428079102b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h8 : BetaIrreducible17Modes.m3322.check models[3]! input8=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input9 : Chunk := ⟨152,
      wordBlock 18 60 0xc40af1913c9a3b4035d01d744a925b589ba4276b0a11d31e48cdaa476b120754898122704a101402b509c316d6c80d720f5c89832689c9bc7402bd1c48a81a2a468ada232a30cdac45b452da2509d314a9d09d34a8c250b49b1b2ae8caba4470a91c2dc446f111dc5c4b40add02b895a8298c4aa19498c52c65518cb10aec84749a19498c9281a ++
      wordBlock 18 11 0x112745264d4244536509ba3313351913466491993489914035⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h9 : BetaIrreducible17Modes.m3322.check models[3]! input9=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input10 : Chunk := ⟨153,
      wordBlock 18 60 0x330b5236449d394035c40af4035d12349910270b0c4c831c491840463411d644a8654073521014843c4d9316d6c9a2746f2d1c4b4b4b25b44a91a330b116d14a469427452d3314a9c99cb4234d09d34b4c250b4a6362a86cc42d318d926764a56d2c64c42b71712c847b2366d02b740ae25c58a6312a8651c2c519cb111ec5c589a19499c92c62 ++
      wordBlock 18 8 0x29a391b6344981136444d9b126032a24cac9⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h10 : BetaIrreducible17Modes.m3322.check models[3]! input10=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input11 : Chunk := ⟨196,
      wordBlock 18 60 0x9899933642e408d4813664cda1b396b4e81a4cd9936364e4093da2548d1595b5759162445a4096c2a5b0b16d648cbda34298d2063ac98f68a5481968665a1c96b2662449923664cd9ad326cd52ed8cd48539a38e6ce4e40d5cd557455601e8e98e3ba398918ea193a86d3c2c4f0b556328f0b0b4295610e52342ee8cd5054e10d674e973566286 ++
      wordBlock 18 2 0x352353913⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h11 : BetaIrreducible17Modes.m3322.check models[3]! input11=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input12 : Chunk := ⟨197,
      wordBlock 18 60 0x55b5957165644159125a40169188c98232f094902524699320b6362e408da1b396b4ea8c4cd99374e4e409595b575916c2c5b59232468cd9a3c629686e5a8c989126cd22ed8cd48537654e6ce4c0ad3b6357655615e8e98e3b6395216624699b38b5a82ee90d50035c5958425a06d68408ca123c2c8f2b6523694a0252f03a87262844e10d674e ++
      wordBlock 18 7 0x1515e2d200b48536640e4884e4015036⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h12 : BetaIrreducible17Modes.m3322.check models[3]! input12=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input13 : Chunk := ⟨199,
      wordBlock 18 60 0x5656969008cbc252409932264c92e408da1936e90dd9439214eb4c3ad70eba44d8c536364dd25390255e455d645b0b634298d2063ac98ee863c628f58a5481968665d949b2b66cd535214e68e39b39503557355624659b3a62462d400bba435400d71235c5967495a102523694a1a52f09a864b4292ee8538424f589563159d2a3286973566286 ++
      wordBlock 18 8 0x3a648d48d58c18b48536648ea8955c595910⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h13 : BetaIrreducible17Modes.m3322.check models[3]! input13=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input14 : Chunk := ⟨203,
      wordBlock 18 60 0x9491a64c82dc44d48139214ea8c3ae91390255c4557495640d59135656d691a5b18a32468c99a3b618f18a3cd2949d25a8c976526244992366cd22e40cd48537654e6ce39c5939034ed8d5d955891a3a8b8ed8e54859891a66ce2d6a0b5ad2ee90d50035c48e5004e1013c644f1955672559d9584059d26328094a0252f698a00d5014e10a6284 ++
      wordBlock 18 15 0xb6f63b6b55b5b5b6b636f696d6cb4802d214e4885644169005a40e32608f6965240⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h14 : BetaIrreducible17Modes.m3322.check models[3]! input14=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input15 : Chunk := ⟨204,
      wordBlock 18 60 0x8c0b63cd499324da1936e90dd9439214eacc3ad3136314d8d937494dd2956d155c4557915644d595b576516c2d8cbda34298eb263cd28f68a5ac9993366c2d9b34a6cd42e40cbb6335214e68e39b3939034ed8d5cd55807966ce8ed8e503598078b5002ee90d50035e48e5005a561695b8ca02523694a0262802d0a4d5014f58a52f49ab325cd5 ++
      wordBlock 18 12 0x2dbc936f2580ba602e2d200b48539220ea8b5644159585a4016903⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h15 : BetaIrreducible17Modes.m3322.check models[3]! input15=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input16 : Chunk := ⟨206,
      wordBlock 18 60 0x8f19252462d2a4d4813664cda1c36e8ce7924cd9936364f68952345491157115b0b2302e8c91a3da29491254819686e5a89989126b4c9b0aa6c2c9b0b4bb63340d4dd95380793903540d55d955857a3a638ed8e601e98918b42d2d400b505358c8e50039404eb193ac6d3c2c558c967495a06d68438f0b6523694a00d50135c44bba34e10d674e ++
      wordBlock 18 10 0x9b19262662d200b4a835200e4883a40cea8b565616900⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h16 : BetaIrreducible17Modes.m3322.check models[3]! input16=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input17 : Chunk := ⟨210,
      wordBlock 18 60 0x6d6b5d2464d9d939024f689524455b45595b5a8716c2a5b0b5b2866e409da64786b5e48d7a649eb4cac1dab0aeac3dab4a9ad326bda2b5206d6d1ba40aec644e98d3b63573555d155891966ce75215dd9578079e0ae7857ab073ae40ee246b9b393c2c5a10dba6476649ea89558c558437610ee11db9415384359d39b8436e98dbba3b43d6d505 ++
      wordBlock 18 6 0x6ed31da1b76d6ddb5cb9a395246⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h17 : BetaIrreducible17Modes.m3322.check models[3]! input17=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input18 : Chunk := ⟨211,
      wordBlock 18 60 0x55b59b9907491abda5b447ad712b5c5939025a8716c2c5b191e4457ae92bd12b92353a634ed8d5c655765566ce75115d48577655e01e78579e246b7656e01eb8c1ae6ce4f0b13c65558d9567256101681b5a10168436c2b5b8806e991bba476101d9907a101e8437a202b440ad116b500b5402dd12b94013c626e109d073b41cd38436e10ee11e ++
      wordBlock 18 6 0x4db395a1b56871db4cadc4ab716⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h18 : BetaIrreducible17Modes.m3322.check models[3]! input18=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input19 : Chunk := ⟨212,
      wordBlock 18 60 0x5a40d6b4b6d6b5e2407a561eb4bba40d36314d8d956d155c456c2d5b191e24479115eba4ad2a6d274b5c46ec644e40d3b63573555d9559b39bb6375115d48577655e01eac2aee01eb9b3938404f1913c655610167495a10169586c6b5b8406e201bba476101d9907a101e8807a20eb445ad402bc64b5402e4c9b94015631b5406e4456e20ed075 ++
      wordBlock 18 4 0xb5a3936d159b5ae68e⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h19 : BetaIrreducible17Modes.m3322.check models[3]! input19=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input20 : Chunk := ⟨213,
      wordBlock 18 60 0xb644136314e4093b6155b455791573515d945ad316c2d5b189b5a975205dba47ad31eb5c7ae92b02eac2bab4a9af68ae48dbb189601e5891966ce740d5d48578079e0ae78479e246b8c1938404f5915636559c9584056109b0ad6e101bba4741d9d84076649e840ad402d076b5402dd12b9102e4c84e1093c624f589b8426ee86bc62b7356e11e ++
      wordBlock 18 11 0x136d176d65501d580bae02eb9a396a197491ab485b447ad712⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h20 : BetaIrreducible17Modes.m3322.check models[3]! input20=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input21 : Chunk := ⟨214,
      wordBlock 18 60 0x55b596b4b786adeb4b7ae8ed246b5b5ae9034c999367655c456c2d5b189b9926ed85d481786b6d7115745566ce7891ab0abae40ed035b891ae3064e1015632559d958405a06d68405a561b8406e201d07676101d84276201d9927a101e8807aa26b500ad416d076b5102dd12b9102e4c8b940538424f0a93c626e109d9936ee8ed505b7456e11e ++
      wordBlock 18 4 0xb82ad5a1b76d6566d6⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h21 : BetaIrreducible17Modes.m3322.check models[3]! input21=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input22 : Chunk := ⟨215,
      wordBlock 18 60 0x5a401eba1b9226e9004c0b936765491156d155c455cd457651624459b296a1c5b0b1b02e6c919b5a96f6a9d48176e91e95a7ad31eba4ac1dabda2b5c46e2444e40d3a6358919e01eac0aeb073ac2aee01e4f0b168435a561bba4741d9d88076649e8807aa2eb500b41dad500b846ee4c9b94013d625610d674a6ee85d843ad40538436e10dba63 ++
      wordBlock 18 8 0x74079d15e79522d01eb82addb5976d7166c9⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h22 : BetaIrreducible17Modes.m3322.check models[3]! input22=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input23 : Chunk := ⟨216,
      wordBlock 18 60 0x5a86db5ad74a01e1abb5c4ae488ba40d363255b4557915644d5cd45891166ca5ad316c2a5b0b56c647ad32bda2b40ced6d1b8912ec65bb4493903571955d95740d5d44575216b1abae40d38404f1913c655610167495a06db0ad6e101ba6476101d9927a101e880ad102b445af192d440b846ee4404f0a9674a7aa32e4456ee8dd075b5416dd15 ++
      wordBlock 18 6 0xb522136d14dbc56accadc495cd2⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h23 : BetaIrreducible17Modes.m3322.check models[3]! input23=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input24 : Chunk := ⟨217,
      wordBlock 18 60 0x5ad2de9587ad2ee90355c4566ca5b191bb6176a31e24479115eba4b5c4539034ed8d5c655765566ce6ed8dd44575215dd957891ab0abb7656e2464e1013c645610167495a10169586c6b5b8806ee91d84076641e8407a201e883ad102b445ad402bc64af196d076b5102d500b744ae11bb9322e500b94053c626e10ad5016c2adb883b41d6e11e ++
      wordBlock 18 6 0xb82ad36ca59b5956d6573496903⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h24 : BetaIrreducible17Modes.m3322.check models[3]! input24=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input25 : Chunk := ⟨218,
      wordBlock 18 60 0xac3d6b485ad2a2e900ba40d36314d8d956d155e455cd45759166ca5b0b5b5a96f6a9dba176e91e95a7ad31eba4ac0bab0f6ad2a6b4c9af34ad6d1b5c46d903b807539034ed8d50355807966ce6ed8dd03575215e01e78a1ab0abae40ed485b807ae6ce59d25b8806ee91d9927a201e8837aa26b500b5402e5004f589563159d29b0aeb9335b883 ++
      wordBlock 18 16 0xb5a39e5484db4536f24f349db5976d71501d59b59bb4b74076e68e5656169005a40dd280⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h25 : BetaIrreducible17Modes.m3322.check models[3]! input25=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input26 : Chunk := ⟨219,
      wordBlock 18 60 0xadc5966d674919e1ab7a40ed712ba40d56d1573516b4c5b0b56c62786b5eb4c7ae92d6d1ba4095d1559b39b903740d5dd957891ab02bae40ee246b8c1938404f5915632559d9584059d25681b5a101b84076101d84276649e840ad402b505b41dad440b5402e440b932138424f1893d6259d29b8426ee85d993af189b1ab6ee8ed505b7456e11e ++
      wordBlock 18 4 0x4db4536f176d66b712⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h26 : BetaIrreducible17Modes.m3322.check models[3]! input26=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input27 : Chunk := ⟨220,
      wordBlock 18 60 0x74a01eb59b49193676571916a1c5b0a96c2c5b0b5bb616f689d48176991e1ad7a649eb4cac0bab266af0aabda2b8912e902bb1913a63576556246740d5dd9578579e246ac2aeb1abb807ae2464f0b13c2d558c956365a10db1ad6e201ba6476201ea897aa2eb500ad416d076b846ee500b94055843b41ced501b847538436e10db883b5416dd15 ++
      wordBlock 18 8 0x79522e0ab5686d5a1c76d25db5976d715246⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h27 : BetaIrreducible17Modes.m3322.check models[3]! input27=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input28 : Chunk := ⟨221,
      wordBlock 18 60 0x56d71b03374a02b4a8b9221363655b4557915656d5cd45759166ca5a8716c2c5b1916c6576e91eb4caf68ad6d1b5bc6e48dbb1953a634ed8d5d956c0add44577656dd95b891938404f0b13c655610168405a10db0ad6e101ba6476641d9927a101e8437a202b440ad116bc64b5102e4c959d29695a6ee85ea8cb41cee4454e10db843b41d6d445 ++
      wordBlock 18 1 0x15b59⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h28 : BetaIrreducible17Modes.m3322.check models[3]! input28=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input29 : Chunk := ⟨222,
      wordBlock 18 60 0x5b6b2e68e5a86db5ad74901d28078902e9034d8c5363655b455913589116c2d5b191d2447ae92b0aead2a6bda2b5206d6d1bb4493903573555d9559b39b90375115d485782bab1abb9b3938404f195563256101681b5a101b1ad6e101bba476101d99076649e8407a202b440ad116bc64b43dae4404f0a9ea8cb8475b1ab6ee8dd075b5416dd15 ++
      wordBlock 18 2 0xb5a3936d1⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h29 : BetaIrreducible17Modes.m3322.check models[3]! input29=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

theorem span3322 : BetaIrreducible17Modes.m3322.Ranked models[3]! BetaPrefixes.p331 57 87 :=
  (((((ModeRow.Ranked.leaf (j:=57) (ids:=BetaPrefixes.p331) input0 (by decide +kernel) h0).append ((ModeRow.Ranked.leaf (j:=58) (ids:=BetaPrefixes.p331) input1 (by decide +kernel) h1).append (ModeRow.Ranked.leaf (j:=59) (ids:=BetaPrefixes.p331) input2 (by decide +kernel) h2))).append (((ModeRow.Ranked.leaf (j:=60) (ids:=BetaPrefixes.p331) input3 (by decide +kernel) h3).append (ModeRow.Ranked.leaf (j:=61) (ids:=BetaPrefixes.p331) input4 (by decide +kernel) h4)).append ((ModeRow.Ranked.leaf (j:=62) (ids:=BetaPrefixes.p331) input5 (by decide +kernel) h5).append (ModeRow.Ranked.leaf (j:=63) (ids:=BetaPrefixes.p331) input6 (by decide +kernel) h6)))).append ((((ModeRow.Ranked.leaf (j:=64) (ids:=BetaPrefixes.p331) input7 (by decide +kernel) h7).append (ModeRow.Ranked.leaf (j:=65) (ids:=BetaPrefixes.p331) input8 (by decide +kernel) h8)).append ((ModeRow.Ranked.leaf (j:=66) (ids:=BetaPrefixes.p331) input9 (by decide +kernel) h9).append (ModeRow.Ranked.leaf (j:=67) (ids:=BetaPrefixes.p331) input10 (by decide +kernel) h10))).append (((ModeRow.Ranked.leaf (j:=68) (ids:=BetaPrefixes.p331) input11 (by decide +kernel) h11).append (ModeRow.Ranked.leaf (j:=69) (ids:=BetaPrefixes.p331) input12 (by decide +kernel) h12)).append ((ModeRow.Ranked.leaf (j:=70) (ids:=BetaPrefixes.p331) input13 (by decide +kernel) h13).append (ModeRow.Ranked.leaf (j:=71) (ids:=BetaPrefixes.p331) input14 (by decide +kernel) h14))))).append ((((ModeRow.Ranked.leaf (j:=72) (ids:=BetaPrefixes.p331) input15 (by decide +kernel) h15).append ((ModeRow.Ranked.leaf (j:=73) (ids:=BetaPrefixes.p331) input16 (by decide +kernel) h16).append (ModeRow.Ranked.leaf (j:=74) (ids:=BetaPrefixes.p331) input17 (by decide +kernel) h17))).append (((ModeRow.Ranked.leaf (j:=75) (ids:=BetaPrefixes.p331) input18 (by decide +kernel) h18).append (ModeRow.Ranked.leaf (j:=76) (ids:=BetaPrefixes.p331) input19 (by decide +kernel) h19)).append ((ModeRow.Ranked.leaf (j:=77) (ids:=BetaPrefixes.p331) input20 (by decide +kernel) h20).append (ModeRow.Ranked.leaf (j:=78) (ids:=BetaPrefixes.p331) input21 (by decide +kernel) h21)))).append ((((ModeRow.Ranked.leaf (j:=79) (ids:=BetaPrefixes.p331) input22 (by decide +kernel) h22).append (ModeRow.Ranked.leaf (j:=80) (ids:=BetaPrefixes.p331) input23 (by decide +kernel) h23)).append ((ModeRow.Ranked.leaf (j:=81) (ids:=BetaPrefixes.p331) input24 (by decide +kernel) h24).append (ModeRow.Ranked.leaf (j:=82) (ids:=BetaPrefixes.p331) input25 (by decide +kernel) h25))).append (((ModeRow.Ranked.leaf (j:=83) (ids:=BetaPrefixes.p331) input26 (by decide +kernel) h26).append (ModeRow.Ranked.leaf (j:=84) (ids:=BetaPrefixes.p331) input27 (by decide +kernel) h27)).append ((ModeRow.Ranked.leaf (j:=85) (ids:=BetaPrefixes.p331) input28 (by decide +kernel) h28).append (ModeRow.Ranked.leaf (j:=86) (ids:=BetaPrefixes.p331) input29 (by decide +kernel) h29))))))


end Seven.GateBits.BetaIrreducible17Rows11
