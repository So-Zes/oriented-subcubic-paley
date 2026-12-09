module

public import Draft.Core.GateRowsData.Suffix21122
public import Draft.Core.GateRowsData.Suffix31211
public import Draft.Core.GateRankedSpan
public import Draft.Core.GateRowsData.BetaIrreducible18Modes
public import Draft.Core.GateRowsData.BetaPrefixLists

@[expose] public section

/-! # Scalar-representative centre-word blocks -/

namespace Seven.GateBits.BetaIrreducible18Rows40

def input0 : Chunk := ⟨17,
      wordBlock 18 60 0x1520458d21640c599218910648d1932465491a408695b8c91a32668ca023b618f0b63cad8f68a3daa948da527494bda5cd29765262809a86e6ac99ad72b02ead102b481ad2a6b500af192bda2af6aad033b5102d500b744ae01db846ee485b9234382b150d63b03974566306ac58ee15e148d854851891a3b6394c025d959891a6300b40d6dd95 ++
      wordBlock 18 39 0x25390b952035a914e50695a98a1032600e20059001a10069188f692b4a8ad2b6bdadb40dadd92b92205833190765b139887a62869b46ab561af58ad075b5416e0ceb847aed4cbb57032460cd9033a40d2a435ad0e4085244⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h0 : BetaIrreducible18Modes.m1648.check models[3]! input0=true := by
  apply ModeRow.check_shared (columns := Suffix21122.fits)
  all_goals decide +kernel

def input1 : Chunk := ⟨21,
      wordBlock 18 60 0x7a101e8807a409e91a7aa25eb4cad102b4a9ad402bc64af68ad033b41dad440b5206d500b734add12b7652e11bb9102e48db9326e500cc2b73246cc99b3280ccc033364d49135274d4a035300d5b475712d8077611bd856f6244d8c0367497833ab163b857b31abd4655b02b6e40dbb63740d5d0f676349eac9ac0aed035b807ae549cce935035 ++
      wordBlock 18 26 0x7a86ebc2dd58d9b8436e20ddad176bc6bd62b5116d505bb53337a2cdeab5791d8a1b6306d9d39b02e6e201b9026ee91d84076201d9037644dd992⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h1 : BetaIrreducible18Modes.m1648.check models[3]! input1=true := by
  apply ModeRow.check_shared (columns := Suffix21122.fits)
  all_goals decide +kernel

def input2 : Chunk := ⟨22,
      wordBlock 18 60 0xd5e47611ed8a1b674e0c99833a40d20434a90d6b43902149d052f61634859921891064851923464c919524695b8c91a32808ed863c2d8f2b63da2949d2528094bda5cd2989126a1b9aa266b5ccc0bb30adcc99b3280d40cf5244d4a0356d1d5c4b611bd8a036689d9b2b67490e0ac54351887a3b0398c18548518918681b8cc023b6398c035035 ++
      wordBlock 18 31 0x35075d823458401620059001a10068801a40c69188c9823c648f6923da5949c262409ad6f3260d49c352f6d59db56d60d0a4641d96c4e5cd59b40a6d1acc2af3163cde8b37aa⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h2 : BetaIrreducible18Modes.m1648.check models[3]! input2=true := by
  apply ModeRow.check_shared (columns := Suffix21122.fits)
  all_goals decide +kernel

def input3 : Chunk := ⟨24,
      wordBlock 18 60 0x2ee90d48135400d6d135e48e48d39400e6ca3ac6ceb5c4e10139024f0b53c644f5913daa558d9567655b4556f15610159035644d66ca59d25681b5a103302ecc2b73280ccc033364d40cf5244d4c03601dd846f615bd8a036300d9a24ba6335114e6464e20d668ecc6af51952d100ba642ed8cd440359d8e6ce4e20139034f2b55d955a2035035 ++
      wordBlock 18 30 0x39a255cd25764969005a4633260d49c35276d4bdb56f2d8900d43535414da444e0ad674e5b2156c8dcc2af3163cdeab611ed857b6286d8c1b674e2d0b4b4a92d400b5ad⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h3 : BetaIrreducible18Modes.m1648.check models[3]! input3=true := by
  apply ModeRow.check_shared (columns := Suffix21122.fits)
  all_goals decide +kernel

def input4 : Chunk := ⟨0,
      wordBlock 18 60 0x49d99403588872221e88a1a40f59132644cd933364cd5258b8a51d29694c1ab328cd115e458b9201d501cd48735252d4b4b842ba12d687072201d25064a7a22a468ada2458a52832509d14b4c5353214a985b461ad18b06a2c2a908b24a3425e48aa1c2ae8cc429316b4c6314656d1c2d4b5921c2a888d222f692b249a1c498c494294a06a4234 ++
      wordBlock 18 16 0x4458e20ce90354c99244d911766893262ccd2664c9ba3310c5182a460ad184348d99274e⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h4 : BetaIrreducible18Modes.m2620.check models[3]! input4=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input5 : Chunk := ⟨1,
      wordBlock 18 60 0x460ad215e48d91236649d994075840ae201e888722c1c24478999026e90c03331c49102e44579162e481d52260501cd42705210d4b4b84ab212d084b5a402b90a0244c893348a91a499892872535324284928d24c8c256b49712298d8aa1b318d9295b51d3a1cad8734a223488bda2a1c932b495a8268711c2c4b195467290bc12c62530b24a8c ++
      wordBlock 18 13 0x1116346d8e408d32449126044d91176689234cd948b328a03328479102b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h5 : BetaIrreducible18Modes.m2620.check models[3]! input5=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input6 : Chunk := ⟨3,
      wordBlock 18 60 0x90aba44cd264409918280d4a5a129e84c79244079102e458b91d5c47591201d48981427052529495a5352a121e84a1a12ae84b4212d484b5a201d883d62c1d913224cd226e84a7a22a469162949d2927624a1092d5a5353214a992bd24cd4250b4a636310b4c5a9318d94676530b622f42ae854672873522a1990bc095a925e45295a4b58a4acc ++
      wordBlock 18 11 0x1126044d911646893249992310c54035509d9462e8887a40f5⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h6 : BetaIrreducible18Modes.m2620.check models[3]! input6=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input7 : Chunk := ⟨7,
      wordBlock 18 60 0x46d854a7485aa626ca8b32899122644ca11e489912266501d610ab91226448d26e50a5a531c491c6449d25484252521494b84a1212d6852a22a8993328951926c44a91a49989284290a124c8c256b49b1b2ac6caba4316b5195b499d9295b519d94749872b622f690bda4cad256a0ab19316a119584a5614672872b222f090bc097114b18a4a8c ++
      wordBlock 18 10 0x2444d206690234c9124499224892b468cb94336511761⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h7 : BetaIrreducible18Modes.m2620.check models[3]! input7=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input8 : Chunk := ⟨8,
      wordBlock 18 60 0x8887a40f5913349910290d4a5a129e84a91831e49102e458b91b5c47591201d48d81494852529494b842ba128684aba12d6852a2201d883d62c1d902ae46f2254049ba129e88cdac458a5274a4b5694d4c86b464af493350942d26c6cab1b316a4c63646569195b518d94c2d88bd0aba151d2a1cd48a86495a925e45295a4b58a1a1990bd24acc ++
      wordBlock 18 9 0x9113326491364893262c8526648c431500d610ab⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h8 : BetaIrreducible18Modes.m2620.check models[3]! input8=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input9 : Chunk := ⟨10,
      wordBlock 18 60 0x310d5102b458a9182a460ad274e500d610ab88872221e900d4962e26440a51d29694c1ab328cd102e47591201d48d812761501cd484352522101e8487a122c84a0214a8880d62a898b074a7a22a468ada2509d14b4c535322c1a908b0aa1c2ae8cc63646069195b470a9267651d261a1b870b6223492a24c632530aa4a8b25c449b194a06a4234 ++
      wordBlock 18 11 0xc19548538c91032648cb9345d9a248945d8491ab266489ba3⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h9 : BetaIrreducible18Modes.m2620.check models[3]! input9=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input10 : Chunk := ⟨14,
      wordBlock 18 60 0xa89d2a2f6b1416cd1546d712a194b075484352d2d9a6468695ada57210dc993729ce96d6a7192a4c9a9336a505a9476a6f1ab476cd12458a51a194a0c92c1a509d14b4c652a5ada2709d1ca74a5b46ad1ab09d1181a4656d1c2d518c5467651d3991ab6664999936a991ca89a446e911da744a9d15a81cea11bb03dac4c9b13351c2c498c9281a ++
      wordBlock 18 13 0x29063a9b3ac115b1c4acc4449d999ba368999c48da5416951da819aa266⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h10 : BetaIrreducible18Modes.m2620.check models[3]! input10=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input11 : Chunk := ⟨15,
      wordBlock 18 60 0xa41ce9075a51169712a644a9d1aa8992a266a89d2a2f6b0479162e46d71484352d2d95a86620199a866e519ba468695a3a0721cdc990729ce9116a54629c64a9116a465a9322c500b1b2ac6f2b332acd12499894b4c53531a872729d2a91a4656d26764a56d474e646b5aba4701d5c1ada744aa073a847ac075b03d91c2c4b19546724b189ca8c ++
      wordBlock 18 22 0x46d8d126064eb1a48d6a2229260a4c429316a5182cd1a440ad182b4719527664ad912d5c656b59a63689d9a3a46aa31c5ad⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h11 : BetaIrreducible18Modes.m2620.check models[3]! input11=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input12 : Chunk := ⟨16,
      wordBlock 18 60 0xb335518404719123604ad652c1d525614b4b666a19ba4676b1a27068e81a8806aa25c2707220dc88b722ae96d6a7192a270a9182a465a9326a4cda9462a519a9bc51629509d194a9729d29501a5c46c274470b526364a56d2c64518d94749530b590ab646b5aba4701d5c0ae706b6911ba7356a11bb03d6c0f6b133529584b1959990681d5ca8c ++
      wordBlock 18 21 0x1a08ea9b3ac0d564e5193a0692229310a5181176146d86cc44662ada0ab682b9c489712a5c5ada43d69113a89d2c6c9⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h12 : BetaIrreducible18Modes.m2620.check models[3]! input12=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input13 : Chunk := ⟨17,
      wordBlock 18 60 0x712b6a2f4a8bdac6ce458b91d644ad652b614b0754842525699ba4689c1aa89709c1c992726aa9116a54629910a6462a4c9a9336a518a9bc6a918b0bc2c6f2458a51b5949d2928424b5694b4c656a59ba1736b296d1b0bd2cccc519d94749530b59992681d9c0ae72a269cd5a744aa11eb03d6c0f6b1335467251d2990ae6ae86911e4b58aac62 ++
      wordBlock 18 14 0x448b993aca499a9310a4c5a931ea51811b6166a05c3ac72e51462e709d9c48d⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h13 : BetaIrreducible18Modes.m2620.check models[3]! input13=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input14 : Chunk := ⟨18,
      wordBlock 18 60 0x4ad6d4b4966e8dc5ada718aa266b0bdac6f6b345527494ad852c1d509c14b4b68695a260689c1ada5709c1c87072221c88b72649c993a5c5aa2f0a9322a4f0a9466a51dab476c2f0b13c2c500b1b2accca46d6526624a1092c1a652a697114656d1c2a499d94749646ad91ad666499993701d9ca89a446e911da846ea11e4a5614672706aeac62 ++
      wordBlock 18 15 0x1c195b04551266692269266a4c5a9318a4c7a946046d86a6ca458a9182a46d6d1c62⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h14 : BetaIrreducible18Modes.m2620.check models[3]! input14=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input15 : Chunk := ⟨19,
      wordBlock 18 60 0xa899aa2f444579162e46d711d6449d252b595210d4948652a198a866e91aa8971221c8737220dc8a872649c9aa729ce9500a7192a4c9a9462a6f1b046ec500b1b2ac6f2b33491b5949d292d5a509d14b4c656a59b91729d29519a5c46a6f2b0bd2ccd4499d92d64519d94749642ad9992681cdaa636ae91ca894a561ca8ba7352c0734a5694c2c ++
      wordBlock 18 14 0x448b9136064eb2931046d85cb94ab329215e489d12b5b68999a276a444ea066⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h15 : BetaIrreducible18Modes.m2620.check models[3]! input15=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input16 : Chunk := ⟨20,
      wordBlock 18 60 0xa444e9c65a8bd11b5c475912c1d520ad9b94689c1a3a07264dc9aba51029c64a8982a270a9326a51da9bc6ad1db09c2c440b11c2c6f2b34491b5949d292d5a509d14d4c656a59b91729d296d1a9bcaad1ab0bd1181b470a91c2d51d2591ab646b599926664dc075a446e9d15b01d52c65518c9474a530a9a0756ae86a11dab195295a4b589ca8c ++
      wordBlock 18 11 0x11b6464eb29460a71111b6150912accab3111162a460a9c5ad⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h16 : BetaIrreducible18Modes.m2620.check models[3]! input16=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input17 : Chunk := ⟨21,
      wordBlock 18 60 0xa89d11c6449d252b61525614b4b66e91a1a568e81aa897220dc8ab726429116a5c5a9c64a8bc2a4c8a9406a519b0bc2c4f0b1402c6cab1bcacd1246d652662509d194a96a109c274a54069711a9bcaad1ab09d1195b499d9295b519d94749642ad91ad681d9aba4701d5c1ada744aa11ba847ac0f6465612c65519c9999072a2eac6572a32ac62 ++
      wordBlock 18 14 0x64e5193a064eb1a888a5181176146d86cc4446d6d98ab712a5c5ada7196a264⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h17 : BetaIrreducible18Modes.m2620.check models[3]! input17=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input18 : Chunk := ⟨22,
      wordBlock 18 60 0x6a20dc4ad716a690f5a8bd2a2f6b0bd9162e46d711d6448d812b594ad852c1d6620198a866e519ba46aa25c4887220dc992a435a9500a5b5a9910a9326a4f5a9462a519b1b29162946d65274a4b5694b4c5353195a966e469711a9bcac2f446569195b498d94631518d990ab642b5999272a26911ba846ec0f5b03dac4cd51d29aba14a5692d62 ++
      wordBlock 18 13 0x1c394a4b5292d6a4c42a31846d859a8170eb1cb94a9b29201e4ad6d2b5c⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h18 : BetaIrreducible18Modes.m2620.check models[3]! input18=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input19 : Chunk := ⟨23,
      wordBlock 18 60 0xa54769c62a8bd2c6ce46d711d644ad652c1d521c1494a66e91a8706b695c270721c1c992a445a9716a8bc2a4c9a9bc6ad1db13c2c500b1bcacd1246d65274a4a1092d5a52d3195a966e45a842736b296d1ab46ac2f4b3331181b470a92676519d94749530b591ab666499993681da911ba4476a11eb03d9467251d29aba1a8475295a4b58aac62 ++
      wordBlock 18 12 0x711c29266a4c5a946046d85c3ac72e51162a460a92a1b500d5c5ad⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h19 : BetaIrreducible18Modes.m2620.check models[3]! input19=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input20 : Chunk := ⟨24,
      wordBlock 18 60 0xa8992a266a89d2cd15458b91b5c4759127494b0754843525214b4b652a1aa896b695c4887264dca73a54629c64a9462a51dab476c500b34491b594a0c92c1a509d14b4c652a5ada2709d1ca74a5c46ad1ab09d1195b470a91c2d4b591474e646ad99926664da0766a991aba3706b5ca89a446e911da7456a073b01d92958518c9c07372a2d2632 ++
      wordBlock 18 13 0x2c11544d81926669222931046d85162a460a9276666e8da266a444ea066⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h20 : BetaIrreducible18Modes.m2620.check models[3]! input20=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input21 : Chunk := ⟨25,
      wordBlock 18 60 0xa89daa2f444579162e46d711d644ad6548435252d4b4b666a19ba468e81c843721cdc99072649c9a8726a9ca73a7192a065a8982a445a9182a4c9a9bc6c270b1b2ac6f2b33491b5949d292d5a509d14b4c656a59b91729d296d1a9bcaccd446569195b4a56d474951d3991ad66649a073681daac64b01d51c2c4b19599906ae869cd44a569ca8c ++
      wordBlock 18 14 0x448b9939064eb1a88870ea2946046d86acca440ad182b485792b5ba41ce9445⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h21 : BetaIrreducible18Modes.m2620.check models[3]! input21=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input22 : Chunk := ⟨26,
      wordBlock 18 60 0x4a865462a520ad9b9466e91a1a5689c1a3a06aa25c88872641c993a435a9440a5b5a9c64a89c2a460a9326a4cda9476a6f1b09c2cd12458a51a194b0694274652a5ada2729d296d1ab46ac27446069181b470a9281b518c54636530b591ab646b599936ae91c075702b9ca89a446e911da744a9d15a83dac0f6b133526314b195a075ab195281a ++
      wordBlock 18 17 0x1a08ea9b3ac11544981a488a4982c712b31111a1b66e8dc5ada7196a274b1b26cccd471912260⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h22 : BetaIrreducible18Modes.m2620.check models[3]! input22=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input23 : Chunk := ⟨27,
      wordBlock 18 60 0xa41ce90f5a899aa274a8bdac6ceb33551d5c4a8652c1d52d2d984066991aa89721cdca73a54029716a7192a4c8a9326a4cda9462a6f1b1402c6f2b3449162946865427452d3194a96a1c9ca74a5b46a91aab46ac2744656d1c2d4a56d463151d394c2d642b5aa636a991c0ad702b9ca89a73569d12a847aac64b13351c2c642ba911e4b1894c2c ++
      wordBlock 18 14 0xb03551260a49829310a4c7a946066a05182b49d999a6368999a27671235c4ad⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h23 : BetaIrreducible18Modes.m2620.check models[3]! input23=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input24 : Chunk := ⟨42,
      wordBlock 18 60 0xa819acccd0933426f1126484993126a84b4b848b212ae85b5a1c1c89bc62ac9900ce90d6a5b5a9c64a9336a4f1a9416a51dab476cd1205b444b4c852a616d186b4626328b06a422ca5b46a91a056b4195b06648199308d90236610bd844c9116b61cad888d222f68a86e2a1c90bda4ac9a446e9d12a83daa11bab192c0f5b03dac4cd870b24234 ++
      wordBlock 18 9 0x226cea833ac11509e8a16a9840ae201e933569913⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h24 : BetaIrreducible18Modes.m2620.check models[3]! input24=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input25 : Chunk := ⟨43,
      wordBlock 18 60 0xa644813a004e9016d60932025a5123c8494b8487a122e84aa212ac85b5a2280900ce46ca91bca9116a5c5a9910a7192a065a9196a4c8aa462c6cab1bcacd1209bc843ac12d3226f2928d24c8ca9bcaa91a056b418d20656c23a40a56c42f6872b61cd2888d22a1c932b6a0f6a847ac075b03d815a80664042f01132045a8872b2ac6592a32ac62 ++
      wordBlock 18 10 0x6d8e9063a9b3a248d8b236102b8807a2a8c8b0729712⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h25 : BetaIrreducible18Modes.m2620.check models[3]! input25=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input26 : Chunk := ⟨44,
      wordBlock 18 60 0xb335413a004e9016d60952025610968025a809bc42b591264049a812d2e128684aa212ac84b5a16d6883d62ac98abc640aba435a90f6a64429918a7192a065a9196a4c9a9336a6f1aa462c50005b4616d190a124c8ca5c46c274056b4195b08e90295b113344549116b61cad87356ac64b03d6c0f6b132415a808e802958872b24a8bab1964a8c ++
      wordBlock 18 10 0xa83381b6111bc44b498807a40f591bc64af1aa46ec6f1⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h26 : BetaIrreducible18Modes.m2620.check models[3]! input26=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input27 : Chunk := ⟨45,
      wordBlock 18 60 0xa746ac11e04eb016d606d7024c80ad642ba11264a10ae84aba12d685b5a201d8ab262c1d91b2a46f2a445a9910a6462a4c8a9326a6f1aa462c4f0b1402c6cab1bcacd120556417910a3c843ac12d3216d186b464af49335296d1a9bc8199208bd823a4113361cd588bd24cada847ac0f60634042f0873529cd4a83d415a90a56842f492b32ac62 ++
      wordBlock 18 6 0x85aba9260a518017a98887a9c62⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h27 : BetaIrreducible18Modes.m2620.check models[3]! input27=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input28 : Chunk := ⟨46,
      wordBlock 18 60 0x95802b590b69448d01252049921264c49aa12d2e12a885b5a203588a022a898b0764033902ae42a891bca9116a5c5a9910a9322a519a9476a918b1bcaccca06d6428f289bca2c1aa54069711a9bcaa91a0656c19920664c22f610bd84549116b61a1b870aa22f68a86e4a89930b6911ba744aa0f6a847ac0f608bc042f090bc24a8bb1322ac62 ++
      wordBlock 18 14 0x5eaa9066a49981b6185aa626caa9b2a10aba718ac6ceb3454136005b582549⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h28 : BetaIrreducible18Modes.m2620.check models[3]! input28=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input29 : Chunk := ⟨47,
      wordBlock 18 60 0x4d80136604e9025480958025a109bc42b590ae84474a126484b4b136aa101e840ba121e848b21ad489bc62ac9902ae4a339334a9c64a9326a518a9bc6c6cab1bc817910a3c843ac85b461ad189bca422c92bd24cd4a5c46a6f2b3332ccd406568195b08d9a22f48a86e2a1ca446e9cd2a81daa11bb01d84548870b24a8b056a4295a10bd24acc ++
      wordBlock 18 7 0x29066a9b26a6caab32a10aba444ea066⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h29 : BetaIrreducible18Modes.m2620.check models[3]! input29=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

theorem span1648 : BetaIrreducible18Modes.m1648.Ranked models[3]! BetaPrefixes.p33 8 12 :=
  (((ModeRow.Ranked.leaf (j:=8) (ids:=BetaPrefixes.p33) input0 (by decide +kernel) h0).append (ModeRow.Ranked.leaf (j:=9) (ids:=BetaPrefixes.p33) input1 (by decide +kernel) h1)).append ((ModeRow.Ranked.leaf (j:=10) (ids:=BetaPrefixes.p33) input2 (by decide +kernel) h2).append (ModeRow.Ranked.leaf (j:=11) (ids:=BetaPrefixes.p33) input3 (by decide +kernel) h3)))

theorem span2620 : BetaIrreducible18Modes.m2620.Ranked models[3]! BetaPrefixes.p331 0 26 :=
  (((((ModeRow.Ranked.leaf (j:=0) (ids:=BetaPrefixes.p331) input4 (by decide +kernel) h4).append ((ModeRow.Ranked.leaf (j:=1) (ids:=BetaPrefixes.p331) input5 (by decide +kernel) h5).append (ModeRow.Ranked.leaf (j:=2) (ids:=BetaPrefixes.p331) input6 (by decide +kernel) h6))).append ((ModeRow.Ranked.leaf (j:=3) (ids:=BetaPrefixes.p331) input7 (by decide +kernel) h7).append ((ModeRow.Ranked.leaf (j:=4) (ids:=BetaPrefixes.p331) input8 (by decide +kernel) h8).append (ModeRow.Ranked.leaf (j:=5) (ids:=BetaPrefixes.p331) input9 (by decide +kernel) h9)))).append (((ModeRow.Ranked.leaf (j:=6) (ids:=BetaPrefixes.p331) input10 (by decide +kernel) h10).append ((ModeRow.Ranked.leaf (j:=7) (ids:=BetaPrefixes.p331) input11 (by decide +kernel) h11).append (ModeRow.Ranked.leaf (j:=8) (ids:=BetaPrefixes.p331) input12 (by decide +kernel) h12))).append (((ModeRow.Ranked.leaf (j:=9) (ids:=BetaPrefixes.p331) input13 (by decide +kernel) h13).append (ModeRow.Ranked.leaf (j:=10) (ids:=BetaPrefixes.p331) input14 (by decide +kernel) h14)).append ((ModeRow.Ranked.leaf (j:=11) (ids:=BetaPrefixes.p331) input15 (by decide +kernel) h15).append (ModeRow.Ranked.leaf (j:=12) (ids:=BetaPrefixes.p331) input16 (by decide +kernel) h16))))).append ((((ModeRow.Ranked.leaf (j:=13) (ids:=BetaPrefixes.p331) input17 (by decide +kernel) h17).append ((ModeRow.Ranked.leaf (j:=14) (ids:=BetaPrefixes.p331) input18 (by decide +kernel) h18).append (ModeRow.Ranked.leaf (j:=15) (ids:=BetaPrefixes.p331) input19 (by decide +kernel) h19))).append ((ModeRow.Ranked.leaf (j:=16) (ids:=BetaPrefixes.p331) input20 (by decide +kernel) h20).append ((ModeRow.Ranked.leaf (j:=17) (ids:=BetaPrefixes.p331) input21 (by decide +kernel) h21).append (ModeRow.Ranked.leaf (j:=18) (ids:=BetaPrefixes.p331) input22 (by decide +kernel) h22)))).append (((ModeRow.Ranked.leaf (j:=19) (ids:=BetaPrefixes.p331) input23 (by decide +kernel) h23).append ((ModeRow.Ranked.leaf (j:=20) (ids:=BetaPrefixes.p331) input24 (by decide +kernel) h24).append (ModeRow.Ranked.leaf (j:=21) (ids:=BetaPrefixes.p331) input25 (by decide +kernel) h25))).append (((ModeRow.Ranked.leaf (j:=22) (ids:=BetaPrefixes.p331) input26 (by decide +kernel) h26).append (ModeRow.Ranked.leaf (j:=23) (ids:=BetaPrefixes.p331) input27 (by decide +kernel) h27)).append ((ModeRow.Ranked.leaf (j:=24) (ids:=BetaPrefixes.p331) input28 (by decide +kernel) h28).append (ModeRow.Ranked.leaf (j:=25) (ids:=BetaPrefixes.p331) input29 (by decide +kernel) h29))))))


end Seven.GateBits.BetaIrreducible18Rows40
