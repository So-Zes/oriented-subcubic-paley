module

public import Draft.Core.GateRowsData.Suffix21122
public import Draft.Core.GateRowsData.Suffix31211
public import Draft.Core.GateRankedSpan
public import Draft.Core.GateRowsData.BetaIrreducible18Modes
public import Draft.Core.GateRowsData.BetaPrefixLists

@[expose] public section

/-! # Scalar-representative centre-word blocks -/

namespace Seven.GateBits.BetaIrreducible18Rows35

def input0 : Chunk := ⟨21,
      wordBlock 18 60 0xd9a3b6c85db2376d02db46b6d4cdb571b2666d2a5b8806e991bdaa741d9d27475205d84076649e24479215e48d7aa26b246ac99ab440ae40ad274b5102d6d1b734ae244b9102e4c9b9b2ae91acca033364cd2a73902ced875300d5c4b5913d8c036749da40b6b4c79919e68eae98ebb03d7215d485759dae246bac6f3903ced8f3cadcf5935485 ++
      wordBlock 18 41 0x1b3a477649e280b6442d912b9b26e900ba46f34adced935500d92236549da463695bdad6db6466da05b6a96de89b7aa6e10dbba374655d681b41d6d0f5b5416da44b69d2dad1b6bc6db03b6c4edcd5b7456e0cecc58f611ed857b6286⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h0 : BetaIrreducible18Modes.m4564.check models[3]! input0=true := by
  apply ModeRow.check_shared (columns := Suffix21122.fits)
  all_goals decide +kernel

def input1 : Chunk := ⟨22,
      wordBlock 18 60 0xd847b674edb2176c8ddb40b6d1adb53033640ce9035ad0ed843da20f6a852f615b4458d217650654919b28695b1ad306b5c8c0ba32808f2b650339520656d195bc6601d98a026a1b9aa273280cd2073902ced875280d640f611bd92176b4c0c6ac50f51465460ce1857a382bd72175d150ed8c5d9519b3a50359521666ce9a2033b63cf5935485 ++
      wordBlock 18 40 0x9a32264c8d9c1a52f0950d658d00d6a439aa153c4599394bd25af1973526a8ccda073702d5c443b648c2b634a8958da56f295bda601b9922334a8ced935500d64436488da46258839735662869a06a68cacc2af3163cf40b3d62⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h1 : BetaIrreducible18Modes.m4564.check models[3]! input1=true := by
  apply ModeRow.check_shared (columns := Suffix21122.fits)
  all_goals decide +kernel

def input2 : Chunk := ⟨24,
      wordBlock 18 60 0x2f688bdaa340ccd500358d8d7923640cdd9438074e5003a468eb1b4c0b932664e1013c2d540cd5274558d958405891167495a1016b4c5ad7330adcca033300ccd933481cd2a73b61d4a035300d52075712d640f611bd8a036485dad30e21e38c195435551175c85d7454b3a42e40cd03534c00dd954d1013b63580796549ce40f3b63cf5935d12 ++
      wordBlock 18 32 0x36c4cdb94d444f571136648e918541d96b5bda4036b592ec0cd5054d0a5382b590756646cc58f3d62d847b6286d9a3b674edb2176c8ddb46b6d4cdb570b02e2d400b5ad2e408bba4⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h2 : BetaIrreducible18Modes.m4564.check models[3]! input2=true := by
  apply ModeRow.check_shared (columns := Suffix21122.fits)
  all_goals decide +kernel

def input3 : Chunk := ⟨0,
      wordBlock 18 60 0x48d9127669132644cd93334c7aa445794daa84aba20f58abc64b4b2506496d12a068a91a328d0cb4c45b4528324b6894234509d2142986b462c1a8b68a422c92d3095ad26c6caa1b2ae8cc429316b4c631318d9181a4606d195b470a91c2d499d9295b4b591463151d3a1c2a87356223488bda2a1b90bd89a1c298c51c2c498c64c2a4a06a1a19 ++
      wordBlock 18 6 0x326ad135e893d4999326e4cca89⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h3 : BetaIrreducible18Modes.m3106.check models[3]! input3=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input4 : Chunk := ⟨1,
      wordBlock 18 60 0x48d99276624478999026e50a5a0440b9115e45c591910481d54833521cd4b4b848ba16d686d721d948b69644c892d2e4cca29bc8a91a32a30cb4c499894234509d14d4c89bca2c62908b242ac256b497122686ca6362a86caa1c316b4c6364606d195b4a06d2d6451d3a1a1b872b6223488bda2a1b908da4cad256a0c5a8519ca22f0530b24234 ++
      wordBlock 18 7 0x224752606c9dad2a06d191a476b52364⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h4 : BetaIrreducible18Modes.m3106.check models[3]! input4=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input5 : Chunk := ⟨3,
      wordBlock 18 60 0x488d9423691334911e26e50a41d29685101e440b91716464411d5c49d852918509c1494a536aa122e8807620f526e44a6f229e88a91a32b3116294a1c94d4c536b21429852a626f28b18a4ccc936b0942d298d8aba4310b4c5a9318d9195a499d94631518d9467651d254c2d8734a1cd588bd222f6908da4ac9930b4aba1498c5474a2686642f4 ++
      wordBlock 18 4 0x326a8941d26648c48d⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h5 : BetaIrreducible18Modes.m3106.check models[3]! input5=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input6 : Chunk := ⟨7,
      wordBlock 18 60 0x31220c54831b28ca8b32d2d16d645c5918d046441207548d8127614ad85494852d2e12d085b5a226088e822c658b69640ab9132246f293328951929bc8ca8c336b117114a1c9291a536b21b5989bca2c6290ab24c8c256b49b1b2ac6caba4316b5195b499d9295b519d94749872b61cd288bda42f6256a09716316a119584b19622f090bc12c62 ++
      wordBlock 18 18 0x322ad131e891d5111e84e522075306b54076842b620f68ad8e44ad24478999026e509dac29680ada5⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h6 : BetaIrreducible18Modes.m3106.check models[3]! input6=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input7 : Chunk := ⟨8,
      wordBlock 18 57 0xc8ab26649115b488d942369132644cd26e50a91831220ca8b480d5236049d8546ca848ba12ae883d640ab93328951926e44a6f232b31171145e454dac850a61ad189bca4ccc250b49b1b2ac6caba4310a4c42d318d9195a4656d1c2d518d94c2d870b61cad8734a223688bd24236930b4aa19498c5474a256a5295a868664acc⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h7 : BetaIrreducible18Modes.m3106.check models[3]! input7=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input8 : Chunk := ⟨10,
      wordBlock 18 60 0x8899a2c64910b4a41d306acca8b445792035521ce121e86d7223608ad864033902ae42a89122094a9254649b1129e88a81a2a468ca3432d31171146d6528324b6894234509d14d4c852a62c1a92d3095ad25c48a6362ae8cc42d318d9181a4656d1c2a499d9281b4b591463651d261c2d888d222368a86e42364a5614c2a92a2e4c2a908d24c2c ++
      wordBlock 18 6 0x89074999326e4cca8948d9a142d⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h8 : BetaIrreducible18Modes.m3106.check models[3]! input8=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input9 : Chunk := ⟨14,
      wordBlock 18 60 0x656b59b5b66e4dab5b716b6a676b02b6c48db12a6c67645b599a1c66d71ada5726aaa51dab6951a19509d14d4c66865a81a709d1ca7472d329429a52a696d1ab46aada2b09d1181b4656d1c2d499d92c644b5914631519d991ad666499993681cda0766a98daba3701da911ba44769d12a7456a076a83daa11bb01dac0f5b13354c2a4a0694c2c ++
      wordBlock 18 3 0x1236649d992a63⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h9 : BetaIrreducible18Modes.m3106.check models[3]! input9=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input10 : Chunk := ⟨15,
      wordBlock 18 60 0x6656da95b716b6a276a8bdac0ad45b59171651b29483352d2d9b5c66e51a1a5716a1c888722a294a8a54629716a9182a4f0ab696c270b12a2c5a8b19c926624a1c9291a508d14274536b1a8726a469ca74a99caa6f2ab46accacb36b1181b498d9281b642b5a0766ae91c075701da9d12a81cea076a847ac075b01d91c2c519caac65530b1ca8c ++
      wordBlock 18 8 0x696811a1b473491dad48d992a634a99195ad⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h10 : BetaIrreducible18Modes.m3106.check models[3]! input10=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input11 : Chunk := ⟨16,
      wordBlock 18 60 0x716b6c0ad45b592c1d66e519d94689c1a3a06a1c1a9586ad85c5a8721c1c88872d2e90aea64429caca76b2a270a9182a465a91d6a518a9466a918ab696c48845b451711468654dac668659b59729d1cdaca50a694a9a5c451c2d498d92c64518c5463651d2590ab646b5aba4701d6911ba83daa11bb01d6c0f6b1326c4cd465612c6572a2eac65 ++
      wordBlock 18 6 0xb1a254a744ad8d915b656b5995b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h11 : BetaIrreducible18Modes.m3106.check models[3]! input11=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input12 : Chunk := ⟨17,
      wordBlock 18 60 0xb09dac48db12b51cd44a8659b5c66e519d94680d5c870726aa9518a5c5a9918a9182a518b09c2c672b1b29162945b451a1946d6526624a1c94d4c536b195a9668659b596a1c9a91a6a569cb4c736b294a9a56a6a672ab46aada2b36b11c2d498d92d64518d94749530b590ad681d9c076702ba9cd5b01dac0f5b13352631519c9aba1a4479295a ++
      wordBlock 18 6 0xa4ab9c470709da9cada89dac0ad⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h12 : BetaIrreducible18Modes.m3106.check models[3]! input12=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input13 : Chunk := ⟨18,
      wordBlock 18 60 0x716b6a2f645b5946ca520cd4870521c94b4b6a561ab596ad85ada5700cdc870721c9c888726a9cb4ba5c5aa460b0bc2c4a8b19caccca45c451b594998994a966c659b596a06a9519a99caad1a46069181b470a91c2d4a06d467651d254c2d646b59993681d9aba3701d9c1ada446e911da744a9d15a81daa0f6a846ec076530a9ca8bb13212632 ++
      wordBlock 18 3 0x11a1b4a86d95ad⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h13 : BetaIrreducible18Modes.m3106.check models[3]! input13=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input14 : Chunk := ⟨19,
      wordBlock 18 60 0xa99dac4a9b19d9115e4735146ca640b99b946a561c888722ae902ea52a29910a9462a519b1222c4a8b36a916d145c451b5949bc92d5a509d194a9656a59b596a569ada2709d1ca74736b295a9a5b469711a9bcaada24606d195a4656d26364a06d2c644b591463666649a073681d9aa636ae92911ba81cea11b51d29aba1701cdca8b4b5894c2c ++
      wordBlock 18 6 0x4abc51a1b4a98d995ba634aa01e⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h14 : BetaIrreducible18Modes.m3106.check models[3]! input14=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input15 : Chunk := ⟨20,
      wordBlock 18 60 0xa5c4ac0ad473511d5c49bc546ca521c19b9468e81a870721c1c9a8a52a2a460a91c2a475a9476c1abb1222ccca45b451b5949d892832509d14d4c536b195a966d659b916a069a95a729d1cb4c736b295a9a5b46a6f2ab46ac2f446069181b470a91c2d530b590ad646ad91ad6664daba3a446e911da744aa11b4b1954c2a6ae86ac65498c9ca8c ++
      wordBlock 18 1 0x11a1b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h15 : BetaIrreducible18Modes.m3106.check models[3]! input15=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input16 : Chunk := ⟨21,
      wordBlock 18 60 0x45c5918d051b299b94676b1a3a06a561ab61716a1c8707222e9716a64629d94a8bc2a460a93c2a518b16a2c672b3329171146d652662509d14dac652a59b596a1c9a91a729d294a9a5466a672ab46accacb36b1195b499d9295b519d990ab646b5a0766ae91c075701d9c0ada446ea076a846ea11eb01d6c076465612c65519caac65499c9ca8c ++
      wordBlock 18 9 0x14a744734995ad6656da95b716b6a2f6b16b516d6⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h16 : BetaIrreducible18Modes.m3106.check models[3]! input16=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input17 : Chunk := ⟨22,
      wordBlock 18 60 0x440b91910473512a1951b294d4a640799b5c680d5a9186a561c4a872221c8ab726a9cb4ba42ba94a8a5b5a9910a6462a01da9462a519b1222cdaa45b451a1946d6526f249d894d4c656a59b5966e45ada272d31cdaca52a695a9a5c46a6f2b0bd2cdac4656d1c2d498d92d64518d94c2d66649aba4a446e9cd5a846ec0f5b03dac4cd51d29ca8b ++
      wordBlock 18 13 0x2c6895333120366656d9b1b680d9a15b6ad8e9cadb02b6c4a9b12b6ccad⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h17 : BetaIrreducible18Modes.m3106.check models[3]! input17=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input18 : Chunk := ⟨23,
      wordBlock 18 60 0x4a86d9b1b716b6971245c591cd449bc54870644799b946b695c033709c1c870721ca9518a5c5aa518a9476c270b11c116d149d892c1a52d3195a966d659b916a469a95a72d31cdaca56a696d1a99caad1aab68acdac46069181b470b5281b519d94c2d646b599926664daba36ae92911ba44769d12a7456a11ba847ac076530a9aba1498c92c62⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h18 : BetaIrreducible18Modes.m3106.check models[3]! input18=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input19 : Chunk := ⟨24,
      wordBlock 18 60 0xb12a6c676458b91a1c520c94873640799a1c6a561ab616b695c9aa72d2e9c2ca9462a519a9476ada5b02aec488b12a2cc2a45c451b594a0c92c1a4b689423466d65a81a709d1ca7472d329711aa46ac274b30b1181a4606d1c2d498d9467651d2599926664da073681d9aa636ae8dc076706b5ca89a446e911da744aa11b518c94c2aa84754c2c ++
      wordBlock 18 8 0x4686d26664a98d2a64656b5c4a9a89daa676⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h19 : BetaIrreducible18Modes.m3106.check models[3]! input19=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input20 : Chunk := ⟨25,
      wordBlock 18 60 0xb02b6c48db19d91cd451b299a1c66e51a27068e81c033721cdc9a8726aa94a8a72b2a460b09c2c4a8b16a2cdaa45b451b5949bc92d5a508d14274656a59b596a569cb4ca5b46a6f2ab68ac274b36b1181b46569195b498d9281b642b591ad66649a073681d9aa636a991c076a734aa073a81daac64b01d6c0764b195474a6ae86ac654b5894c2c ++
      wordBlock 18 9 0x12af14686d2a636656e90ada46b698d2a89daa676⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h20 : BetaIrreducible18Modes.m3106.check models[3]! input20=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input21 : Chunk := ⟨26,
      wordBlock 18 60 0x66e4dc5adb02b6c0aeb122516d6656a19b9468e81a870716a1c9a8726a9c9aba9182a470a9476ada5b1222c5a84686528324b6894274536b19a196a469c274729d294a9a5b46ada2b32b2cdac46069181b470b52c64518c54636530b591ab646b599926664daba36ae91c0aea446e911da73569d12a846ec075b03d926314b1954c2aab1952632 ++
      wordBlock 18 5 0x2c689696811a1b488d995ad⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h21 : BetaIrreducible18Modes.m3106.check models[3]! input21=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input22 : Chunk := ⟨27,
      wordBlock 18 60 0xb1236c4adb33351716468712c1d51b294833645799a1c66d71aa19700cdc870721cdcb4ba54629716a6462a460a9462a918b0bc2c672b1b2916d1468652872508d14d4c6a1c9cb4ca52a696d1a99caa6f2b30b1195b470b526764a06d2c64518c54636530b590ad681cda0766a991c076702b5c0aea744aa076a83dac076b03d6c4c9498c54c2c ++
      wordBlock 18 10 0x69181c47048d99981b6656da2766a56e9cada89dac0ad⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h22 : BetaIrreducible18Modes.m3106.check models[3]! input22=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input23 : Chunk := ⟨42,
      wordBlock 18 60 0x8ad8e40f590aba4af1a40ae902da70aa9c2d05b5849ab84aba1b5c883d64b4ba5b5aa01db30a814a90a4682da2109d21ad18b68a422c92d329429a52a696d1aa46aad1ab09d2cc2c056b4195b06648199308bd823640a56c42f61132444cd116b61cad888da22f6908da4a8992b264cada44769cd5a81cea076a846eac64b01dac0f5b13361a1c ++
      wordBlock 18 11 0x292ae06e4c251d0abc41ad193532a81a0646c22740ae8e2364⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h23 : BetaIrreducible18Modes.m3106.check models[3]! input23=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input24 : Chunk := ⟨43,
      wordBlock 18 60 0x968049a884aa212d085b5a1b5c8b69646f292d2e4ccaa435a9716a63429c2ca7652a475b00aec4a8b332826f20a3c8291a12d3242ac93232a672ab46ac274b30b2ccacb36b015ad06348195b08bd823a40a56c45ad8686e1cad8734a223488bda2a1b908da42f6932b69cd2a744aa073a83daa11eb01d6c076056a018d01132222f0ab196c4c8 ++
      wordBlock 18 7 0x1b94883da23668ad8e40ad903d816d6⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h24 : BetaIrreducible18Modes.m3106.check models[3]! input24=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input25 : Chunk := ⟨44,
      wordBlock 18 60 0xa46e2b63a40b6a01eb00bacc2db333424f1096802918126a210ae848ba12ac85b5a236088e8226f18ad8640ab90aa2901ea40ba90d6a7652a01da9196a470a9bc41b59109d21b59932329429a5c46ccac056b4195b08bd823a40a56c42f61133445ad888da4236932b6911ba846eac64b03dac4c9b133415a8065621cac92a2eac65868664a8c ++
      wordBlock 18 7 0x1b94aa1c2c87006b441b190644c191b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h25 : BetaIrreducible18Modes.m3106.check models[3]! input25=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input26 : Chunk := ⟨45,
      wordBlock 18 60 0xb30b42ba111d2848f284aba1ad486d721d94880d620f58ad662b618ae86902ea6342a01daa462ccca05e44291a10eb04acc12d321ad186d6626f28b18a2d628b68a4af4936b29429a52a6a6f2ab46accccb36b0195a08bd844c9113344549872b6223688bd2423692a264cada7356a076a847ac076b03dac4cd0634042f08735015a910bd2ac62 ++
      wordBlock 18 10 0x6e52c8ca12bd2a8f288d9240ad90aba98d2a70b6c4ad⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h26 : BetaIrreducible18Modes.m3106.check models[3]! input26=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input27 : Chunk := ⟨46,
      wordBlock 18 60 0xb00d6c42db30b416d6064604daa84aa223608ad862da5900ae40ab90aa246f2a5c5a98d0ab696c02bb06aec4a8b30aacccab36a814a906d6428f20a4682da2852a61b59898ca94a9a54669711a9bcaad1a056b4195b06648199310bd84549116b61a1b8734a22f68a86e42f692a26911da81daa11bb01d822f00a56042f088bc242f092a2eac62 ++
      wordBlock 18 15 0x1b1106e4e981b0ac641b190646c2ba3883da26f68ad8e46f6a40b696d2a70b6a033⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h27 : BetaIrreducible18Modes.m3106.check models[3]! input27=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input28 : Chunk := ⟨47,
      wordBlock 18 60 0xa4602ba111d2848f2126a84b4b136aa12a886b521b5c88d8226f18ad662ba1902ae42a8936aa902ea52a29c2ca93c6a918b00aec4a8b1b2accca052a417910a3c84acc136b214a985b461ad186d6626f28b58a2da2908b29519a5c46a6f2b30b2ccccb36b0195a0656e2236908daa073a81daa11bb01d84548873524a8ba735015a910bd24acc ++
      wordBlock 18 11 0x2b1b06e52c8f206c66a8f20644c227688d9a2b63a89d826f1⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h28 : BetaIrreducible18Modes.m3106.check models[3]! input28=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input29 : Chunk := ⟨48,
      wordBlock 18 60 0xa63482ba111d2a12a886d7223a08ad662b618b6964ccaa8076a460a91c2a475a93c6c033b06aec470b1b2acc2ab3328155905e4428f20a46843ac12b304b4c85b461ad186d662d6290ab24c8ca5b46c274b32b2cccc0664c23641132445ad8686e1cad8734a2a1b932b6911ba44769cd2a744a9d15b132415a8930aaac65056a4295a10bd24a8c ++
      wordBlock 18 6 0xa606c251daa3ca10ad902b6902d⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h29 : BetaIrreducible18Modes.m3106.check models[3]! input29=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

theorem span4564 : BetaIrreducible18Modes.m4564.Ranked models[3]! BetaPrefixes.p33 9 12 :=
  ((ModeRow.Ranked.leaf (j:=9) (ids:=BetaPrefixes.p33) input0 (by decide +kernel) h0).append ((ModeRow.Ranked.leaf (j:=10) (ids:=BetaPrefixes.p33) input1 (by decide +kernel) h1).append (ModeRow.Ranked.leaf (j:=11) (ids:=BetaPrefixes.p33) input2 (by decide +kernel) h2)))

theorem span3106 : BetaIrreducible18Modes.m3106.Ranked models[3]! BetaPrefixes.p331 0 27 :=
  (((((ModeRow.Ranked.leaf (j:=0) (ids:=BetaPrefixes.p331) input3 (by decide +kernel) h3).append ((ModeRow.Ranked.leaf (j:=1) (ids:=BetaPrefixes.p331) input4 (by decide +kernel) h4).append (ModeRow.Ranked.leaf (j:=2) (ids:=BetaPrefixes.p331) input5 (by decide +kernel) h5))).append ((ModeRow.Ranked.leaf (j:=3) (ids:=BetaPrefixes.p331) input6 (by decide +kernel) h6).append ((ModeRow.Ranked.leaf (j:=4) (ids:=BetaPrefixes.p331) input7 (by decide +kernel) h7).append (ModeRow.Ranked.leaf (j:=5) (ids:=BetaPrefixes.p331) input8 (by decide +kernel) h8)))).append (((ModeRow.Ranked.leaf (j:=6) (ids:=BetaPrefixes.p331) input9 (by decide +kernel) h9).append ((ModeRow.Ranked.leaf (j:=7) (ids:=BetaPrefixes.p331) input10 (by decide +kernel) h10).append (ModeRow.Ranked.leaf (j:=8) (ids:=BetaPrefixes.p331) input11 (by decide +kernel) h11))).append (((ModeRow.Ranked.leaf (j:=9) (ids:=BetaPrefixes.p331) input12 (by decide +kernel) h12).append (ModeRow.Ranked.leaf (j:=10) (ids:=BetaPrefixes.p331) input13 (by decide +kernel) h13)).append ((ModeRow.Ranked.leaf (j:=11) (ids:=BetaPrefixes.p331) input14 (by decide +kernel) h14).append (ModeRow.Ranked.leaf (j:=12) (ids:=BetaPrefixes.p331) input15 (by decide +kernel) h15))))).append ((((ModeRow.Ranked.leaf (j:=13) (ids:=BetaPrefixes.p331) input16 (by decide +kernel) h16).append ((ModeRow.Ranked.leaf (j:=14) (ids:=BetaPrefixes.p331) input17 (by decide +kernel) h17).append (ModeRow.Ranked.leaf (j:=15) (ids:=BetaPrefixes.p331) input18 (by decide +kernel) h18))).append (((ModeRow.Ranked.leaf (j:=16) (ids:=BetaPrefixes.p331) input19 (by decide +kernel) h19).append (ModeRow.Ranked.leaf (j:=17) (ids:=BetaPrefixes.p331) input20 (by decide +kernel) h20)).append ((ModeRow.Ranked.leaf (j:=18) (ids:=BetaPrefixes.p331) input21 (by decide +kernel) h21).append (ModeRow.Ranked.leaf (j:=19) (ids:=BetaPrefixes.p331) input22 (by decide +kernel) h22)))).append (((ModeRow.Ranked.leaf (j:=20) (ids:=BetaPrefixes.p331) input23 (by decide +kernel) h23).append ((ModeRow.Ranked.leaf (j:=21) (ids:=BetaPrefixes.p331) input24 (by decide +kernel) h24).append (ModeRow.Ranked.leaf (j:=22) (ids:=BetaPrefixes.p331) input25 (by decide +kernel) h25))).append (((ModeRow.Ranked.leaf (j:=23) (ids:=BetaPrefixes.p331) input26 (by decide +kernel) h26).append (ModeRow.Ranked.leaf (j:=24) (ids:=BetaPrefixes.p331) input27 (by decide +kernel) h27)).append ((ModeRow.Ranked.leaf (j:=25) (ids:=BetaPrefixes.p331) input28 (by decide +kernel) h28).append (ModeRow.Ranked.leaf (j:=26) (ids:=BetaPrefixes.p331) input29 (by decide +kernel) h29))))))


end Seven.GateBits.BetaIrreducible18Rows35
