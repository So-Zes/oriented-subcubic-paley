module

public import Draft.Core.GateRowsData.Suffix21212
public import Draft.Core.GateRowsData.Suffix32111
public import Draft.Core.GateRankedSpan
public import Draft.Core.GateRowsData.BetaIrreducible17Modes
public import Draft.Core.GateRowsData.BetaPrefixLists

@[expose] public section

/-! # Scalar-representative centre-word blocks -/

namespace Seven.GateBits.BetaIrreducible17Rows9

def input0 : Chunk := ⟨21,
      wordBlock 18 60 0x6de49b8436e98dbba3741d5d68975e45e792aeb26d0f5b5416da64b6b26db1bb7356dd15b847aea64bab333d12cf58b5d64d8a1b668ed9d3b6caddb591b4a96ee91d24475205dd9478911e485ac91ab266ae40ad440b734ae244b9102e6caba40b3481ce40b3b61d52075903d644f6749da469e68eae98f5d1575215e246ae40ee246ce40f5485 ++
      wordBlock 18 50 0x74a1ae843cd415e8437b6b1edadad416b6f2adbdb5286d6d675b5b7aa32ec64d5c47674a6ca01b3a46d101b4856f695d24074919d27079222b300ae402d246b4c02d6d6b6442d912b8c02e840ba40ee918cd2033485cd2a33880ce4035500d62036500da2036900da40f6b4bdad65b676⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h0 : BetaIrreducible17Modes.m4780.check models[3]! input0=true := by
  apply ModeRow.check_shared (columns := Suffix21212.fits)
  all_goals decide +kernel

def input1 : Chunk := ⟨22,
      wordBlock 18 60 0xd94036880da4636b590c3d861ad9735662869a06a68d2cc2af611ed8a1b6306d9d3b6caddb59035ad0ed843daa15b4459921765064c919b28695b1ad32302e8ca0234818f2b65033948da52809520656d198076628099b2b3481ce40b3b61d52075903d846f6902dad3031ab143d75d150ed8c5d9519b3a388095216588099b3b3903ced8f5485 ++
      wordBlock 18 60 0xd5d3861ab96a3264c8cd41436f216d645b5c1b6b236368db4636f18dbcb5306d6d675b5c0ee8c5cd519d3a30339523658d099b5a6883cf2b0695a8eb265a1b96b265cd49aa326c2d9b34b3366cdc4b3749d4d935711d8a103ba40f69457921ad2e34858d2a234ad95b5a56f295bda6488cd2033485cd2a33500ce2033900d54035910d92036488 ++
      wordBlock 18 1 0x23632⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h1 : BetaIrreducible17Modes.m4780.check models[3]! input1=true := by
  apply ModeRow.check_shared (columns := Suffix21212.fits)
  all_goals decide +kernel

def input2 : Chunk := ⟨24,
      wordBlock 18 60 0xd9a3b674edb2b76d12db590b5002d6b4b9022ee90bda2340ccd5003644cdd9439400e9023a46932464e1013b614f0b53c64540cd5244549d158405891168405ad316b5ccc2b73280ccc033364cd20734a9ce40b3b61d4a035481d8a03648ddad30e306551175d152e40cd035348d8d30037654e3004c0ad34404ed8d5035551016440ce40f3b63 ++
      wordBlock 18 52 0x56867511e36864b03554079515b56d675716d6d64d01d34c18e02e4c0cd501d580b8d50135e4536764f5896c64d456f6284d9d28bda536448dd923a40ce918541d96b4bcd21734a8cd4035500d64436900da40f6b49dad2cb2362ee8cd50538e9134294e10d5549590b5674ecc2af5d64d847b6286⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h2 : BetaIrreducible17Modes.m4780.check models[3]! input2=true := by
  apply ModeRow.check_shared (columns := Suffix21212.fits)
  all_goals decide +kernel

def input3 : Chunk := ⟨0,
      wordBlock 18 60 0x4644919134664d236449d394035840ae201e8899a2c649123644c993354902e25b58c1ab31e491d64480752da55210e102e8ab264b4b2a068a91a32d3116d14b6894234509d21429852a616d18b68a4b4c256b497922ac6cc429316b5195b499d9295b519da1cad88bda2a1b90bda4ac926870aa19498c54632870b24c2a2686526324a06a4c2c ++
      wordBlock 18 7 0xc99344d9a24cd266489ba331234ca89⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h3 : BetaIrreducible17Modes.m3322.check models[3]! input3=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input4 : Chunk := ⟨1,
      wordBlock 18 60 0x49d3a226688d9a2b648b5922da4264409ba4300ccc48831320c71232d2d115e45b591716464411990476b14073521094b4b8407a22608b6964033913224cd229bc8a91a32a31291a508d1427452d3226f28b18895ad25c489a1b2a86caa1c4656d26364a56d4636872b61cd2888da2a1c90bda4cad256a09716268712c65870b2423492a324c2c ++
      wordBlock 18 20 0x911151b638698e1b6329214a48829235491284982126686e91290289b28a01e3123518d246449191a485792364⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h4 : BetaIrreducible17Modes.m3322.check models[3]! input4=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input5 : Chunk := ⟨3,
      wordBlock 18 60 0x8807a2266903d6448d26e90a01d31320c792440b91716463411910473511d6449d254270840ba12868807620f58898244c893348a6f232b31163145e454dac850a614a985b462c628b688942d298d8c429310b4c636498d92d64518d94676872b62236908da4c2d25c58aa192ae85263151d2a1cd48a86495a925e45295a4b1892d6290bd24acc ++
      wordBlock 18 9 0x948529235491026648a11e31234ca89464494035⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h5 : BetaIrreducible17Modes.m3322.check models[3]! input5=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input6 : Chunk := ⟨7,
      wordBlock 18 60 0x476b54075842ae22668a9922da4266409ba4296a0c48831320c71232a2d16d645c5918d046441236049d2548425256212f085b5a226088e822a898b69644c89334894a929bc8a91a32a30cdac45c451b594a4694274536b214a986d662c62909d095ad26c6cc5ad4656d295b51d2622f690bda4cad25c58ab19519ca1cac92a2c9b1992a324cac ++
      wordBlock 18 25 0x988348c1a444529220a48d2aa2549105244e12608499a1c6425204a6ca336511b614a4094d9486d8626ca90910a11e31c58cb49463491d12⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h6 : BetaIrreducible17Modes.m3322.check models[3]! input6=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input7 : Chunk := ⟨8,
      wordBlock 18 60 0x26648ca894644d40358807a40f59132494a826e90a91831220c79232a2d1d64480752749840ba10ae876b220f58ad86448893348a6f22b688cacc45c45179149bc94b4c850a614a985b464dac26c6ca636310b4c5a9318c4c63646569195b498d94636870b61cad8734a1cd592b264c2d2ae8526314a561474a8735095a94a5692d6290bd24acc ++
      wordBlock 18 7 0x988329220a48d5244224c989334a6ca⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h7 : BetaIrreducible17Modes.m3322.check models[3]! input7=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input8 : Chunk := ⟨10,
      wordBlock 18 60 0x31520c79232a2d191047591201d48d8127494b69540335210e201d88d822da5900ce4488252a4a81a2a468ada232d31171146d652da2508d1427452d3214a986d662da292d3095ad25c489b1b298d8ab1b310b4c5ad470a91c2d498d926764a56d2c644b5921c2d888da2a1c908d89a1c2ac64c6324a5614632870b24c2a26c652632908d24c2c ++
      wordBlock 18 19 0xaa8932441499384918948146d849ba332a25102b4644d19924664e102b8899a2c64240b89910306acc488⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h8 : BetaIrreducible17Modes.m3322.check models[3]! input8=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input9 : Chunk := ⟨14,
      wordBlock 18 60 0x6ad71c48d716b69913a807ac489b1236cd15468712a19669919b5c6aa25ada57264a90aea5b5a9c64a9336a505b06aecd1245b451a19509d194a96a069cb4ca52a696d1aa46aada2b09d1181b499d9295b4b1914636646ad91ad666499993681cdc076702b5c0aea446e911da744aa073a81daa11bb01dac0f5b13251c2c518c94c2a498c9281a ++
      wordBlock 18 11 0x2a68e49b394cd5a9225199349d394035656b59b5b68999ab5b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h9 : BetaIrreducible17Modes.m3322.check models[3]! input9=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input10 : Chunk := ⟨15,
      wordBlock 18 60 0x68079aa1b6ad6dab5c716b69712a76b6c4ad45b59171646341191051b29901e6457995a866d719ba4700cdc5a872201c99072d2e94a8a540295a8a5c5a9c64a76b2a4c8ab696c02bb19cac6cab1bcacd124a4694b4c536b1a91a72d32a672b09d1181b498d990ad6ae91c075a847ac075b01d91c2c4b195467266642ac654b1894c2c72a32ac62 ++
      wordBlock 18 11 0x11a6365115a445a9221cd944686d226449d392a63656b59a63⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h10 : BetaIrreducible17Modes.m3322.check models[3]! input10=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input11 : Chunk := ⟨16,
      wordBlock 18 60 0x4ad854b4b66e919dac680d5a2606a561aa896ad85c5a872101c99072d2e90aea52a295a8a5b5a9910a7192a270a9326a4cda9402a501aa462c0ab45b451711468654274652a59b59709d1cdaca50a694a9b09d2cdac4656d1c2d4a56d2c64518c54636530b590ab646b5c075a446ea0f6ab192c075b03dac4cd4a5612c6566641a07572a2eac65 ++
      wordBlock 18 21 0x126ce53355a488a8e82a488a9226a48d73652cd9466d6dab63716b5cb49a807ac489b12a6c501b30b516d6471912260⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h11 : BetaIrreducible17Modes.m3322.check models[3]! input11=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input12 : Chunk := ⟨17,
      wordBlock 18 60 0x464411cd4476b1201d4a8659b5c66e919d946a865ab5972101c992a54029716a64429918a89c2a4c8a9326a4cda9402a918b09c2c672b344916d1468654b4c652a59a1966d659ba16a109a91a6a569cb4ca50a694a9a56a6a672b36b11c2d518d94c2d681d9aba4701d9c0aea73569d12a847ac0f5519c9474a642ba9cd44a5692c624b58aac62 ++
      wordBlock 18 11 0x29306a92254cd4500d5c03571236c0aeb09dac48db12b51716⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h12 : BetaIrreducible17Modes.m3322.check models[3]! input12=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input13 : Chunk := ⟨18,
      wordBlock 18 60 0x45b591716463412da5509c14b4b6a561aa896ac65ab596ad85ada5709c1c48872649c99372d2e9716a80d6a4c8a9416c0abb06aec488b12a2c672b34491711652a59b1966d65a81a6a109a91aa52a69711a99caa6f24606d1c2a470b52676519d94749530b591ab646b599926664dc076706b69cd2a84794632530a9c0abb1321281a4b18aac62 ++
      wordBlock 18 13 0x126ce715229260a92251a1b4a86d403566d6dc5ada5b4a9913b09dacd15⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h13 : BetaIrreducible17Modes.m3322.check models[3]! input13=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input14 : Chunk := ⟨19,
      wordBlock 18 60 0x440b91910476b12b6151b29901e645799b5c66e91a9186ac65ab5971221c99272d2dcdaaa407a902ea54029910a64629c64a9326a500b02aec48845b45171146d6526f2508d1427452d3195a966d65a95a6b689c27472d3294a9a56a696d1a9bcaada2b09d2cc2cb36b126364a06d9992681cea073a81d91c2c51d29c0ab72a2ec0734b5894c2c ++
      wordBlock 18 15 0x126c9a9222a48949b294cd47365146f168079a15e68999ab1ba42aea01ea899ac489⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h14 : BetaIrreducible17Modes.m3322.check models[3]! input14=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input15 : Chunk := ⟨20,
      wordBlock 18 60 0xa46ae94ada5c4a9913473511d64652a19a6466d71a11d68e81c5a872201c9927264e94a8a9102c1abb1222c4a8b344916d145e451b59509d14b4c656a59b596a469a95a72d3295a9a5b46a6f2ab68ac2f4b32b1181a4606d1c2d4a06d2d64530b590ad646ad99926ae8dc075a446e9cd24b19546326ae869cd4a81d6a11dab19526324a069ca8c ++
      wordBlock 18 8 0xa9222a4a8b1c4926ca53352a6ca4686d46f1⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h15 : BetaIrreducible17Modes.m3322.check models[3]! input15=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input16 : Chunk := ⟨21,
      wordBlock 18 60 0x45b5918d0471912b5951b299ba468e81a9586aa25ab6172641cb4ba56a29716a71929daca9406ada5b02aec672b1bcacd1245c45291a509d14dac652a59b1966d65a8426a469c274736b294a9a5c46a6f2b09d2cdac519d94749642ad90ad646b5c075701d9c0ada846ea11eb01d6c0f64b195467266641ca8ba447aa075b132126724b18aac62 ++
      wordBlock 18 8 0xa9225cd94489919b5b6aa2dc5ad72d251676⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h16 : BetaIrreducible17Modes.m3322.check models[3]! input16=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input17 : Chunk := ⟨22,
      wordBlock 18 60 0x476b1201d480d52a194ad8546ca66d719ba4676b1a0356a201a9186a561ab196ad65c99272d2dcdaaa42ba9500a5b5a9910a76b2a01da9326a501b02aec4a8b36a916d145c451b5949bc94b4c536b194a966d659ba16a569ada272d3294a9a56a6ada2b0bd2cdac4656d1c2d518d94c2d642ad999272a26911ba846ec0f551d29ca8b4a5692d62 ++
      wordBlock 18 16 0xa9222a48949b294cd4500d5991366c6da01e6ac6dc035a807ac489b1236c4a9464411cd4⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h17 : BetaIrreducible17Modes.m3322.check models[3]! input17=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input18 : Chunk := ⟨23,
      wordBlock 18 60 0x45c591910473511d64476b126f149d25911e664419b5c66e91ab596b695c27072101c9927264e96d6a5c5a9910a89c2a505ab696c1abb09c2c500b19cacd1245b451b5952d3195a96a469a95a72d3295a9a99cac2f4470b52676519d991ab646b599936ae8e911ba744aa11ba847ac076518c946726ae869cd4b1321281a4a5692c624b58aac62 ++
      wordBlock 18 11 0x126c9724411b61533512a1b500d546f1700d69712a89dac276⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h18 : BetaIrreducible17Modes.m3322.check models[3]! input18=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input19 : Chunk := ⟨24,
      wordBlock 18 60 0xa899ac035b1226c501b34551a1c475912da552d2d901e668719b5c6a561aa896ad65ab6171221c99272d2e9c64ab696c0abb06aec488b3449171146d652da2508d14274652a59b596a069cb4ca52a69501ab68ac274b30b1181b470a91c2d498d92c64519d991ab646b599926664daa63701d9c1ada4476a073a81d94632a8476c0734a0694c2c ++
      wordBlock 18 12 0x4698d1264a9222a4894686d2a63500d5a266716b6902ba42aea01e⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h19 : BetaIrreducible17Modes.m3322.check models[3]! input19=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input20 : Chunk := ⟨25,
      wordBlock 18 60 0xa72b6a01eb12b51dac49d2546f2652a19a6466d719ba468e81c5a87210dc8807264a902ea510294a8a56a29cacab696c4a8b16a116d145e451b5952d3195a96a569ada272d32a6f2ab68ac274b3352cdac4606d26364a06d91ad681cda0766a991c075701d9c0ada81cea076b01d6c076470b12c6551d2999906ae869cd4ab1952d62530b1ca8c ++
      wordBlock 18 7 0x2a488a923526ca53351102b51bc694ad⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h20 : BetaIrreducible17Modes.m3322.check models[3]! input20=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input21 : Chunk := ⟨26,
      wordBlock 18 60 0x4719195a866e91a3a06a101aa89716a1c84072641c9927264e90aea56a296d6a72b29daca9102a4cdb00aec488b12a2cd1245b451a194b6894274536b194a966865a81a6a469c274a52a6ada2b36b1181a4606d1c2a4b1914631518d94c2d646ad91ad6664daa646ae8dc0aea446e911db01d6c4c9b13352c65518c990ae681d6a075a8475281a ++
      wordBlock 18 17 0x126ce53355944569115a5a8a9222a489656b5c5ada644ea01ea8bdac0aeb1226c4a945b591990⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h21 : BetaIrreducible17Modes.m3322.check models[3]! input21=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input22 : Chunk := ⟨27,
      wordBlock 18 60 0x700d6c0aeb1236c4ad45c59191047591201d4a865915e668719a6466d71a035700cdc84372d2e9500a5c5a98d0a7192a4c8a9326a500b1402c672b344916d14a4694b4c66865a8426a469cb4ca50a694a9a5b46a672a9bcaa91a4606d1c2d499d9281b518c54636530b590ad681cdc0ad72a269cd2a7356a11eb03d6c0f6b13351c2c4b1894c2c ++
      wordBlock 18 13 0x14cd55344aa48949d394035640ad98426698d9b5b68079a2666ad6dab5c⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h22 : BetaIrreducible17Modes.m3322.check models[3]! input22=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input23 : Chunk := ⟨42,
      wordBlock 18 60 0xa80781366093244993842ba128686d7220f592d2e901ea40ba96d6a70b29c64a9336a505ab696c02bb30aacd12052a416d10a4682da2109d04b4c852a616d1898ca2da292d3294a9a5b46a91ab09d015ad0656c19920664c22f608d9023660a56c44c91133445ad8735642f692a26911ba81cea11bab192c076b03d6c4c9b13361c2c8a8664234 ++
      wordBlock 18 11 0x21b6389b38250586d92c24406468191b88d9a2b5c903d6902b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h23 : BetaIrreducible17Modes.m3322.check models[3]! input23=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input24 : Chunk := ⟨43,
      wordBlock 18 60 0x4e9016d60932029180b69448d212d2e1280852a216d686d7223a08b1962da5900ce4b4b9334a902ea52a296d6a64429c2ca7192c02bb1402c6f2b334826f20a4684b4c8b18aa672aa46ac274b30b2ccac056b423660a56c42f6116b61cad8734a22368a87242f6932b6a073a83daa11eb01d6c076056a018d01132045a888bc24a8c932b2ac62 ++
      wordBlock 18 16 0x86d8c1ba4092361b640a4082ba4840ae10ad88d9a2b638ad922d64902b6902ba5b4aa01e⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h24 : BetaIrreducible17Modes.m3322.check models[3]! input24=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input25 : Chunk := ⟨44,
      wordBlock 18 60 0x11bc610aba70b6a01e05b5824cd0a4604b4b842ba128685b5a20f588d8223a08ad662da5902ae4280a407a902ea42ba96d6a71929daca8982a4cdaa46014a906d644274136b216d186d669429a52a696d1b09d015ad0656c23a40a56c44c9113344549116b64c2dab192c075b03dac4c9b133415a8066402958115221cac8a8664a8bab1964a8c ++
      wordBlock 18 8 0x6e904913a6102c84006c661b610646c2ba4⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h25 : BetaIrreducible17Modes.m3322.check models[3]! input25=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input26 : Chunk := ⟨45,
      wordBlock 18 60 0xb123416d60952429180ae8442701264a10ae86d721dac883d62b619334a96d6a5c5a98d0a8076a4c8a9336a500b09c2c500b19cacdaa05e44291a12b304b4c85b461b598b58a2da2936b29429a52a696d1b335018d208bd844c9113362236908da4a89932b6a076a847ac076b03d6c4c9063421cd48a8669cd4a83d415a90a56842f490bd2ac62 ++
      wordBlock 18 8 0x6e90491ab210ac8d086d8640ad903d69c2d⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h26 : BetaIrreducible17Modes.m3322.check models[3]! input26=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input27 : Chunk := ⟨46,
      wordBlock 18 60 0xb00d4136005b5829180ad842da5109c049921264e128085b5a201d88d822a898b69640ab9334a96d6a5c5aa01da80d6ada5b00aec033b02aec488b30aaccd2b344acdaa052a41b5909bc82da2852a61b598b18a94a9a9bc815ad0656c19920664c42f6116b61c2a90bda4a89a846ea11e0a56042f011320454888bc242f092a2e4c2ab1322ac62 ++
      wordBlock 18 17 0x1246049982b19a491a926606c64290286d86a6ca0646e10ab8ad8e902ba5b4a9913a70aa9c2d⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h27 : BetaIrreducible17Modes.m3322.check models[3]! input27=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input28 : Chunk := ⟨47,
      wordBlock 18 60 0xa8078136604e9026f10a4602ba1126484b4b136aa102e84a0214a886d7223608ad662ba1902ae4cd2936aa901ea70b29daca9326a918b00aec0abb334816d109bc82da2109d04acc12d3214a986d6626f28b68a94a9a540696d1a9bcacc2cb3352cdac06348195a08d9a223688bd2a073a81daac640a5621cd492a2ec073056a442f4908d24acc ++
      wordBlock 18 10 0x9b24490386d8419130646c291b842ae2b63a40ae90ab⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h28 : BetaIrreducible17Modes.m3322.check models[3]! input28=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input29 : Chunk := ⟨48,
      wordBlock 18 60 0x902b6902ba70b69c65052a02ba10b694499384a0214a886d72226088a022b618b69642809334a94a8a72b2a4c9b00aec033b1bcacc2ab3448179106d6426f20a468427412b304b4c85b461b5989bca2d628b68a96d1aa46aada2b32b2ccd406348195a0664c44c9116b61a1ba734ac075056a21cd4a7352a075a8476ac65056a4295a10bd242f4 ++
      wordBlock 18 5 0x21b6486d86a81a0646e10ad⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h29 : BetaIrreducible17Modes.m3322.check models[3]! input29=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

theorem span4780 : BetaIrreducible17Modes.m4780.Ranked models[3]! BetaPrefixes.p33 9 12 :=
  ((ModeRow.Ranked.leaf (j:=9) (ids:=BetaPrefixes.p33) input0 (by decide +kernel) h0).append ((ModeRow.Ranked.leaf (j:=10) (ids:=BetaPrefixes.p33) input1 (by decide +kernel) h1).append (ModeRow.Ranked.leaf (j:=11) (ids:=BetaPrefixes.p33) input2 (by decide +kernel) h2)))

theorem span3322 : BetaIrreducible17Modes.m3322.Ranked models[3]! BetaPrefixes.p331 0 27 :=
  (((((ModeRow.Ranked.leaf (j:=0) (ids:=BetaPrefixes.p331) input3 (by decide +kernel) h3).append ((ModeRow.Ranked.leaf (j:=1) (ids:=BetaPrefixes.p331) input4 (by decide +kernel) h4).append (ModeRow.Ranked.leaf (j:=2) (ids:=BetaPrefixes.p331) input5 (by decide +kernel) h5))).append ((ModeRow.Ranked.leaf (j:=3) (ids:=BetaPrefixes.p331) input6 (by decide +kernel) h6).append ((ModeRow.Ranked.leaf (j:=4) (ids:=BetaPrefixes.p331) input7 (by decide +kernel) h7).append (ModeRow.Ranked.leaf (j:=5) (ids:=BetaPrefixes.p331) input8 (by decide +kernel) h8)))).append (((ModeRow.Ranked.leaf (j:=6) (ids:=BetaPrefixes.p331) input9 (by decide +kernel) h9).append ((ModeRow.Ranked.leaf (j:=7) (ids:=BetaPrefixes.p331) input10 (by decide +kernel) h10).append (ModeRow.Ranked.leaf (j:=8) (ids:=BetaPrefixes.p331) input11 (by decide +kernel) h11))).append (((ModeRow.Ranked.leaf (j:=9) (ids:=BetaPrefixes.p331) input12 (by decide +kernel) h12).append (ModeRow.Ranked.leaf (j:=10) (ids:=BetaPrefixes.p331) input13 (by decide +kernel) h13)).append ((ModeRow.Ranked.leaf (j:=11) (ids:=BetaPrefixes.p331) input14 (by decide +kernel) h14).append (ModeRow.Ranked.leaf (j:=12) (ids:=BetaPrefixes.p331) input15 (by decide +kernel) h15))))).append ((((ModeRow.Ranked.leaf (j:=13) (ids:=BetaPrefixes.p331) input16 (by decide +kernel) h16).append ((ModeRow.Ranked.leaf (j:=14) (ids:=BetaPrefixes.p331) input17 (by decide +kernel) h17).append (ModeRow.Ranked.leaf (j:=15) (ids:=BetaPrefixes.p331) input18 (by decide +kernel) h18))).append (((ModeRow.Ranked.leaf (j:=16) (ids:=BetaPrefixes.p331) input19 (by decide +kernel) h19).append (ModeRow.Ranked.leaf (j:=17) (ids:=BetaPrefixes.p331) input20 (by decide +kernel) h20)).append ((ModeRow.Ranked.leaf (j:=18) (ids:=BetaPrefixes.p331) input21 (by decide +kernel) h21).append (ModeRow.Ranked.leaf (j:=19) (ids:=BetaPrefixes.p331) input22 (by decide +kernel) h22)))).append (((ModeRow.Ranked.leaf (j:=20) (ids:=BetaPrefixes.p331) input23 (by decide +kernel) h23).append ((ModeRow.Ranked.leaf (j:=21) (ids:=BetaPrefixes.p331) input24 (by decide +kernel) h24).append (ModeRow.Ranked.leaf (j:=22) (ids:=BetaPrefixes.p331) input25 (by decide +kernel) h25))).append (((ModeRow.Ranked.leaf (j:=23) (ids:=BetaPrefixes.p331) input26 (by decide +kernel) h26).append (ModeRow.Ranked.leaf (j:=24) (ids:=BetaPrefixes.p331) input27 (by decide +kernel) h27)).append ((ModeRow.Ranked.leaf (j:=25) (ids:=BetaPrefixes.p331) input28 (by decide +kernel) h28).append (ModeRow.Ranked.leaf (j:=26) (ids:=BetaPrefixes.p331) input29 (by decide +kernel) h29))))))


end Seven.GateBits.BetaIrreducible17Rows9
