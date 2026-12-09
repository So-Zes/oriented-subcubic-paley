module

public import Draft.Core.GateRowsData.Suffix31121
public import Draft.Core.GateRankedSpan
public import Draft.Core.GateRowsData.BetaIrreducible24Modes
public import Draft.Core.GateRowsData.BetaPrefixLists

@[expose] public section

/-! # Scalar-representative centre-word blocks -/

namespace Seven.GateBits.BetaIrreducible24Rows31

def input0 : Chunk := ⟨346,
      wordBlock 18 57 0xe9923b6955b4bd5527574ed6d275b4c2d6b4d0333664ceb1b4f0b55674559d968435ad3330a9cd2a73b61d644f615bdad30d42c356ace035398d5315e4e5795c2a580d56274ced64b6322dc44da1c36c64dba355d25595b5b5933712cdd27374ed4d90b50139414ea1c4f0a9681accd9b5711d8474bb19398c95c2c598cb315e⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h0 : BetaIrreducible24Modes.m2758.check models[3]! input0=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

def input1 : Chunk := ⟨347,
      wordBlock 18 60 0xd6d275b4bd6d335b61d6d8cb5ad340ccd6363a86d3c65541cd5274559d156765a10d695b5ad3330adced875280d856f6285d9217648ddad30ba1e340acd42b356b0e6344c57939594ed65502b570ad6075589d16675cc56b3b592de44b79236870dba1396b4e7923ae9137494dd2957495b1956d62cdd27374ad4d91695accd98d5a9570b3315e ++
      wordBlock 18 9 0x13260cca14b81e380cd66703a6495b4bd5527574e⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h1 : BetaIrreducible24Modes.m2758.check models[3]! input1=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

def input2 : Chunk := ⟨348,
      wordBlock 18 60 0x3ae8ced923b6575489d6a275a8c358d8d7943664ceb1b4c0b93c294f1955033558d956745a10330add4a1b5913d846f648dd9a33668dda40b6a8c2e878d1ab356acd5ac376b0e0354c0793819540ad6075589d16675cc46b311dd42a750acd42b8b63236e8cdba43ae916c64cdc48b429358c53c2a5a06b30aecca1b611d2e864e6324e0696632 ++
      wordBlock 18 3 0x339154c994e992⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h2 : BetaIrreducible24Modes.m2758.check models[3]! input2=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

def input3 : Chunk := ⟨349,
      wordBlock 18 60 0xd52275a89d6d2f5b4c2d0b4d0333a408ea1b4f0a53c2d541cd5274559d156765a56d6b4ccc2b73481d4c1b5716d856f6485d9a376b4c340acd42b350b1502b570ad6035589d16635ce46b50ae2dc48b7163686cda1c390b4e7124d9d9374e5b0b16c625b5933689cdc4b3716cdd3b53642d0a4d6313a8713c625a10b30ae2e8655c2c599cb315e ++
      wordBlock 18 4 0x380cd381d599c0e912⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h3 : BetaIrreducible24Modes.m2758.check models[3]! input3=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

def input4 : Chunk := ⟨0,
      wordBlock 18 60 0x298d4aa1c310a4c63132d2d16d646069195e470a926354a56d2d644b6954631530ad4daa8687a1c2a87356223488bd622f68a8722da590bda4a8992d2e4c2b25a389b4c29b44a71529e5516ce45d3126d14b4554d6386b3a1b4c8b6564a6392d8e4da2258d8a42932c6d1c644b0b5481a5210e12869286c9a1c2a8651c2c518c8cba345d3a2cd5 ++
      wordBlock 18 17 0x94864a416424326c68c6f1476a92634499d146c98686a1d928ad722b64930a64ca925b589712⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h4 : BetaIrreducible24Modes.m1300.check models[3]! input4=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

def input5 : Chunk := ⟨1,
      wordBlock 18 60 0x5264222848aa3242402ae90c4c831bc8cb4b498d9295b4b591463651d3a1a1e8734a2234888da22f68a86e2da590bda4aca92d2e4c2b2522094c826d30a79532d8ccba045b3928d04a44129904b6554d6386b3a2cd08b656426090e824a6392d8c9500258d8a500296a0a5ad3286d18405210e128084bc24280933489716268712c65870b1174e ++
      wordBlock 18 6 0x86b28a4c849d394900524414918⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h5 : BetaIrreducible24Modes.m1300.check models[3]! input5=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

def input6 : Chunk := ⟨3,
      wordBlock 18 60 0x318c51918465691c2d499c1281d4a4612d64518c5463651d254c2d872b61cd08734a1dac888da22f488bda4ac9932b494c825a3896ce26b309b4c29c40a71632e8516ce45d29174c49e4528d0531821a8e8b3422cd1936889500258d8a42929400c50031e491676461012840521014842848da128684bc09716298c4aa19519ca22f090bc22cd5 ++
      wordBlock 18 17 0x1479131bc61aca8b650a48529234a4c82933548d052442428693340a6352ae90c429310b4c5a9⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h6 : BetaIrreducible24Modes.m1300.check models[3]! input6=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

def input7 : Chunk := ⟨7,
      wordBlock 18 60 0x84e8222848aa322ac82ae90c6f232d2d195b476b1295b4b58547498734a22f68ad662b6192b2a4cad25220954825b38a71629e54cba045d2128d04a44129904b6554d6386b221ace8b342426090e824b6325400a50029404a5ad31400c71232c6d167646101284052101484284a02128484bda228090a0095a825c58ab194b1954672872b24a8b ++
      wordBlock 18 9 0xa54831404c711461091c62524014910526421274⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h7 : BetaIrreducible24Modes.m1300.check models[3]! input7=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

def input8 : Chunk := ⟨8,
      wordBlock 18 60 0x45b59195a498d526364a0752d64518c5474851d261a1e8734a2235888da22f488bd642f290bda4ac992b2a4c2d932b64daa25220954825a3896ce26d30a71032d8ccba145b39174c49e454d605358e1a8b86b3a2cd18b352436092d8c9500258d89ba4290b4a50029404c50031e48cb1b84a0212f488a022c2d90a00a6314656129585358a2cd5 ++
      wordBlock 18 10 0x51e461aca29214a54831c4127488aa20a6352ae90c5a9⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h8 : BetaIrreducible24Modes.m1300.check models[3]! input8=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

def input9 : Chunk := ⟨10,
      wordBlock 18 60 0x8aa2095ad25e489b18298d5181a498d52c644b5812d614b5912da551d214749530ae1a1e870aa2234888d6223688d822a1c8ad662da5908cc948825520a71029e5529104b4552d955318d4d635368a1a8b86d322d9590d824a6325400963629400c500458d91c6452069495b848d2128090a009a1c2ac6519584a5614632870b24a8b32e8d174e ++
      wordBlock 18 8 0x86d794d6131404c71152442124684d821a64⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h9 : BetaIrreducible24Modes.m1300.check models[3]! input9=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

def input10 : Chunk := ⟨14,
      wordBlock 18 60 0xa446a9daab03c6c5ab49e55274e66219a8857240a9446a5416acad46069181e465791c2a498d5281b4b695463164079915e646b59993680d5aa646ae8dc07672a26901ea40ba911ba744aa073a846eac64b01dac1abb132516ce45d3126d14b6554d6366a39cba25206948437264a9c64a94154c2a706aea0f5b01cd174e7298dcba3ab356ad15 ++
      wordBlock 18 11 0x2a01cb1206ccd1498d14c29646a9991a681d1aa1c6ad71c0a9⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h10 : BetaIrreducible24Modes.m1300.check models[3]! input10=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

def input11 : Chunk := ⟨15,
      wordBlock 18 60 0x4718948d066109c9104a461295b640b9915e66461a076700adcb4ba72b29cd2a81cea0f6a847aada5b00aec4a845b3928d04b6554d6366d31a9106a6569488ab442ad95b3182cc63459d918404a101481b521014842641d9988066e91a0ad6a201c84372201c990a54029c64a9116a4c8b14011c2c4b1954672681d6911e45d39a9907298e94c8 ++
      wordBlock 18 2 0xa80799b4e⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h11 : BetaIrreducible24Modes.m1300.check models[3]! input11=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

def input12 : Chunk := ⟨16,
      wordBlock 18 60 0x476514631518d94749530b5901e646b19918701d5cb4ba407a902ea446e9caca76529dacb12a2c4cdb16a116ce49b4527114b6554d605358d9a8e6a441a995a533694ceab442ad11b3182cc65458d918404a1012c2d5210198806aa25c8407220dc990a43da9440a5402a445a9336a500a9406c11bb11011958498c52c6566641a075a83d5a990 ++
      wordBlock 18 9 0x29486476411da8b10a6ad9447581c910a7182cd13⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h12 : BetaIrreducible24Modes.m1300.check models[3]! input12=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

def input13 : Chunk := ⟨17,
      wordBlock 18 60 0x465691dac498d5281d4b591463151d254c2d642b591ac66461999266d71a01d680d5a0766a865aa606ad65aba4702b5ca89a40ba9cd2a81daa11eab182c072b03d916ce45d2928d04a4414c606a441a99172e8694cda533aad10458d91676461011d644a1014840682b5c8427264a9076a51029500a9322a4cdb1402ccd2498c546725358aacd5 ++
      wordBlock 18 16 0xb12051d92706a6c0f1b10a6c4a94b652948d523419842724429c62a9206a489b34411918⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h13 : BetaIrreducible24Modes.m1300.check models[3]! input13=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

def input14 : Chunk := ⟨18,
      wordBlock 18 60 0x66999c910a5419181a463411c2a499c12d604b6954c2d646ad91ad6646199936ad85aba3a734a9d15a80d6a0f6b00cec1abb12a116ce49c4529104b4552d955358da9106a655ca60a522294ceab442ad11b3181284052101484252561907666101a1ad6a201aa8972201c883a41da9440a9102a4c8a9416c11bb14011958518c9c1aba847694c8 ++
      wordBlock 18 4 0x47649cb61523414910⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h14 : BetaIrreducible24Modes.m1300.check models[3]! input14=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

def input15 : Chunk := ⟨19,
      wordBlock 18 60 0x51b29474964079902e642ad915e664619992681d9ab196ae91c033706a9cb4ba407a902ea446e9cd2a76b2a073a83c6a119a846eac64b00aec076b12a2c4c9b36a9174a49b452711535819b4c6a441a99172e85cba2a5222acd4ab44116365206d4843525699880669919ba46a201c843a5402a4c9a94011c2c6ae85ca8ba7352c07345d39ca63 ++
      wordBlock 18 21 0x2a01c681d1aa1c6ad729d13a83d2c5a945b292d9446119190049d2129006698daa8872442c501b3441181e465692d64⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h15 : BetaIrreducible24Modes.m1300.check models[3]! input15=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

def input16 : Chunk := ⟨20,
      wordBlock 18 60 0x535859ba07240e9c60a9222a5ad460691c2a470b52c60530ad91ac6664d9b5c700cdc0ad706b6911ba72b29cd2a744a9daca846ec033b01d6c1abb1222c4a8b1326c5a845d2926d14b6554c606a655cba1a522294ccab351184049d2528404b0b5481a521019880682b5a88072101c990a7192a445a9415a075706aea075535899a8c6a641cba3 ++
      wordBlock 18 6 0x4764991aa6646a911ab16a516ca⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h16 : BetaIrreducible24Modes.m1300.check models[3]! input16=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

def input17 : Chunk := ⟨21,
      wordBlock 18 60 0xb1406cd1345b5918d04a56d2d60519c14749646b191ad66461ab596ad85cb4ba72b29cd2a76b2a0f6a847aada5b03dac4a845b3928d04b6554d6366a2da9106a655cb63a522294ceab442ad95b318116764610128405210148425256198806a201aa8972101c883726429076a5102a440a9116a4c8b046ec50046561a075702adca8b6a64294c8 ++
      wordBlock 18 8 0x476411da84758148d0661099a66724429506⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h17 : BetaIrreducible24Modes.m1300.check models[3]! input17=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

def input18 : Chunk := ⟨22,
      wordBlock 18 60 0x51d254c2d536a990ad66461999268075a0356ae91cb4ba407a902ea446e9cd2a74429daca8076c0f6b12a2c4cd45b39174845d2926d149e452910535814d6366a2d9a8e66d31a9106a645cb6372e85cba2a522294cca533694ceab352ad11b36891636475912c2d6a201c8807220dc992a9336a500b046ec500465612958642b9c0aba83d6acd5 ++
      wordBlock 18 18 0x476494c29646aac5a945b292d944640129007244290f5a9236cd10465691dac498d526364a0754631⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h18 : BetaIrreducible24Modes.m1300.check models[3]! input18=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

def input19 : Chunk := ⟨23,
      wordBlock 18 60 0x465691c2a470b526704b1814c2b530b59918666499993680d5a9186ad65aba4a446e911da734aa035a846eac60b00cec4c945b39174a45d3126d149e4528d04a4412d9553181a9106a645a99572e8694ceab352cc60459d91d6449d2528404b0b5481a521014842661019ba46a101c8407264a9076a5102a505b14014632706ae9cd472e8ead15 ++
      wordBlock 18 7 0x11d9252341c903724429506a71891918⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h19 : BetaIrreducible24Modes.m1300.check models[3]! input19=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

def input20 : Chunk := ⟨24,
      wordBlock 18 60 0xb3441181a460791c2a4b695474964079902e645799918666499a1c680d5aa646ad85aba3a407a902ea446ea035a81cea076ab192ada5b06aec4a8b36a929104b6554d6066a2d9b4c6a655cba2a5222ad10ab446cc63b368916764b0b5481a5210d9880686b5a8807210dc88072649c993a5402a500a9406c11b470b1c073702aea11db01cd174e ++
      wordBlock 18 13 0x2cd11681d1aa1c702a6a01ea81d2c5ab49e551d605240149106aa22c501⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h20 : BetaIrreducible24Modes.m1300.check models[3]! input20=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

def input21 : Chunk := ⟨25,
      wordBlock 18 60 0x535869c60a9222a48d46079195a4a56d46ca64079902e645799992706a9cb4ba407a902ea81cea076a83c6ada5b00aec488b12a2c4c9b16a2cdaa45d292d955358d9b4c72e86acd4ab6551636459d918404a101481b52101495a66201a0ad686b5a8807210dc880726429440a91151c2c4b195c073a7352a075b01cd174e535899a8c6a641ca63 ++
      wordBlock 18 2 0x6607ac5a9⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h21 : BetaIrreducible24Modes.m1300.check models[3]! input21=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

def input22 : Chunk := ⟨26,
      wordBlock 18 60 0x46069181e470a91d94518c54c2b6407991ac646b59993a407a902ea446e95a8a72b29d12a76b2a0f6b00cec1abb12a2c4c9b1336c5a8b36a916ce4b6554c6066a39a9936a655cba2a522294ceb3182cc65b36891c644a101481a5206d984066e91a0ad686b5a8806aa25c84072642a440a9336a505b34492c65642b9c1aba81d59a8c6a641cba3 ++
      wordBlock 18 9 0x11d924a07a911ab10a6c4a9ab6511c6066e82a488⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h22 : BetaIrreducible24Modes.m1300.check models[3]! input22=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

def input23 : Chunk := ⟨27,
      wordBlock 18 60 0xa718aacad498d528194a07529184a56d2d64518c5915e66461a01d680d5aa19700adc0ad72d2e9cd2a74429d12a847ac02bb03d6c4c9b133516ce4a3412910531814d6366d31a910a5336acd1ab4411636459d918404a1014843641d9984066991aa8972101c842a5102a440a9322c500470b12631519c990aea447aa0f545d39ca63a5322acd5 ++
      wordBlock 18 8 0xb3345c0a94b4419b4e47189491066109c910⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h23 : BetaIrreducible24Modes.m1300.check models[3]! input23=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

def input24 : Chunk := ⟨42,
      wordBlock 18 60 0xb10a6c4a90921448431240e12468499a9446a923419920664c295b86d721c2a870b61cd5888d22a1c8b69642f692a264b4ba42ba911da744aa01da81cec02bb01dac1abb1336cdaa05530154e0a64c436610e8843a386a3a4a6392d8e4da2a533acc6304bd813660933425ad1256c49921264e1286a43da9c64a9416cd128a866a0f58b356ad15 ++
      wordBlock 18 17 0x14460640828851090c4481a768ac4810646822748686a2b5c8b5924ca9a446a9dada81d2c0f1⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h24 : BetaIrreducible24Modes.m1300.check models[3]! input24=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

def input25 : Chunk := ⟨43,
      wordBlock 18 60 0x1220049008491a4240a718815ad0635823a4116b61b5c8734a22f6908ce42f292b2a4b4b930ae4cada40ba9daca81cea0f6a847aada5b03d8154e0a6561ace8b65643a09298e4b63a533aad10b318c12f604d9813a012342123684a02128488a024280a51029c64a9102a445a9322a500b1102cd1208bc045a8a447aa0750a340299010e8294c8 ++
      wordBlock 18 2 0x64002880⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h25 : BetaIrreducible24Modes.m1300.check models[3]! input25=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

def input26 : Chunk := ⟨44,
      wordBlock 18 60 0xa202124084e822a8c90a0ec50108e921c2d8ad8642f692b264c2d932ae901ea72b2a0f1b02aec4c9b1334436386a221a8e8b34643a092d8e9488a533aad11b319412f604e802548095244958848da128084a12128688a022ac98b2b69440a7192a440a9116a500a9406c44006560236008e804548116a21cac8a864299010d8043a08b356acd5 ++
      wordBlock 18 3 0x2948692e801900⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h26 : BetaIrreducible24Modes.m1300.check models[3]! input26=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

def input27 : Chunk := ⟨45,
      wordBlock 18 60 0x92042840121004842124021246a718aa485a9236a4adb34401918065682260089c023a40a4604549116a61b5c876b222f488bda4a89936aa901ea40ba9d12a8076a076a847ac0f5b1336cdaa05338426010e8a42609358aacd104bd813a412342123684a1a12f48b2b64cd2a5102c4400634042f088bc2911ea83d414c80a3422cd5a5322acd5 ++
      wordBlock 18 8 0x11206c481112b6c0f1b10a6c4a98b6501900⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h27 : BetaIrreducible24Modes.m1300.check models[3]! input27=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

def input28 : Chunk := ⟨46,
      wordBlock 18 60 0xb140419180656c1993089c04549116b61a1b870aa1c2d8734a226088bda2a1b90bda4c2d932ae9cd2a8076a035a83dac02bb06ac14ce0a64c299510e8843a386a2e426092d8e4ba3a533acda20952025ad1234049921264e128088a022a8990a02a440a9322a500a9416c44006340195808bc042f011522911ea8474154810d8294c8ab456cc62 ++
      wordBlock 18 4 0x640028808499aa42d⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h28 : BetaIrreducible24Modes.m1300.check models[3]! input28=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

def input29 : Chunk := ⟨47,
      wordBlock 18 60 0x6460199208bd0295b116a61a1e8734a2234888da2a1b8a8722ba1932a2901ea446e9cd2a76b2a076a846eac64b00aec076b02aec4a8b1326cdaa0553828d10a44043a286a221a8b8b3462cd49298e4b639358a4da2a522294ccab446cc6304bd0136604e9025480952425a912568495b848da128088a024280a9402c50008d802958873504360 ++
      wordBlock 18 12 0xa768a2b5ca76aa1aca8b6524ba10a20212468499a2a88a511ac501⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h29 : BetaIrreducible24Modes.m1300.check models[3]! input29=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

theorem span2758 : BetaIrreducible24Modes.m2758.Ranked models[3]! BetaPrefixes.p331 132 136 :=
  (((ModeRow.Ranked.leaf (j:=132) (ids:=BetaPrefixes.p331) input0 (by decide +kernel) h0).append (ModeRow.Ranked.leaf (j:=133) (ids:=BetaPrefixes.p331) input1 (by decide +kernel) h1)).append ((ModeRow.Ranked.leaf (j:=134) (ids:=BetaPrefixes.p331) input2 (by decide +kernel) h2).append (ModeRow.Ranked.leaf (j:=135) (ids:=BetaPrefixes.p331) input3 (by decide +kernel) h3)))

theorem span1300 : BetaIrreducible24Modes.m1300.Ranked models[3]! BetaPrefixes.p331 0 26 :=
  (((((ModeRow.Ranked.leaf (j:=0) (ids:=BetaPrefixes.p331) input4 (by decide +kernel) h4).append ((ModeRow.Ranked.leaf (j:=1) (ids:=BetaPrefixes.p331) input5 (by decide +kernel) h5).append (ModeRow.Ranked.leaf (j:=2) (ids:=BetaPrefixes.p331) input6 (by decide +kernel) h6))).append ((ModeRow.Ranked.leaf (j:=3) (ids:=BetaPrefixes.p331) input7 (by decide +kernel) h7).append ((ModeRow.Ranked.leaf (j:=4) (ids:=BetaPrefixes.p331) input8 (by decide +kernel) h8).append (ModeRow.Ranked.leaf (j:=5) (ids:=BetaPrefixes.p331) input9 (by decide +kernel) h9)))).append (((ModeRow.Ranked.leaf (j:=6) (ids:=BetaPrefixes.p331) input10 (by decide +kernel) h10).append ((ModeRow.Ranked.leaf (j:=7) (ids:=BetaPrefixes.p331) input11 (by decide +kernel) h11).append (ModeRow.Ranked.leaf (j:=8) (ids:=BetaPrefixes.p331) input12 (by decide +kernel) h12))).append (((ModeRow.Ranked.leaf (j:=9) (ids:=BetaPrefixes.p331) input13 (by decide +kernel) h13).append (ModeRow.Ranked.leaf (j:=10) (ids:=BetaPrefixes.p331) input14 (by decide +kernel) h14)).append ((ModeRow.Ranked.leaf (j:=11) (ids:=BetaPrefixes.p331) input15 (by decide +kernel) h15).append (ModeRow.Ranked.leaf (j:=12) (ids:=BetaPrefixes.p331) input16 (by decide +kernel) h16))))).append ((((ModeRow.Ranked.leaf (j:=13) (ids:=BetaPrefixes.p331) input17 (by decide +kernel) h17).append ((ModeRow.Ranked.leaf (j:=14) (ids:=BetaPrefixes.p331) input18 (by decide +kernel) h18).append (ModeRow.Ranked.leaf (j:=15) (ids:=BetaPrefixes.p331) input19 (by decide +kernel) h19))).append ((ModeRow.Ranked.leaf (j:=16) (ids:=BetaPrefixes.p331) input20 (by decide +kernel) h20).append ((ModeRow.Ranked.leaf (j:=17) (ids:=BetaPrefixes.p331) input21 (by decide +kernel) h21).append (ModeRow.Ranked.leaf (j:=18) (ids:=BetaPrefixes.p331) input22 (by decide +kernel) h22)))).append (((ModeRow.Ranked.leaf (j:=19) (ids:=BetaPrefixes.p331) input23 (by decide +kernel) h23).append ((ModeRow.Ranked.leaf (j:=20) (ids:=BetaPrefixes.p331) input24 (by decide +kernel) h24).append (ModeRow.Ranked.leaf (j:=21) (ids:=BetaPrefixes.p331) input25 (by decide +kernel) h25))).append (((ModeRow.Ranked.leaf (j:=22) (ids:=BetaPrefixes.p331) input26 (by decide +kernel) h26).append (ModeRow.Ranked.leaf (j:=23) (ids:=BetaPrefixes.p331) input27 (by decide +kernel) h27)).append ((ModeRow.Ranked.leaf (j:=24) (ids:=BetaPrefixes.p331) input28 (by decide +kernel) h28).append (ModeRow.Ranked.leaf (j:=25) (ids:=BetaPrefixes.p331) input29 (by decide +kernel) h29))))))


end Seven.GateBits.BetaIrreducible24Rows31
