module

public import Draft.Core.GateRowsData.Suffix32111
public import Draft.Core.GateRankedSpan
public import Draft.Core.GateRowsData.BetaIrreducible6Modes
public import Draft.Core.GateRowsData.BetaPrefixLists

@[expose] public section

/-! # Scalar-representative centre-word blocks -/

namespace Seven.GateBits.BetaIrreducible6Rows10

def input0 : Chunk := ⟨1,
      wordBlock 18 60 0x840ae22668a9922ace8ad922c648b590902e252a096d626440c488461191910464611c60475911dac488d529184b695423351b2946f252d2e1b5c88a162c60912224b4b29bc8a91a31530cb4c4a4694074509d223a2256b4aa1b2a878aba4318d926764a0794c2d870b64235908da4c2d256b0971026879181e4b1814670872a242f2316b222f2 ++
      wordBlock 18 16 0x3264913645244a1c60871921d64892364240909124d9431235191a46649226648d914235⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h0 : BetaIrreducible6Modes.m3324.check models[3]! input0=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input1 : Chunk := ⟨3,
      wordBlock 18 60 0x8b1924035910b644ce260789ba428074c71032b291794464411dac49d252918840ba142e85b5a1dac8ab262d61909c24daa252a4c79432d31115945b451cd147585291a4b6894dac842a61b598ab2a2ba28b68a4b4c256b4aba4310b8c5ad318d526764a0792d64518d5463690bd8942e25c41181e498d5467090bc8ab1a2ae89474c8734622f2 ++
      wordBlock 18 7 0x21d642a078c48d312a4ca894644a2266⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h1 : BetaIrreducible6Modes.m3324.check models[3]! input1=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input2 : Chunk := ⟨7,
      wordBlock 18 60 0x4644d2364508d6142b8899a2c649132494a825b58981e2ad84c71031e4918d6471811d64488d52da551bc9484085b5a2a888ab262b61909c2442b92d2ca6f22a468c54c336b118d146d654274852a623a2256b49b1b2a86cab1b316b4c636499d9281e4a56d4636870b642f6256b097102ac60c42b4607929594b1814670872a2223590bca4a88 ++
      wordBlock 18 11 0xaa89524494992871921d648932499922a078c48d32a251912⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h2 : BetaIrreducible6Modes.m3324.check models[3]! input2=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input3 : Chunk := ⟨8,
      wordBlock 18 60 0x850ae142d8b192442d910ba448d9132644ce26e90a01d2ad84c50331bc8ca8832b291794464411dac4a462102e850ba16d6876b22a888ab264cd229bc8c794463451d614b6894dac842a62aca92d30942b256b49a1b26c689b1b298d8aa1b310b8c5ad318d5181b499d9281b4a56d4635518d947498734a4ac9498d529592ae891959519d21cd1 ++
      wordBlock 18 13 0x2242b890ba24ce2aa2624c925204c48d312a4ca8945c491913480794035⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h3 : BetaIrreducible6Modes.m3324.check models[3]! input3=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input4 : Chunk := ⟨10,
      wordBlock 18 60 0x4644d1992474491d63476a9223648d8d2364889922266912249ba4280d4ab613140cca8832d2d2da5508cd4daa840ba1b5c8aa222b61912224b4b252a4a91a306b118d146d65291a4b6894074509d14b4c852a620f28b68a4274250ac9a1b26c6caa1b2a878ab1b2ae91181b530b61c2b870b61cd2888ce2a1e92a24c42b4a0764233930ad1959 ++
      wordBlock 18 11 0xc910326494910524494d9286d9224c986d849995300d51912⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h4 : BetaIrreducible6Modes.m3324.check models[3]! input4=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input5 : Chunk := ⟨14,
      wordBlock 18 60 0x51b2595ad66d6daa1e6ad6dab5c716b5c995a933ac446b12351a1e49bc52da552d2d9b5c66e91a81d6a215c03372649cb4ba46b2a4c9ab696cd1345b45291a509d14b4c652a5a11aa52a696d1b09d1181d470ad26764a06d4635518d94749530b591ad681d1aa666ae91c0a9a446a911ba744a9d13a81d2a076a846d26354a075c1aca846ac074 ++
      wordBlock 18 7 0x19b63a923519134758d1daa4a9912a66⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h5 : BetaIrreducible6Modes.m3324.check models[3]! input5=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input6 : Chunk := ⟨15,
      wordBlock 18 60 0xa5c4aa01eb12351846464411a1e471811c64474411d64476b1403351b294b4b652a19846668799a6666e91a3a56b695c02b72101c992a5b5a9710a71829c64a72a29dacb0bcac440b1b2acd1049bc9291a52d31a91a716b1cb4ca9bcac274b1112cdac499d9281e4b1914636530b5a0766a999aba4a446ea076a846eac644b1814670701d2c074 ++
      wordBlock 18 14 0x66d8ea488a923522644a9994235656b59b5b6a879ab1b6ad8dc5ada40ae94ad⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h6 : BetaIrreducible6Modes.m3324.check models[3]! input6=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input7 : Chunk := ⟨16,
      wordBlock 18 60 0xb36b516d6474411d64480d5226049bc5291852d2d902e656b19a60676b1a3a56aa21aa896ad65ada572101cb4ba511a94a8a540296d6a71929daca8076a270aa462c500b140d16d1463451b59509d194a9662059b59709d1c5ac736b294a9a5b46c5ac4606d1c2d499d94635518d94749530b6ac64b01dac0f1498d529594b181aa60a7442ac60 ++
      wordBlock 18 21 0x126c9a9222a489b244d9b6171531cd944644d403551bc5ab63700d5c48d716b6a503b00d6c489b1236c4a9b12b6c5ad⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h7 : BetaIrreducible6Modes.m3324.check models[3]! input7=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input8 : Chunk := ⟨17,
      wordBlock 18 60 0xb111ac48db12a6c4ad45b591910471911d6451b294daa660799846669919b5c66e919dac68075aa896ad65c992a511a96d6a5c429918a8982c6cab34491cd14a469915966d65ab1a6b689cb4ca52a696d1a8bcaa6f2ab68ac674b36b12674499d9281e4b1914635518d94749701d9c0a9702b6a076b03c6c0f6460792d61519c190a96ae8a9cd1 ++
      wordBlock 18 11 0x2a68849b26a489a923526ca66d86cd94500d5c035716b6a4ce⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h8 : BetaIrreducible6Modes.m3324.check models[3]! input8=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input9 : Chunk := ⟨18,
      wordBlock 18 60 0x72d269712a940ea676b19d916d64a98146f252d2d981e661199a60680d5aa886aa25ab596ad85ada5700cdc27072101c99272d2e96d6a5c42a035a8982a4c9b10aec4a8b1402c503b344acdaa463451b594b68994a966d65a11a6a46a94a9a8bc9181b470ad1c2d4a06d281e646a991ad6664a911ba744aa11b519c14c2b6a981c1aa72a22a11a ++
      wordBlock 18 18 0x49b399b63a9226c710b1c4926caa52051913473491d63476a9403552d25902b6644d9b5b6ad6dc995⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h9 : BetaIrreducible6Modes.m3324.check models[3]! input9=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input10 : Chunk := ⟨19,
      wordBlock 18 60 0x4a4612a60500ad4033508cd46ca51bc94b4b536a99a1e669819a6666c619b5c66e91aa896ad65c033712a1c84072d2e91aca510294a8a71929daca9326c42bb1402c503b1b2acd12473451d6149bc92da2652a59b596ac69ada272d3294a9a5b469ca9a9bcaada2b09d12c644b591a076701daa11b4a565467451d31aba2701d1c1aca7346c074 ++
      wordBlock 18 15 0x2a488a9226c712a5206cd944a999a01e6ad6dab5ca807ac4a9468791c644759126f1⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h10 : BetaIrreducible6Modes.m3324.check models[3]! input10=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input11 : Chunk := ⟨20,
      wordBlock 18 60 0x71235c5ad7265694ada5c4ac48d476b1427051bc994a8669919b5c66e91a27068e95a81d6a215ab59700cdc4887264a94a8a56b29c64a8076a6f1b1222cd10b34491b594734526f266d65a1aa6ac69ada2709d1c5ac736b296d1a72a6ada2b09d2c444b16b2c674460751c2b470b52d63642b6911b4b1812d61530aec0f2519d1aba2a7346a11a ++
      wordBlock 18 7 0x126c95364aa485a92359b614644d4235⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h11 : BetaIrreducible6Modes.m3324.check models[3]! input11=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input12 : Chunk := ⟨21,
      wordBlock 18 60 0xb12b6c676b32b516d6471811c64474411d64488d546ca52d2d95ac660799a60676b1a3a56aa21aa896ad85ada572101c99272d2e9444a56b296d6a5c429c64a72a29daca9326a670b140ec670b1bc918d146d6526f2536b194a9662059b596a469c274716b294a9a8bcaa91a4606d1c2d4a0792c64518d94c2d72a25181e4b18146706a982ac60 ++
      wordBlock 18 19 0x126ce64e92a488a9226c91371531cd94a5206cd944644d423552d25ab6371235c5ada940ea6f6b1226c48d⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h12 : BetaIrreducible6Modes.m3324.check models[3]! input12=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input13 : Chunk := ⟨22,
      wordBlock 18 60 0xb12a6c4ad45b591d6449bc52a6051b294b4b640799a60669919b5c66e919dac68075aa896ad65ab6172101cb4ba511a94a8a54029daca8076a918b140ec6f2b33491cd1475852da2662059b596ac69ada272d3294a9a5b46a6f2ab68ac674b36b1181b498d94635518d94749681d9c076702a5c1ad72a26a0f6498d52959519d190a96ae8a9cd1 ++
      wordBlock 18 13 0x126c9a9222a489a9235cd94b3651403566c6dc03571235c5ada933ac48d⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h13 : BetaIrreducible6Modes.m3324.check models[3]! input13=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input14 : Chunk := ⟨23,
      wordBlock 18 60 0xa99d2a676b00d6c0ad45b591dac51bc9981e664419a6466d719ba4680d5a81d6aa25ab59700adc033709c1c8407264a9710a7192a6f1ab696c02bb09c2c6cab34491cd166d65ab1a6b689cb4c736b296d1a72a6c674b36b1181d4656d1c2b470b52636499d126764a079463651d254c2d66649aa64a446d2d61519c1c1aa51d31aba2a7346a11a ++
      wordBlock 18 14 0xa9a2526c9526494d927244ec71249b29290266d85a95b6ad71c995a42b69712⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h14 : BetaIrreducible6Modes.m3324.check models[3]! input14=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input15 : Chunk := ⟨24,
      wordBlock 18 60 0x6ad71ab6372656a503464411a1e508cd4b4b669819a6666d719ba4680d5a8856aa21aa896b695c03372649cb4ba40ba91aca5102a4c9a9402ada5b140ecc2bb334acdaa463451b594a469427452d3194a9662059b596a469ada2a52a6ada2b06b2c2744606d181d470ad1c2d4a06d4c2d646b5aa6672a269d12a744d4c2b72a21c1aca846ac074 ++
      wordBlock 18 14 0x528794cd27244ea489a52051a1b473491d63476a92a1b4a8792a644a999ab5b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h15 : BetaIrreducible6Modes.m3324.check models[3]! input15=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input16 : Chunk := ⟨25,
      wordBlock 18 60 0x471911d64476b12235500cd423351bc94b4b536a994a8668799a6666d719ba46aa25ab596b695c03372d2e94a8a540295aca7192ada5b1402c6f2b3442cdaa46d651cd14758526f266d65ab1a6b689c5ac72d3296d1a72a6a6f2ab68ac444470b52c644b5914c2d681d9c07672a26911ba81daa11b4b181467451d31aba2701d1c1aca7346c074 ++
      wordBlock 18 12 0xa9a26a48866d8522644a8792a66716b694ada5c4aa01eb12351a1e⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h16 : BetaIrreducible6Modes.m3324.check models[3]! input16=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input17 : Chunk := ⟨26,
      wordBlock 18 60 0x656b5995b68079a95b716b5c995b00d6c489b1236c4ad471811dac4898127494b695902e656b1a3a57264a96d6a76b2a4c9ab696cd1245b45291a509d19159652a5a11a6a469ada2709d1c5aca52a696d1b1112cdac460751c2b470b52676518d5463651d2591aa666499995706b6911aa744a9d13a81dac076498d52c60530aeac60b03caa11a ++
      wordBlock 18 9 0x1a5496911126c969101a48d71102a48d4644d46f1⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h17 : BetaIrreducible6Modes.m3324.check models[3]! input17=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input18 : Chunk := ⟨27,
      wordBlock 18 60 0xb1236c4a9b12b5102e45b591710464411a1e48981402b500cd46ca52d2d9846669999b5c66e91a01d68565a840700cdc992a46b29710a635a9910a9326c2f2b1b2916d149bc9291a52d3194a968e89a91a72d3294a9a5b46a6f2aa46ac1acb09d12636499d9281e518d54636642b5aa666ae91c0a9702b6a074a81dac4ce519c191ac701d2c074 ++
      wordBlock 18 17 0x2a68866d8d1b64a9226a48d466492a644a99995ad66d6dab5c6ad8dc03571235c5ada933ac446⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h18 : BetaIrreducible6Modes.m3324.check models[3]! input18=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input19 : Chunk := ⟨42,
      wordBlock 18 60 0x91236468da70aea01ba807aa26604e9024c9095242da5126484b4b840ba20f189bc6402b92d2e4cd2a407a902ea511aa4c9ab696cc2bb344c14a90a4684274842a616d1883ca4b4ca52a696d1b06b2c274056b4195b06648199508bd823640a56c44c9113384549116b61c2b870b622338a87a42f6a446a9cd2a744ea074b03caa0f2a846ac074 ++
      wordBlock 18 10 0x86d90191306468191b0933849958ab3a2b648ae924035⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h19 : BetaIrreducible6Modes.m3324.check models[3]! input19=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input20 : Chunk := ⟨43,
      wordBlock 18 60 0x8b192902ba5b4a9cada806ea01ea80cec02eb30b4191006460499212d2e102e84a0216d6876b222858b696428092d2e9444a635a9c60a7192c033b1102c6ca0a468427488e8a26f292d324dacaa46ac274b16b015ad06348199208bd842f6116b61cad88bda2a1b8a87a4235a446ea074ab19015ac0635823a510bca1ca890bc823a2116b2c074 ++
      wordBlock 18 12 0xab3a1b63124421b64a923413630ae92102b84a161b5b8ab3a2b5c⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h20 : BetaIrreducible6Modes.m3324.check models[3]! input20=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input21 : Chunk := ⟨44,
      wordBlock 18 60 0x64602260089c024c9095242918840ba128085b5a1dac88a162a608aa222a898ad662da5909c24b4ba407a94a8a540296d6a71829c64a8076a035a9326a918b32a2cd10109d210a9852a616d1909d24daca42a690f1a5b4698d1b09d2c444056b4195b0a56c44c91133845ad908d64a89932b6ac64b01dac0f1056b023a51152e4a88ab18018d1 ++
      wordBlock 18 13 0x49101244e1364b244c291b883da40ad903daa503b00d6c48db16b416d6⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h21 : BetaIrreducible6Modes.m3324.check models[3]! input21=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input22 : Chunk := ⟨45,
      wordBlock 18 60 0x93242b610b58442701264a102e85b5a1b5c876b22035898d62a898ad662ca9909c24280a511a9710a635a9918a7192a01da80d6a260a9326a670aa462cd1205b44291a11d304b4c842a61b5989bca2aca8b68a4b4ca43c696d1a72a6a6f2aa46815ad0634842f61133845ad88bda4236ab192c076b03c418d690bca4aca08bc823a2873469cd1 ++
      wordBlock 18 13 0x26c9124421b64b3650191a0ae92403591236a01eb00d41910064601dac⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h22 : BetaIrreducible6Modes.m3324.check models[3]! input22=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input23 : Chunk := ⟨46,
      wordBlock 18 60 0x11222128085b5a2a608aa222a898ad66448892d2e96d6a635aa01da80d6a260a9326a918ab696c033b046ec270b10aec488b140ecd13b36a8291a852a61b5989bca94a9a6344195b06648199508bd8295b10bd844c9115261c2b870b61cd2888da2a1b908da42f692a264c2da446a9d130635829591152e42f292a22c0f20634423a288bcaa0f2 ++
      wordBlock 18 20 0x86d8ea81e0499849000a40a1b6106468191b123584995840ae96d2a76b6a01bb00d424c90a4602b610b6944270⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h23 : BetaIrreducible6Modes.m3324.check models[3]! input23=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input24 : Chunk := ⟨47,
      wordBlock 18 60 0xa807aa033a89981364064601b5c076b024c90a4604aca136aa102e86d721dac8aa222b5991222902ea46b294a8a9326a918b00aec503b1bcaccd2b344826f20ae882da2109d04b4c136b21b5989bca2da2936b296d1a72a6c1ac0656c22f6888ce223688bda2a1e90bdaa074a81daa11bab19029591152e4a8892b2818d1872a61cd1a7346c074 ++
      wordBlock 18 13 0x26c912440491886d92c71286d86cd940644c191b0a46c2ba412b3a2b5b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h24 : BetaIrreducible6Modes.m3324.check models[3]! input24=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input25 : Chunk := ⟨48,
      wordBlock 18 60 0x4d9014a80ad861b5c88a162a898ab262b598b5862da5900ce40f29334a9444a52a295aca7192a01da9bc6ada5b00cecc2bb3442cd12b344ecdaa09bc8291a0ae882da286d6620f28ab2a2ba2909d24b4ca5b469ca9b19d2cdac056b4195b0664819950a56e1c2b870b61cd292a264ca9932b6ac64888d64c2bab182c0f21153045aca7346a0f2 ++
      wordBlock 18 10 0xab261b64a9b261b610644c191b126544ac9a40aec035⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h25 : BetaIrreducible6Modes.m3324.check models[3]! input25=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input26 : Chunk := ⟨49,
      wordBlock 18 60 0xa50ae96d2a70b6cc2d04e9019180932425490a460499284a021dac8aa222a898ad662c608b69646f292d2e9444a5b5a9c64a76b2ada5b19c2cca80a468427486d6623a2a52a698d1aa46ac274b1112c5ac056b4195b08bd8295b8686e1c2d888da423590bda4a89ab19015ac0635823a510bc8454b872a24a88ab18018d108e88454c116b222f2 ++
      wordBlock 18 11 0x2c81ea606ea81baa07ac8d6124421364b23481b610a40a1b61⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h26 : BetaIrreducible6Modes.m3324.check models[3]! input26=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input27 : Chunk := ⟨50,
      wordBlock 18 60 0x5b581dac0a4602d6112b2a102e85b5a1b5c876b22a888aa262b59912224daaa407a9446a54029c64a8076a035a9326a918b1222c503b1b2accd2b344826f20ae882da211d304b4c136b210a98ab2a2da292d324daca43c696d1a72a415ad0656c295b1132444ce116b61cd2a81daac64b01dac0f10a564454b92b2818d1065661ca9873469cd1 ++
      wordBlock 18 16 0x9b244910124621b64b365019130646c24ce883da40ad903da4635a807aa91bb00d6c48d⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h27 : BetaIrreducible6Modes.m3324.check models[3]! input27=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input28 : Chunk := ⟨51,
      wordBlock 18 60 0x64401dac0a4602b610b694427012b2a16d686d7222808aa262b598b5862da5909c24280a5b5a9710a7192a260a9bc6ada5b00cecc2bb344c16d106d64291a12d304dac86d662aca8ae8a4b4ca5b469ca9b19d019920665422f60a56c42f6870ae223688bda423692a264cada446eac640635842f290bca4acab03c823a2872a69cd1a83caa11a ++
      wordBlock 18 13 0x2a81e0ab261b64a9b261b61b3650191a0646c2ba4123584995b00d41794⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h28 : BetaIrreducible6Modes.m3324.check models[3]! input28=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input29 : Chunk := ⟨52,
      wordBlock 18 60 0xa806ea01ea899813640932429181264a1b5c8aa222ac98ad662da5912224b4b9334a902ea5102a4c9ab696c503b30aecd13b36a8291a0b6884274852a61b59883ca2da2909d294a9a6346ada2b06b2c2740656c19920665422f608d8c295b115261a1b870ae1c2d8a87a423692a264cada744ea074a81d829591152e4a88b03c818d1a846ac074 ++
      wordBlock 18 12 0x86d921ba40a40a1b610644c191a0646c22660ae90499512b3a942b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h29 : BetaIrreducible6Modes.m3324.check models[3]! input29=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

theorem span3324 : BetaIrreducible6Modes.m3324.Ranked models[3]! BetaPrefixes.p331 1 31 :=
  (((((ModeRow.Ranked.leaf (j:=1) (ids:=BetaPrefixes.p331) input0 (by decide +kernel) h0).append ((ModeRow.Ranked.leaf (j:=2) (ids:=BetaPrefixes.p331) input1 (by decide +kernel) h1).append (ModeRow.Ranked.leaf (j:=3) (ids:=BetaPrefixes.p331) input2 (by decide +kernel) h2))).append (((ModeRow.Ranked.leaf (j:=4) (ids:=BetaPrefixes.p331) input3 (by decide +kernel) h3).append (ModeRow.Ranked.leaf (j:=5) (ids:=BetaPrefixes.p331) input4 (by decide +kernel) h4)).append ((ModeRow.Ranked.leaf (j:=6) (ids:=BetaPrefixes.p331) input5 (by decide +kernel) h5).append (ModeRow.Ranked.leaf (j:=7) (ids:=BetaPrefixes.p331) input6 (by decide +kernel) h6)))).append ((((ModeRow.Ranked.leaf (j:=8) (ids:=BetaPrefixes.p331) input7 (by decide +kernel) h7).append (ModeRow.Ranked.leaf (j:=9) (ids:=BetaPrefixes.p331) input8 (by decide +kernel) h8)).append ((ModeRow.Ranked.leaf (j:=10) (ids:=BetaPrefixes.p331) input9 (by decide +kernel) h9).append (ModeRow.Ranked.leaf (j:=11) (ids:=BetaPrefixes.p331) input10 (by decide +kernel) h10))).append (((ModeRow.Ranked.leaf (j:=12) (ids:=BetaPrefixes.p331) input11 (by decide +kernel) h11).append (ModeRow.Ranked.leaf (j:=13) (ids:=BetaPrefixes.p331) input12 (by decide +kernel) h12)).append ((ModeRow.Ranked.leaf (j:=14) (ids:=BetaPrefixes.p331) input13 (by decide +kernel) h13).append (ModeRow.Ranked.leaf (j:=15) (ids:=BetaPrefixes.p331) input14 (by decide +kernel) h14))))).append ((((ModeRow.Ranked.leaf (j:=16) (ids:=BetaPrefixes.p331) input15 (by decide +kernel) h15).append ((ModeRow.Ranked.leaf (j:=17) (ids:=BetaPrefixes.p331) input16 (by decide +kernel) h16).append (ModeRow.Ranked.leaf (j:=18) (ids:=BetaPrefixes.p331) input17 (by decide +kernel) h17))).append (((ModeRow.Ranked.leaf (j:=19) (ids:=BetaPrefixes.p331) input18 (by decide +kernel) h18).append (ModeRow.Ranked.leaf (j:=20) (ids:=BetaPrefixes.p331) input19 (by decide +kernel) h19)).append ((ModeRow.Ranked.leaf (j:=21) (ids:=BetaPrefixes.p331) input20 (by decide +kernel) h20).append (ModeRow.Ranked.leaf (j:=22) (ids:=BetaPrefixes.p331) input21 (by decide +kernel) h21)))).append ((((ModeRow.Ranked.leaf (j:=23) (ids:=BetaPrefixes.p331) input22 (by decide +kernel) h22).append (ModeRow.Ranked.leaf (j:=24) (ids:=BetaPrefixes.p331) input23 (by decide +kernel) h23)).append ((ModeRow.Ranked.leaf (j:=25) (ids:=BetaPrefixes.p331) input24 (by decide +kernel) h24).append (ModeRow.Ranked.leaf (j:=26) (ids:=BetaPrefixes.p331) input25 (by decide +kernel) h25))).append (((ModeRow.Ranked.leaf (j:=27) (ids:=BetaPrefixes.p331) input26 (by decide +kernel) h26).append (ModeRow.Ranked.leaf (j:=28) (ids:=BetaPrefixes.p331) input27 (by decide +kernel) h27)).append ((ModeRow.Ranked.leaf (j:=29) (ids:=BetaPrefixes.p331) input28 (by decide +kernel) h28).append (ModeRow.Ranked.leaf (j:=30) (ids:=BetaPrefixes.p331) input29 (by decide +kernel) h29))))))


end Seven.GateBits.BetaIrreducible6Rows10
