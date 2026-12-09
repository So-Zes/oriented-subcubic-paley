module

public import Draft.Core.GateRowsData.Suffix32111
public import Draft.Core.GateRankedSpan
public import Draft.Core.GateRowsData.BetaIrreducible8Modes
public import Draft.Core.GateRowsData.BetaPrefixLists

@[expose] public section

/-! # Scalar-representative centre-word blocks -/

namespace Seven.GateBits.BetaIrreducible8Rows15

def input0 : Chunk := ⟨18,
      wordBlock 18 55 0x291aaab6b52da566649999566981a81d6aa21ab59a446e9440a734a9d13a8076a4c9a9402ada5b00cec4c9b344d186046199271866199a085728ae9513b040ac510458b92870520ad494b5352da1a56a9c1c87072221c9aa729c2a460a91c2a518b11c1281d519c1ca884587928604b0d54c3366aa1a9a5a5442ccf2⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h0 : BetaIrreducible8Modes.m1110.check models[3]! input0=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input1 : Chunk := ⟨19,
      wordBlock 18 60 0x51d254daa661019a66681d9a8816a999aa886aa25ab186ae91c033701d9cb4ba407a902ea734a9d12a76b2a0f6a9326ac64b00aec033b03dac11bb10aec4c9b36a91860471d1275c64119986066ea9aaa9a411a9513b040ec510b144eccf14a1c148335252d98a866e51a870721c1c888729c2a470a9462c470b332991ac49d65286066aa29510 ++
      wordBlock 18 8 0x45e4accd153525a888a819119104a4612d64⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h1 : BetaIrreducible8Modes.m1110.check models[3]! input1=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input2 : Chunk := ⟨20,
      wordBlock 18 60 0xb334526646a235aa817052dc192720cd1d105256d91aa646b59992686b5a81d6a991ca89a446e9440a51129500a71929ca8a734a9daca8076a035ab696c033b046ecca8b344d275c66ea9a085a5652c102b14412761520ad48335252d4d4b66e51a1a5a9182a470a9462ad18b11c1281d4b181c1aa45d7127594b0d52c70530cd9baca5442cc70 ++
      wordBlock 18 5 0x118d251b259912a46aa9daa⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h2 : BetaIrreducible8Modes.m1110.check models[3]! input2=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input3 : Chunk := ⟨21,
      wordBlock 18 60 0x53441ca33a907529184b69546ca530b59846666499a606a205aa886aa25ab6172101c99272d2e9500a71829daca9326a500ab696c42bb1326c503b3441186649c61286666181a866728ae9513a71d2c510458b9182e4b075494b6a1c1c87072221c9aa729c29518a7462a518ab462c470499c1aa6072a22ac604587928604b0d54c7066aa29510⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h3 : BetaIrreducible8Modes.m1110.check models[3]! input3=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input4 : Chunk := ⟨22,
      wordBlock 18 60 0xb33454d494644129184b5914749536a9984066981aa886aa25ab1872d2e902ea511a9c64a76b2a01da80d6a500b03c6c4c9b133ac503b36a9161d461811c7449d71986066ea9a085a71d2c513b33c5162e520ad48335252d98a866e51a1a56a1c1c87072221ca70a5462a460a9462c470498d5ca8845879261d49d65286066eb1cbaaa535a9510⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h4 : BetaIrreducible8Modes.m1110.check models[3]! input4=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input5 : Chunk := ⟨23,
      wordBlock 18 60 0xb044eccc94b6954daa646a9999266655a01d682b5a81d6a991aa896ad65c033702b5ca89a446a911ba71929d12a744e9daca8076a035a846eac64ab696c033b344acd1346181261e49d7128664b1d19860661999baa682169c74b040eccf1458b91d5c49d85482b5252d4d4b66e51c87072221181e499c1281d519c14c2b4587928606a181a9a5 ++
      wordBlock 18 7 0x2cc896ad7291aab32a6ccad45999c14b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h5 : BetaIrreducible8Modes.m1110.check models[3]! input5=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input6 : Chunk := ⟨24,
      wordBlock 18 58 0x476a9a15c6ad72adad7052d2da5646a9999266999a076686b5aa886ac61ab59a40ba911aa446e9cd2a744a9d13a8076a074ab696c033b10aec4c9b344d18604b0cd9046661829046a544ec102b14412c1d520cd494b5352d98a866e51a870721c1c888726aaa460a91c2a518b11c1281d530ad91ac72a2128604b0d54c336a6969510⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h6 : BetaIrreducible8Modes.m1110.check models[3]! input6=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input7 : Chunk := ⟨25,
      wordBlock 18 60 0x535269460a8192a41db33251c60499d146ca51bc94749536a9902e66999a0766a999aa896ad65aba4700cdc07672a25cb4ba40ba911ba51129c60a76b2a074a9102ada5b00aec033b1222cca8b3442cd1249d714c35641119baa6aaa69046a71d2c103b144127614b0759b94a54629d18a9182a518ab4612c60646b127594b0d54c7072eaa9510 ++
      wordBlock 18 11 0x2ac8d45b49171245e4946c951bc5ab5c51c691d18499912764⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h7 : BetaIrreducible8Modes.m1110.check models[3]! input7=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input8 : Chunk := ⟨26,
      wordBlock 18 60 0x666a9a08d6a235c0897052dc833a419aa1a545b59195b47441495b646a991ad66649a81d700cdc0767264a902ea446e942ea511a9c60a72a29d13a76b2a076a9402ada5b03c6c4a8b344d161d4a58d9046a71d2c102b1441162e520cd494b5352da1a5a7462a460a9462ad18b032926354a0752c60530ae9d104987527594b1c14c706a696cc70 ++
      wordBlock 18 3 0x146c96644ac4d1⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h8 : BetaIrreducible8Modes.m1110.check models[3]! input8=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input9 : Chunk := ⟨27,
      wordBlock 18 60 0xb16b547aa68235a88870225ca33a51da94f6a91daa5a5b13c6c4f64a07946ca51d254840640b990ad66441999266999a01d686b5a8406a461aa646a999c033706b5c99272d2e902ea446e91aca511aa01da81daa11bb00cec4c9458751718461999046661819a2e728aec103458b9182e499812870646519b94721c1c888498d546704987694d6 ++
      wordBlock 18 9 0x1ab4c51b25471068571ab5ca9236a5adb1226c4ad⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h9 : BetaIrreducible8Modes.m1110.check models[3]! input9=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input10 : Chunk := ⟨42,
      wordBlock 18 60 0x8b2169066a444a9466a8192a066a9076cd03b346c12f60656c199208bd82363096b4295b1152445ad1256e12f6872b61cd288bda2cad90bda4b4b932b6911ba46b29d12a744ea074a9326ada5b01dac0f1b046ac4c9b334acd12b344c15950a58e2c33a4112904604eb0255912328494b848ba12d68b07690d6908cc14d60a6964a2b930ce4cf2 ++
      wordBlock 18 14 0xa823412660923623a48ad722b648ae90234ca8216c4d1066a829ad113c62af6⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h10 : BetaIrreducible8Modes.m1110.check models[3]! input10=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input11 : Chunk := ⟨43,
      wordBlock 18 60 0x121c22af692bda9066a5192a41d052a0199208d902918112a045ad84a0222f692d2e4cada72a2ada5b00aec440b1222cca8b3440286088a369044a411a9c74b040ec51004d70139404eb025a5123ca12a884b5a1ad6888762c1d928ce90d6a5462a460a9462ad18b11c015ac0635823a5872a22235908ce4ca810d2e1a2e8b0d64288a5442cc70 ++
      wordBlock 18 3 0x2470095704470⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h11 : BetaIrreducible8Modes.m1110.check models[3]! input11=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input12 : Chunk := ⟨44,
      wordBlock 18 60 0x92bc69066064401918089c02364109c045ad1256e12808aa224235932b6901ea40ba9ca8a76b2a01da9402ada5b03c6c0f6b10aec4c9b133ac503b32a2cd100a182228890a364c35a411a9c74b1440135c04eb0155c093c425590958428f11252e221d8abc62c1da435aa460a91c2a518ab46023a51152e1ca80535a1aa890a2294d6a5442cc70 ++
      wordBlock 18 6 0x849824b5b06180255c0a32448f1⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h12 : BetaIrreducible8Modes.m1110.check models[3]! input12=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input13 : Chunk := ⟨45,
      wordBlock 18 60 0x122a2221ea419a9466a7112a1a5a9076c0c9b3326cd1a0664825ad0a46042701152445ad1264a128084bda1b5c8734a223688982228088bda2a89909c24a89936aa902ea41da942ea744a9daca8076a035ab192cd12056561bac88a224aa9933c69046a71d2ccf1093c425590969448ca84aa212d6a435accca0635842f292b2814d690a224cf2 ++
      wordBlock 18 17 0x2a08d092362b648ae922d64a80b6cca9b3346a081b134414f6062a019aa08c602870113c44870⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h13 : BetaIrreducible8Modes.m1110.check models[3]! input13=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input14 : Chunk := ⟨46,
      wordBlock 18 60 0xa51829d1ba8696cd1b052a0191806648199508980227084a021cad88a022a608aa222b618b2b62da5909c2911ba510294a8a734a9d12a744ea01dab696c4c9b334a1a2b88a22c103b144c25590a3c4494b126aa121e848ba12d68abc62c1d928ce4ccaa5462a460a91c2a4f1a9462c470b332842f21152e4c2b0a6961aa890a224a2b930ce4cf2 ++
      wordBlock 18 10 0x92221b5b04ea818f6066a823181232448f192bc690d2⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h14 : BetaIrreducible8Modes.m1110.check models[3]! input14=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input15 : Chunk := ⟨47,
      wordBlock 18 60 0x6182c4d108d7048f18b2069066a819ac113052a0195b08e90291810bd844a81256e1b5c8734a2a1e8aa22902ea52a29d12a76b2a0f6a9102a4c9a9402ac64b10aec440b1326cdaa0a18042ce933c69044a544eac74b144eccf104b5813ac0958428f18487a122e84b5a1ad6928ce4af2a9182a5180a564454b908cc434b86aa24aa8a5442ccf2 ++
      wordBlock 18 5 0x248888e92ada4b32a6ccd1⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h15 : BetaIrreducible8Modes.m1110.check models[3]! input15=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input16 : Chunk := ⟨48,
      wordBlock 18 60 0x66482364109c044881256e128086d721cd288e962b598ad86427092b269440a51129c60a72a29d13a76b2a01db00aec033b1222cd1386eb2228888a362aa990a364baa933c6c103b1442ccf104d70139404eb048ca123c8494b126aa12a8888762c1d92bca4c88a7462a470a9462ad18056b023a5872a24ca80565029a58b0d62cf190a229510 ++
      wordBlock 18 10 0x8498291aa08c60255c8b23690d2a5182ccc9052a018d2⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h16 : BetaIrreducible8Modes.m1110.check models[3]! input16=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input17 : Chunk := ⟨49,
      wordBlock 18 60 0x123c61a8092bc69460a907414a806648227008d902918109c22a88a51029444a71829c64a72a2ada5b10aec4c9b140ecca8b34402860868ae228db144c135c04eb0155c093c425590969428f11232848f21252c49aa8487a12d6888762c1d928cea470a93c6a518ab462c470056b018d608e94454b888d64a88ab1821aa88b0d64288a5442cc70 ++
      wordBlock 18 3 0x24b5b04ea8255c⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h17 : BetaIrreducible8Modes.m1110.check models[3]! input17=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input18 : Chunk := ⟨50,
      wordBlock 18 60 0x8ae929daab32a6ccd106182c4d1121c048f1a419aa066a8696a41d0644019180656c25ad0a46045ad1256e1a1b86d721cd28a86e2a88a407a90f6a52a29c64a744a9daca8076a440a9326ac64b03c6c503b33482860868ae4cf1a411aac74b33c425a50a3c4494b928ce4af2a9460454b92a224aca05358296186aa22cf1928ae4aa8a535accf2 ++
      wordBlock 18 4 0xa8234248d8ad722b64⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h18 : BetaIrreducible8Modes.m1110.check models[3]! input18=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input19 : Chunk := ⟨51,
      wordBlock 18 60 0x66aa1ad28b23690d2a444a9113a8696c113b3326cd1b04bd819180656c19920665422f60a46042701256e128084bda1c2b888da22808ab262b598b2b6427090a024a8992b26911aa446e9c64a744a9d13a76b2a01da80d6a11bab192c02b0a58e1bac88a224aa9933c6ac74b040eccf11252c49aa84aa212d68b0764acab03c829a590a224cf2 ++
      wordBlock 18 9 0x2a08d1244e2b5c8ad922ba4933461baa04ea818a8⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h19 : BetaIrreducible8Modes.m1110.check models[3]! input19=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input20 : Chunk := ⟨52,
      wordBlock 18 60 0x8d7048c9123c62c8d92bc69066a8192cd1b052a0195b0664823640a46212f686d722a608aa222b618b2b6911ba46b294a8a744a9d13a8076a074a846ea440ab696c11bb1326cd13b36aa9044a411ac102b144c24f10a3c448ca123ca122e84b5a1ad68b07690d6a9462c4701152e423392a224c2b0a58429a5868ba1aa8928ae4aa8930ce4cf2 ++
      wordBlock 18 5 0x24ad1a823424888ad72c4d1⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h20 : BetaIrreducible8Modes.m1110.check models[3]! input20=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input21 : Chunk := ⟨53,
      wordBlock 18 59 0x12668b590255c8b2369066a907412f6052a022f608d90427010bd84488116b612808ad662b6190bda4ac99334a9ca8a81dac02bb1222cd10b36aa22888aaa64cf1a4112c103b1442ccf104b58135c04e5025a584b5a1ad68887690d6a54629d18a91c2a518ab462c470b332823a58687a1ca892b2a4ca8ab180434b868ba4288933ca9510⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h21 : BetaIrreducible8Modes.m1110.check models[3]! input21=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input22 : Chunk := ⟨54,
      wordBlock 18 60 0x8b2369066a907418d206648227008d9042701256e4235909c2901ea50ba9c60a72a29cd2a81dac02bb03c6c4c9b344c296388a22228d8b0ce428da411ac103b1440135c04e5013ac0557024f10956448f21252c49aa84aa2221d8b0764c88a54629d18a9182a518ab462c0cab11c015ac08e961ca8932a2ac600535829a58b0d64288a5442cc70 ++
      wordBlock 18 5 0x24d5b8498023180957044f1⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h22 : BetaIrreducible8Modes.m1110.check models[3]! input22=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input23 : Chunk := ⟨55,
      wordBlock 18 60 0x62a019aa08c602870113c44870122a21af686e522af6a419a9466a8192a066a8696a41da919ac113056b419180664823a40a4604549116b448d284bda1b5c88a0222f68a87a4b4ba446e91aca81d2a076b00aec076b03c6c11bb1326c4ce05654286088a229044b040c25a584b5a1ad690aa24a33a435842f2908cc14d610d2e1a2e90a224a2b ++
      wordBlock 18 9 0x248d124422b648ae92a48db02a6c4a908d3013aa⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h23 : BetaIrreducible8Modes.m1110.check models[3]! input23=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input24 : Chunk := ⟨98,
      wordBlock 18 60 0xb11db122ec4b5b131bc8237431bd0d6d91aa666499a6466999a01d6a075aa6672649cb4ba40ba90f6a446a911ba50ba9446a744a9d13a81daa11ba9326ada5b03c6c4c9b30aecd13c40bb111ac446f1364c5b5b2035c82b7211bc85732364c9a372749d00cf4233d1a359a2e68215ca2bb30cf261d726aaa4f1b332b135cc9d85a9a5a535b434b ++
      wordBlock 18 12 0xb12271266c8991a8ad6a6b5c833722b69476a53daa41da91dac113⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h24 : BetaIrreducible8Modes.m1110.check models[3]! input24=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input25 : Chunk := ⟨99,
      wordBlock 18 60 0x7052ea41dd0d6d99926ae91cb4ba71829daca83daa500ab696c0f6c40bb16d6c88d72285c8d8f2364c9a234033d056f4233d0c0b46cad1bcb4710d1c499046661999a2e6a199ca2ba411a9594ab0d6c510c587b22886a1c1c87072221c8a8a435a9518a7462a518ab462c470c4aa31310c4d7316a8c8c63414ba7442ac6066eb1a860b31c34288 ++
      wordBlock 18 3 0x1cb5bab6b6cdad⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h25 : BetaIrreducible8Modes.m1110.check models[3]! input25=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input26 : Chunk := ⟨101,
      wordBlock 18 57 0x1cb496a222a41da9697431066d71a01d6ad65aba4706b5c992a50ba9d94a76b2ac64b03c6c0f6b1326cd12c5b5b2635d02b74670d1a3746f2d1c434712d1d259860661999baa68215a866a411a9c74b33c72288c9d73471a662a1a870721c1c888722a290d6b332b12a8c4c4316a8c858742a866eb1a860a535accf2c9d674288⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h26 : BetaIrreducible8Modes.m1110.check models[3]! input26=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input27 : Chunk := ⟨105,
      wordBlock 18 60 0x720cea41dc48b9999266981aa886aa25ab5972649cb4ba51129c60a71929d94a76b2a4c9ab696c42bb1326cd10c5b5b2285c8d932688d0c0b46cad1bcb4710d1c4998606a199aaa9ab0d7161ec8a2198a86a1c1aa70721c1c888726a9ca70a54629d18a93c6a518ab462c470c4aa3135cc5aa32318d0aa346a872a22ac60c5c41a860a54434288 ++
      wordBlock 18 3 0x19b5bb36b726f6⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h27 : BetaIrreducible8Modes.m1110.check models[3]! input27=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input28 : Chunk := ⟨106,
      wordBlock 18 59 0x346d16a222a5a5661019a606aa21ab596ae91c84072d2e902ea50ba9daca9402ac64b03c6c0f6b10aec4c9c5b5b1712c80772035c9a3740a9d02b7468dd1b2b46f2d1c4b4749661819baa68215a961a411a9513a71d2c513b33c7171ac9d7198a86a1c1aa70721c1c888729c290d6a9462c47072a219aa866eb1a860a535accf2c5d732759⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h28 : BetaIrreducible8Modes.m1110.check models[3]! input28=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input29 : Chunk := ⟨108,
      wordBlock 18 60 0xa518312d6c8d73435b666499a666a075aa666aa21ab186ad65aba472d2e902ea46b29cd2a744aa01dab696c42bb1326cd13c40bb111ac446f1364c807720adc8d8f2364d00af4033d02b7423366181a085a411a9513ab0d6cc33662a1a1a56a1c1aa70721c1c888726a9ca70a435aa460a91c2a518b11c2ccca6a981c1aa66eb29510b33cb434b ++
      wordBlock 18 2 0xab6b712f6⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h29 : BetaIrreducible8Modes.m1110.check models[3]! input29=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

theorem span1110 : BetaIrreducible8Modes.m1110.Ranked models[3]! BetaPrefixes.p331 10 40 :=
  (((((ModeRow.Ranked.leaf (j:=10) (ids:=BetaPrefixes.p331) input0 (by decide +kernel) h0).append ((ModeRow.Ranked.leaf (j:=11) (ids:=BetaPrefixes.p331) input1 (by decide +kernel) h1).append (ModeRow.Ranked.leaf (j:=12) (ids:=BetaPrefixes.p331) input2 (by decide +kernel) h2))).append (((ModeRow.Ranked.leaf (j:=13) (ids:=BetaPrefixes.p331) input3 (by decide +kernel) h3).append (ModeRow.Ranked.leaf (j:=14) (ids:=BetaPrefixes.p331) input4 (by decide +kernel) h4)).append ((ModeRow.Ranked.leaf (j:=15) (ids:=BetaPrefixes.p331) input5 (by decide +kernel) h5).append (ModeRow.Ranked.leaf (j:=16) (ids:=BetaPrefixes.p331) input6 (by decide +kernel) h6)))).append ((((ModeRow.Ranked.leaf (j:=17) (ids:=BetaPrefixes.p331) input7 (by decide +kernel) h7).append (ModeRow.Ranked.leaf (j:=18) (ids:=BetaPrefixes.p331) input8 (by decide +kernel) h8)).append ((ModeRow.Ranked.leaf (j:=19) (ids:=BetaPrefixes.p331) input9 (by decide +kernel) h9).append (ModeRow.Ranked.leaf (j:=20) (ids:=BetaPrefixes.p331) input10 (by decide +kernel) h10))).append (((ModeRow.Ranked.leaf (j:=21) (ids:=BetaPrefixes.p331) input11 (by decide +kernel) h11).append (ModeRow.Ranked.leaf (j:=22) (ids:=BetaPrefixes.p331) input12 (by decide +kernel) h12)).append ((ModeRow.Ranked.leaf (j:=23) (ids:=BetaPrefixes.p331) input13 (by decide +kernel) h13).append (ModeRow.Ranked.leaf (j:=24) (ids:=BetaPrefixes.p331) input14 (by decide +kernel) h14))))).append ((((ModeRow.Ranked.leaf (j:=25) (ids:=BetaPrefixes.p331) input15 (by decide +kernel) h15).append ((ModeRow.Ranked.leaf (j:=26) (ids:=BetaPrefixes.p331) input16 (by decide +kernel) h16).append (ModeRow.Ranked.leaf (j:=27) (ids:=BetaPrefixes.p331) input17 (by decide +kernel) h17))).append (((ModeRow.Ranked.leaf (j:=28) (ids:=BetaPrefixes.p331) input18 (by decide +kernel) h18).append (ModeRow.Ranked.leaf (j:=29) (ids:=BetaPrefixes.p331) input19 (by decide +kernel) h19)).append ((ModeRow.Ranked.leaf (j:=30) (ids:=BetaPrefixes.p331) input20 (by decide +kernel) h20).append (ModeRow.Ranked.leaf (j:=31) (ids:=BetaPrefixes.p331) input21 (by decide +kernel) h21)))).append ((((ModeRow.Ranked.leaf (j:=32) (ids:=BetaPrefixes.p331) input22 (by decide +kernel) h22).append (ModeRow.Ranked.leaf (j:=33) (ids:=BetaPrefixes.p331) input23 (by decide +kernel) h23)).append ((ModeRow.Ranked.leaf (j:=34) (ids:=BetaPrefixes.p331) input24 (by decide +kernel) h24).append (ModeRow.Ranked.leaf (j:=35) (ids:=BetaPrefixes.p331) input25 (by decide +kernel) h25))).append (((ModeRow.Ranked.leaf (j:=36) (ids:=BetaPrefixes.p331) input26 (by decide +kernel) h26).append (ModeRow.Ranked.leaf (j:=37) (ids:=BetaPrefixes.p331) input27 (by decide +kernel) h27)).append ((ModeRow.Ranked.leaf (j:=38) (ids:=BetaPrefixes.p331) input28 (by decide +kernel) h28).append (ModeRow.Ranked.leaf (j:=39) (ids:=BetaPrefixes.p331) input29 (by decide +kernel) h29))))))


end Seven.GateBits.BetaIrreducible8Rows15
