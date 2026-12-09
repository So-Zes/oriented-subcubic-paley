module

public import Draft.Core.GateRowsData.Suffix22211
public import Draft.Core.GateRankedSpan
public import Draft.Core.GateRowsData.BetaIrreducible1Modes
public import Draft.Core.GateRowsData.BetaPrefixLists

@[expose] public section

/-! # Scalar-representative centre-word blocks -/

namespace Seven.GateBits.BetaIrreducible1Rows5

def input0 : Chunk := ⟨8,
      wordBlock 18 60 0x6d641bac09bc82da212d304dac8587a16d189bcb14a9c8217291ad040f4b4c04b58135c04eb015ad0656c22f609564256109694295b10bd84549116b448ca123ca121e84aa21a1b872b61cd28b07642f6928cf10adc456f12a8c5c4b215bc8d932761d02b44bac0556443ac868ae1ad1930d716a9928ac14d10a688434c86aa71759c9c6b434c ++
      wordBlock 18 60 0xd2c4c4b9406e901da4c92234910c458f1b13d14401d5c8807a20f689076403591bdb2518cad8f4113d123744a9d12b74702d22a0196308b38435c116561a8188b3a261e8b32b1103c5d87270205b581b5c076b046ca12d2c4daa85b5a203589bc62ac991b2a4cd2c4d9314a8c64431b5cc9d272b61d1c4819aa08d7044f192bc71113c8d73408d⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h0 : BetaIrreducible1Modes.m2646.check models[3]! input0=true := by
  apply ModeRow.check_shared (columns := Suffix22211.fits)
  all_goals decide +kernel

def input1 : Chunk := ⟨10,
      wordBlock 18 60 0xc8d73408d2a468ada2336b1427452d3314a9c82172288ca46b4103d2d3095ad258b8979229074a43529460a5a5298d8ab1b316b4ca33458b9195b470b51d5c499d92d64520cd48705252f10adc456f12a8c4c431318c4d732364d02b747492a68b1aa9256552963530d54d4cc5aa4961e26eb128604b0d7275929c68cbac531d31759c9c6b434c ++
      wordBlock 18 60 0x3264b2488cad274912266a92066c458c9913266489daa28078c035300d9102b44879201e480cd2266489d9402ec644b208dc95672561c9a0726a9d12a74549d1c08c59532e5117614658d4c44c42172103d2aa4902e26e90ada531e48cdaa44079102e461011b5c47591203549d252b594ad854b4bc4d932749cad67471226c4cc435460af1113 ++
      wordBlock 18 1 0x31561⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h1 : BetaIrreducible1Modes.m2646.check models[3]! input1=true := by
  apply ModeRow.check_shared (columns := Suffix22211.fits)
  all_goals decide +kernel

def input2 : Chunk := ⟨14,
      wordBlock 18 60 0x561c1694b8caa252d62c0acb9032e688d10338078ebac4c119503555d65601e58919634c8c0ae3cf2940d654859534660852dc08b7a22dea8d50035e48da3336c4cdb9439400e7024d99937614e1013d64561015c4459d256c445b5316d5c8ca023a8194a025a8196b4662809ab266c8d9b328bb035991a5c852e8acd5954e58d661e970d662ce ++
      wordBlock 18 41 0xb833588ba541d34074e02e4c0cd501d8c0ce602e3a400e9033b40952405491a34808d21636812e8cce103398b9504657075662e8c2163a3397074bda2396b4e9024c99957495656d6b4c8cbda3cd295b46648d2d694e5183ac0d5646⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h2 : BetaIrreducible1Modes.m2646.check models[3]! input2=true := by
  apply ModeRow.check_shared (columns := Suffix22211.fits)
  all_goals decide +kernel

def input3 : Chunk := ⟨15,
      wordBlock 18 60 0x55d65596358d31dd9578919e9a27aeb2b4d1af3cae71a4d91936664dd853d64559d95833561015c4459d2568405a56d6c1d5b1116d4c6e201bba4741d9d88076649da4476a05db9478236b066ad402d113b53c6dd12b9402ec44bb329d595b8b3966466c215b86074656d046b5442e0ce571d1b0466e689baa978216d4d14e58d661e7811ab103 ++
      wordBlock 18 41 0x13a33588b95b5badbc6b6f26d696d2d6b4c41303354901b4857a6aab300ad3c6b702b491ad91057075662e54911b2666d205d48176a25e48dac3dabd12b446ed244b5b46e244b9b2aec644f111694b761c1e888ad182e5184c0ad3b63⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h3 : BetaIrreducible1Modes.m2646.check models[3]! input3=true := by
  apply ModeRow.check_shared (columns := Suffix22211.fits)
  all_goals decide +kernel

def input4 : Chunk := ⟨17,
      wordBlock 18 60 0x9b2b6b0f6af44ad11bb5b46d6f1b640ee6ca0d69632a894b5832ce0ed8c534c1965466ce8f3ca50359807a608599b3ab4d1ae40ebcf2b9b3ae71a0d584539416648635c1a32a32808ea06528096a065ad19b236b066ad402d500b9402ec44bb32aed029987a5c8598a22d046b5442e0ce0e68854d118d303963156563a2b970d662ceac40ee046 ++
      wordBlock 18 45 0x2662e16d7236f6982b6b6f1adbc857591aeb2501d980b8535c16e5063ac1a6aa34858da065681ac982b4f1ad99ab702b491ad900b6442e900ba40c3bac8c2163a3394a225c1d9a8aeb860b934453a415b4456f11656c5d94196b46b4c940ce56d19686e66ca⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h4 : BetaIrreducible1Modes.m2646.check models[3]! input4=true := by
  apply ModeRow.check_shared (columns := Suffix22211.fits)
  all_goals decide +kernel

def input5 : Chunk := ⟨21,
      wordBlock 18 60 0xb51c2e518ccaa35310d8c61d48577655ebacaf3cae246b9b3b3b63d5d65b1ad6ee91d88076649da44769d1db9478235e880ad402bd02b43dadd12b9326e500bb112eccabb46b3300ccd933681cdaa73761d4c03615bd9d25d595b8b3b39636e181d195b5442e0cecc58f62886e689baa9b5346dc74d8d33671a74215e046ac40ee046cc40f5085 ++
      wordBlock 18 47 0x1ed957b6b2b6ceadbcb5b59d6d8db5a5b4b5b694b6d215e9aa7b236b260ad3c6b666b491b3485d4d735910d6c4f6488da40db0766c919bdaa76a25e1ad78911e992ac3dab4c9b446ed4c9b5bc6d903bb1933712d456f5364d640f60add9217691adad71b8a8761c2b460⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h5 : BetaIrreducible1Modes.m2646.check models[3]! input5=true := by
  apply ModeRow.check_shared (columns := Suffix22211.fits)
  all_goals decide +kernel

def input6 : Chunk := ⟨22,
      wordBlock 18 60 0x14b5a32a894b5a6a81d4c43614b0cb3834d10ed8c534c19b3869a28cb3a3cf2940d654859807a66cece40f3b63d4d335485d5d6433a40d58439aa153c4599218d7068ca1a56e32808f2b6528096a065ad196bc66c1d9b32b3300cda073702cdd875113d8c025c85cc58f61030e688634c8eaa75103d821439631565462ce970d662cecc40f5085 ++
      wordBlock 18 54 0x998b85b591b6a86dac8c3da36f6d6d7368881aeb2602e0d3c437a216e5069aa1b53234808d2166480992073500d4d735900d64436500da4036903156963a33970766a2bcc44f55100f6885d94196b466ca1ad3232f69520656d19686e648d9b2b66cd2cdc4b5364d52075749d8d936485d92376b4cdad7035a5⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h6 : BetaIrreducible1Modes.m2646.check models[3]! input6=true := by
  apply ModeRow.check_shared (columns := Suffix22211.fits)
  all_goals decide +kernel

def input7 : Chunk := ⟨24,
      wordBlock 18 60 0x37654ebac4c119503555d655963580796246ceaa73b63d4d335485d5d64b5002d6b4b7aa358d8d79236c0cdb1336e50e50039c08eb1b4d8b936464dd8538404f0b53d64559d958405711168405b1116d4c5b5733300cdc0b3761d444f608dd8c036702d9d2560462ec0cd5104e1833163d8a20e71ad440f6085d8d30ba2b356553963cc40f5085 ++
      wordBlock 18 58 0xd6460edaa4c1db5b59d6d70e02e4c0cd501d580b8bd0236440e9003a40ced0254919527656913535cd64435a81d922369032e8cce62e4f0d5504657075662ed4234b6362e408bda2340ccdba43a409302e4d9d9601d5ad3334a9ced875364d5d275913d9237691adad336b5c2d694e518561c1694bccaa35310d852cb9032e688d035⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h7 : BetaIrreducible1Modes.m2646.check models[3]! input7=true := by
  apply ModeRow.check_shared (columns := Suffix22211.fits)
  all_goals decide +kernel

def input8 : Chunk := ⟨0,
      wordBlock 18 60 0x4a4694dac86d6622888b68a4274256b4962e25c48979226e50a41d290d4a51829694ab1b2ae90c5ad328cd162e4656d1d5c499d9295b4b0752c644b5914749520ad48335252e121e848ba12a884b5a1cd288bda2c1d90bda4a3392a264ac9268aca61e498794c35868ae4c3525440961e26eb127594a1812c3590a224a2b933c8cbac45d662cf2 ++
      wordBlock 18 56 0x253c529aa90d70a6895344a1a64313c519aa88d709b6129b2926ca536521b6193650c59532e5117614658e22ce8b328950025b58a50031c48c792471911d6449bc527494a1012da5521021280876522a898ab26428092d2e4cd2936a89b132a8ccc435460ad2666518ba1c1d8887a4c8d252a4a6f231440cb4c45b451860⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h8 : BetaIrreducible1Modes.m1188.check models[3]! input8=true := by
  apply ModeRow.check_shared (columns := Suffix22211.fits)
  all_goals decide +kernel

def input9 : Chunk := ⟨1,
      wordBlock 18 60 0xa746ac0ceb13c516d149bc9291a4b689904666d65a0856a469ca2b72d329046a52a69c74ab68ac103b1442cdac458b9195b470b526764a06d28704a56d4676521c190ad66649aba4702b5c1ad721c1c888726a9ca89a5462a460a93c6a518b3329271a498794c3553531ca7472aa6ad1a4b0d59bac6a182951045d659aa96a68a94d1ab3cacc74 ++
      wordBlock 18 60 0x51e494d92a9225c19549b299b61a5206cd9445e491daa523299913720cdca33a40ae91ada807aa41db00d6c48db1462c5adb32b6cd0245d85196366a05c04672e52acca45b591910476511dac4b69546f2536a9901e664619a64680d5aa896ad65ab6172649cb4ba71929d94a76b2a4c9ab696c500b3449182b49999462e64655a066702369113 ++
      wordBlock 18 1 0x14712⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h9 : BetaIrreducible1Modes.m1188.check models[3]! input9=true := by
  apply ModeRow.check_shared (columns := Suffix22211.fits)
  all_goals decide +kernel

theorem span2646 : BetaIrreducible1Modes.m2646.Ranked models[3]! BetaPrefixes.p33 4 12 :=
  ((((ModeRow.Ranked.leaf (j:=4) (ids:=BetaPrefixes.p33) input0 (by decide +kernel) h0).append (ModeRow.Ranked.leaf (j:=5) (ids:=BetaPrefixes.p33) input1 (by decide +kernel) h1)).append ((ModeRow.Ranked.leaf (j:=6) (ids:=BetaPrefixes.p33) input2 (by decide +kernel) h2).append (ModeRow.Ranked.leaf (j:=7) (ids:=BetaPrefixes.p33) input3 (by decide +kernel) h3))).append (((ModeRow.Ranked.leaf (j:=8) (ids:=BetaPrefixes.p33) input4 (by decide +kernel) h4).append (ModeRow.Ranked.leaf (j:=9) (ids:=BetaPrefixes.p33) input5 (by decide +kernel) h5)).append ((ModeRow.Ranked.leaf (j:=10) (ids:=BetaPrefixes.p33) input6 (by decide +kernel) h6).append (ModeRow.Ranked.leaf (j:=11) (ids:=BetaPrefixes.p33) input7 (by decide +kernel) h7))))

theorem span1188 : BetaIrreducible1Modes.m1188.Ranked models[3]! BetaPrefixes.p33 0 2 :=
  ((ModeRow.Ranked.leaf (j:=0) (ids:=BetaPrefixes.p33) input8 (by decide +kernel) h8).append (ModeRow.Ranked.leaf (j:=1) (ids:=BetaPrefixes.p33) input9 (by decide +kernel) h9))


end Seven.GateBits.BetaIrreducible1Rows5
