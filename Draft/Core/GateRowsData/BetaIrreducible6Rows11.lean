module

public import Draft.Core.GateRowsData.Suffix32111
public import Draft.Core.GateRankedSpan
public import Draft.Core.GateRowsData.BetaIrreducible6Modes
public import Draft.Core.GateRowsData.BetaPrefixLists

@[expose] public section

/-! # Scalar-representative centre-word blocks -/

namespace Seven.GateBits.BetaIrreducible6Rows11

def input0 : Chunk := ⟨53,
      wordBlock 18 60 0xa80cec48d04d9014a805e5025ad0ad844aca840ba1b5c876b222858ad662d618b6964cd2a40ba94a8a540295aca9bc6ada5b00aec033b1bcacd10b34481b5909bc82ba20b688427486d662aca8ae8a4b4c936b296d1a72a6c274b16b015ad8686e223388bda2a1e908d64a89932b6a074ab19015ac8687a1ca892b2aac60115321cd1a7346c074 ++
      wordBlock 18 14 0x6c6c25000ab261b64a9b242b1a86d864d94a9b282ba412b244ace8ad6ea01e⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h0 : BetaIrreducible6Modes.m3324.check models[3]! input0=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input1 : Chunk := ⟨54,
      wordBlock 18 60 0x90a16468db00d6ccad05b5822600932425491264a102e85b5a226089bc62c60903ca4cd2a40ba96d6a7182a01da9326c488b30aecd10b344acd1305b44291a109d210a9883ca2da2936b290a9a43c694a9a5b46c274b111015ad0656c199206654295b1132444ce116b61c2b870b69cd2a81daa11bab192c0f1b03d815ac08e961ca8ab182a11a ++
      wordBlock 18 14 0x8456e13648856626c9a923419130646c24ce1265610ad84a162364902a640f6⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h1 : BetaIrreducible6Modes.m3324.check models[3]! input1=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input2 : Chunk := ⟨55,
      wordBlock 18 60 0xa40ae98d2a806ea01eb00b6c02e04e901910093242549126484b4b84a02142e86d7220f1898d6402b90a02468892d2e9446a635a9918a8982a4c9b00cec6f2052a416d10a4684274842a614a985b4626f2909d24b4ca42a694a9a9bcaa91ab06b2c274056b4199208bd844ce116b61a1b888ce2a1e908daa074a81d818d610bc823a288bcac074 ++
      wordBlock 18 14 0x6c6c26c9124421b6486e901363064682ba4840ae2ace8ad922ba4900d6448d⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h2 : BetaIrreducible6Modes.m3324.check models[3]! input2=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input3 : Chunk := ⟨98,
      wordBlock 18 60 0x68565a81d6b695c99272d2e91aca50ba9446a5b5aa4c9ab696cd13b36ab102ec4d93268dc9bc740f2d08cf4b4b6456594a96b689cb4ca52a696d1b06b2c274c5b4720f2ca46b4274d2d319992681d9aa646a999aba4701d9c0a9702b6911aa744ea074a81dac076b03c710adc446f211bc8573468d706aaa0f1c457190a9706b2a0f2a846b1159 ++
      wordBlock 18 15 0x19d63b1e572ace6a879c48d72656a266a933b1363c644f26f6d18d746f1669999b5c⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h3 : BetaIrreducible6Modes.m3324.check models[3]! input3=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input4 : Chunk := ⟨99,
      wordBlock 18 60 0x661199a1e669919a6666e91a3a56b181ada5700adc84072649cb4ba56b296d6a5c4298d6a71829c64a9402ada5b00cec270b0bcac6f2b34431300c4d9316d6c88d72285d08cf42f2d0c0b4670d1bcb4710d2d2ea6f2aa46ac444b16b2cdacca46b4274d2d31a0766a991aa66701daa0f6ab193115bc5c4b211bc857191aca74431710d1a21c074 ++
      wordBlock 18 19 0x32acea9b399c60b1c431266a9b29ada471235cdada807aa266b12371285c4d8f201ec899b22f6c99d994a8⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h4 : BetaIrreducible6Modes.m3324.check models[3]! input4=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input5 : Chunk := ⟨101,
      wordBlock 18 60 0xd00d59846669919b5c676b1a1596a101aa8972649cdaaa50ba96d6a5c429918a71929daca8076a4c9b09c2c6cab344b102ec4c031b5cc9a3726f1c9d274270d0bcb4302d1c499159652a59b596ac69ada2736b290f1a5b469ca9a8bcaa6f2aa46b16d1c8bcb291ad19d34b4c701d9c0ad72a26a076b03db1712d02b721596ae8a9cd1c4567474c ++
      wordBlock 18 13 0x19d61cab2ac710c499b1b6473652cd94c6d85c48da899aa4ceb111ac5ad⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h5 : BetaIrreducible6Modes.m3324.check models[3]! input5=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input6 : Chunk := ⟨105,
      wordBlock 18 60 0x656b1981e669819dac689c1a9596aa21aa896b181ada57264a9444a56b296d6a5c429c60a7192a4c9a9402a670aa462ada5b0bcac42bb1102c503b1bcacd10c4a031364c5b5b1918c9a232959cad6742f2d0c0b4710d1c4b4a88d2d2d94a9665659b5968e89a91a709d1cdaca52a698d1b09d2c5acb36b314a9c6d6722f2c9bcb291ad09d3454c ++
      wordBlock 18 20 0x67182c710caa21cd94a9b2b1b616644dc48d716b5cdada899aa2f6a9bdac48dc644f2266c99db2b1bd0bdb46f6⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h6 : BetaIrreducible6Modes.m3324.check models[3]! input6=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input7 : Chunk := ⟨106,
      wordBlock 18 60 0x68075a9596aa25ab6172d2dcdaaa5b5a9c64a8076a4c9a9402a918b10aec488b140ec6cab344acdaac40bb16d6c6d732635c9a272918ca567454bd1bcb4a88d2d2d988166565ab1a6b689cb4c736b290f1a5b469ca9a9bcaada2b36b31959c9bcb2b1ad19d34b4c701d9ca89a81daac64b03db1712d02b7468d6a982a0f1c856590a9a734710a9 ++
      wordBlock 18 19 0x19d61b1e51cd92a92371b64caa21cd9471236a4ceaa46ec035c644f1b1bc83db2b63669819a6466d719dac⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h7 : BetaIrreducible6Modes.m3324.check models[3]! input7=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input8 : Chunk := ⟨108,
      wordBlock 18 60 0x669819a6666d719ba46a215aa886b695c4a872101c99272d2e902ea46b2a4c9a9402ada5b30aeccd2b36ab1364c64432959cad8740f2d0c0f4488d2a234b4b652a5988166565ada272d3294a9a6346c1acb09d314a9c65671b59ca46b4274642b591aa6a991aa66701d9c0ada446e9d13a83dac4c9c456f215b706aac0f2706b2a0f2a846ac074 ++
      wordBlock 18 15 0x19d637244f2a88d244dc995a46b6a01ea899b1363c644f2266c8bdb2303d00d59a1e⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h8 : BetaIrreducible6Modes.m3324.check models[3]! input8=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input9 : Chunk := ⟨112,
      wordBlock 18 60 0xc644f4635d18d813a4093242da5126484b4b136aa102e85b5a26f19334a4daac40bb1364c5b5b2635c9a372749d0c0c14a905b44291a12d3210a9852a616d1c5b47291ad09d34b4c056b418d20656c199508bd8236308d9023a40a56c42f6116b61a1b870ae2233888da22f68a86e2a1e908da42f692b3a4cadc446b111bd1a374749c42a7211a ++
      wordBlock 18 13 0x1d1313657181d136481daa0933a2ace8ae924035902a640ad91a371363⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h9 : BetaIrreducible6Modes.m3324.check models[3]! input9=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input10 : Chunk := ⟨113,
      wordBlock 18 60 0xc89934235d18d81364064401d94112a04b4b840ba16d686d721dac8b6964280c407b1364c52a316d6c88d72688ca4634303d19c34710d1c4b4b4b0a468427488e8a26f2936b32302c9bcb291ad01d3454cd2d3015ad08bd8236410bd845ad8686e1c2d888da22f68a86e2a1e908d64236c446f1712c857015ac08e9442f290bcb468808e88454c ++
      wordBlock 18 16 0xca0781d1009234450086e921c60c60784d9404d8e102b848d62ace8b1922da4c4d8f201e⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h10 : BetaIrreducible6Modes.m3324.check models[3]! input10=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input11 : Chunk := ⟨114,
      wordBlock 18 60 0x52a016d60898025ad112a2102e84a0216d687652228088a162a888aa262ac98b1822ca88b697101ec40bb1364c52a31910c6c632280c8a172635c9a372918ca5672b18d09c34a88d2d2c4274842a614a985b471959056b4195b08e9044c91133a1a1b870b62a1b908d64a8992b264cadd02b7468dd1d2415ac08e94454bc856418d1116b310a9 ++
      wordBlock 18 15 0x4d95074402500c6d8424ce850ae4036902a6468d91bdb195bca56f4635d18db46f6⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h11 : BetaIrreducible6Modes.m3324.check models[3]! input11=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input12 : Chunk := ⟨115,
      wordBlock 18 60 0x5e501b5c076b024c90ad842d6112b2a101e840ba1280850ba16d686d721dac88a0226358aa262ac98b2a646f2c40bb1300c5b5b2300c98d72688c9bc72749d09c016d106d641cd10a468474c12d304dac842a62aca8ae8a2da292d3326f2ca46b2b1ad19d34b4c08bd845ad908da4a89c5c4b468d0635842f2c5c4023a2872a61cd1c42a7474c ++
      wordBlock 18 8 0xc60784d94c6d864035902a6468dd18d74636⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h12 : BetaIrreducible6Modes.m3324.check models[3]! input12=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input13 : Chunk := ⟨116,
      wordBlock 18 60 0xc98db463604bd824c90ad842da5109c04daa85b5a2a888aa262ac9900ae4033909c316d6c80772688ca4632959d0c034302d19c34710d1c4b4a88d2d2c291a852a623a289bcb14a9c65671b59c9bcb291a0656c19920665442f6113261c2b888da2a1b908da42f692a264cadc5c4818d610bc8454b90bca4a88930af468806344195908e8b211a ++
      wordBlock 18 12 0x744c4d9584e884503076a81dad136b6102b842b640adc40af1913⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h13 : BetaIrreducible6Modes.m3324.check models[3]! input13=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input14 : Chunk := ⟨117,
      wordBlock 18 60 0xc4d8f201ec88d8136406d701dac093242b610b58446f2136aa2a88912a3102ec52a32749ca4632b18cad874233d0c0f44a8d1c4b4b4b0734426f20ae882da212d304dac89bca2ba2c52a71959c9bcb2b1ad05734274d19d0195b08bd823a40a56c42f6888ce22368a87a4a89c5c4b211bc8d8c29591152e1a1e908ce4a88063461ca987347474c ++
      wordBlock 18 9 0x4d92846b21ba4871901b611365326ca0644e102b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h14 : BetaIrreducible6Modes.m3324.check models[3]! input14=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input15 : Chunk := ⟨118,
      wordBlock 18 60 0xc656f423504d9014a80765025ad11bc8499212b284daa84a021b5c876522a898ab262da5900ae4033c4d9314a8c88d72689c9d272b61d00cf430005b441b5907344291a0b68842748ab2a2ba2909d31b59c9bcb291ad19d019950a56c45ad870ae1c2d908d64a89932a64cadc42b7111bc5c4b215b056b023a5888d64aca115321ca9c846b474c ++
      wordBlock 18 14 0xc607445001364a1ba4906a84d94c9b281daa840ae123584a17102bc644f191a⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h15 : BetaIrreducible6Modes.m3324.check models[3]! input15=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input16 : Chunk := ⟨119,
      wordBlock 18 60 0x850af195bd18d824c985b5a1dac8aa222a898ab262c608b6971364c5b5b1b18c88d72688ca5672b18cad674302d1c434712d2d2c291a109d214a988e8a26f2936b314a9c656726f2ca46b4274056b4195b0664822f610bd845ad8686e1c2d888da2a1b908d6423690bda4a8992b264cad056b023a510bc8454b92a231710d1a2018d108e8845ac ++
      wordBlock 18 9 0x1d1084e93126606d844d94c6d874244848d61285⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h16 : BetaIrreducible6Modes.m3324.check models[3]! input16=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input17 : Chunk := ⟨120,
      wordBlock 18 60 0x91a371913c807b295bd18d81dac093242d6111bc84daa840ba16d686d721dac880d620f1898d626f18aa222a898ab27102ec5b5b1918c98d7268dca4632959d152f4712d2a234b4b073442ba20b6884b4c136b210a989bca2ba28b68a4dacc656726f2cac6b4674056b4195b1132444ce116b61a1b92a271712063441959872a61cd1c42a7474c ++
      wordBlock 18 9 0x4d92136531b610644c1daa0933a4035900da40a9⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h17 : BetaIrreducible6Modes.m3324.check models[3]! input17=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input18 : Chunk := ⟨121,
      wordBlock 18 60 0x64401dac0ad842da512b2a16d68807622808aa262da5900ae468891bcb16d6c64632688c9a272749ca4632b61d00cf4270d0c0b471205b441b5907344291a11d304b4c136b22aca8ae8a2da2c6d672302ca46b46740656c199208bd8295b870ae1c2d888da423690bda4a8992b264c2d932b710adc446f17120635842f290bc822f208e8b474c ++
      wordBlock 18 16 0x10c021ba49364b181e136531b61840ae10ad880ce4035902b7102bc644f191ac98db4636⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h18 : BetaIrreducible6Modes.m3324.check models[3]! input18=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input19 : Chunk := ⟨122,
      wordBlock 18 60 0xc88db423604d9024c90b6944daa8aa222b598ad862da5912224cd2c40bb1364c6443201dca5674303d152c291a0b6884b4c852a62da2909d314a9c6567291ad09d0195b06648199508bd8236308e90295b10bd844c98686e1c2b888ce223688bda2a1e908da42f692a264ac9932b710adc446b215bc8d9340ad0a564454b908ce4a8806567211a ++
      wordBlock 18 18 0x744c4d950922045031364a1ba4d244349120644c1daa076b44995136b6102b842b62ba4902b71363⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h19 : BetaIrreducible6Modes.m3324.check models[3]! input19=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input20 : Chunk := ⟨123,
      wordBlock 18 60 0x848d71363c88cf2236d08d7423605e5046f212d2e102e84a022d6190a03101ec40bb1364c52a32260c9bc72749cad874303d12a346f2d1c4816d106d641cd10ae882da2109d22aca8ae8a2da2c5b474674d2d3022f610bd845ad8686e1c2d888da2a1b8a87a4235908da42f692a264ca9932b71712056b023a5872a24aca1153045ac87347474c ++
      wordBlock 18 9 0x31233c48d445001364a1ba41365326ca04d8e102b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h20 : BetaIrreducible6Modes.m3324.check models[3]! input20=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input21 : Chunk := ⟨124,
      wordBlock 18 60 0xc40af1913d18d74636052a016d60952444a8126484daa8407a102e84a0216d687652226088a1623a589bc64cd2c4c031364c8c032635c9bc72749d00cf4270d0c0016d10a4682da2109d210a985b4620f28b68a4274ca46b4274d153015ad0656c19950a56c44c91133845ad870ae1c2d908d64cadc456f468dd1d2415ac08e94454cc42a7211a ++
      wordBlock 18 12 0xc60741d101364b2488136501daa0933a201e88e924036902a646f6⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h21 : BetaIrreducible6Modes.m3324.check models[3]! input21=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input22 : Chunk := ⟨125,
      wordBlock 18 60 0x12d2e102e84a02142e85b5a1b5c88a02263589bc6402b90a024688c40bb1364c98d72688c9a2726f1c9d274300d19c34712d2d2c14a90a468427412d3210a9852a616d188e8a427492d33291ad01d015ad08bd8236308e9042f61132444ce1152445ad8686e22338a87a4236c446f215bc857323640635842f28687a4233c5c4022f208e8b10a9 ++
      wordBlock 18 14 0x86e93181e04e8a2ace900d71363c99db4635d18d813a4064401b5c093242549⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h22 : BetaIrreducible6Modes.m3324.check models[3]! input22=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input23 : Chunk := ⟨140,
      wordBlock 18 60 0x466551d124758d1daa480792266489d12363c40af1913c99d89ba42b694cc2b336a916d646d71203549d252da5500cd4b4bc5b5b268dc9d274303252a4a11a2a468ada2306b1427452d3316d1ca46b4074d09d34b4c26c6caa1e2ac6caba4310b8c63546075195b470ad2636499d9295b518d7111ac446f40a9d1a37474926878a635c42a7211a ++
      wordBlock 18 11 0x3444644d8d1364526489912270ac9dad31234c68931bc51992⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h23 : BetaIrreducible6Modes.m3324.check models[3]! input23=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input24 : Chunk := ⟨141,
      wordBlock 18 60 0xc899b2676d12b496d6264409dac2b694c68831e491670461191c60474411d644b695403351bc94840c40bb1364c52a32285c9a234270d0bcb4303d1c4b4b4b29bc8a91a336b14074509d14b4cca46b4074d15334b4c256b49a1b2a86caa1e2ae90c42d318d91c2d498d926764a0792c644b5914c2dc446f1712c846f215c256b09a1e4b183115c ++
      wordBlock 18 14 0xd11109ca84498113645264b1266c9234c48d48999236348d931363c52b72074⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h24 : BetaIrreducible6Modes.m3324.check models[3]! input24=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input25 : Chunk := ⟨142,
      wordBlock 18 60 0x31bc4ca8932b252364500d72676d19d89dac28074ada532a2116d6461011c6047591201d4898129184b6954b4bc52a316d6c64431b18c8a172689c9a372959cac634a88d2d2cc54c336b14274d09d0942b25e549a1b298d8aa1b318d4c6364606d2636499d9295b4b591463551d2740a9d02b74689d1a3495ac26c612c60c8564c5ac4656710a9 ++
      wordBlock 18 15 0x14795272a0aa882ab25126044d9123a5c9223450326d854244c5204a01e2b690c48d⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h25 : BetaIrreducible6Modes.m3324.check models[3]! input25=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input26 : Chunk := ⟨143,
      wordBlock 18 60 0xc899b2676d09db46f6d2a249dac28074c68832b28cdaa45e511846463591d64476b12749c40bb16d6c9a232689c9a3494a931e511cd1475852da2536b316d1c8c0b291ad19d34b4c25c48aba4310b8c635318d92674499d9281e4b5914635518d94749c5c4b40a9d02b7468dd1d24942e25e50a635460794670c5c4321592ac68aba2519d310a9 ++
      wordBlock 18 8 0xd1118aa89449814992272a523a2312354035⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h26 : BetaIrreducible6Modes.m3324.check models[3]! input26=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input27 : Chunk := ⟨144,
      wordBlock 18 60 0xc99db4035d19db4b4925b5899102a074ab612b694c1aa3140cc71031c48c79232a20cc2b336a916d6489812da5500cd4daac80d72670cad8742f2d0c0b454bd1c4b4a88d2d2c9b5928468a91a2b68918d1c52a71959c8bc8942b25e489a1b26c6ca6362a86cab1b4656d1c2b470b526764a06d281e4a56d4636c446b17124a5654670d1a23211a ++
      wordBlock 18 19 0x112604499949925364b2489d140d23a2c6d8726ca270ac9dad32b251992466551d124758d1daa5211b1913⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h27 : BetaIrreducible6Modes.m3324.check models[3]! input27=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input28 : Chunk := ⟨145,
      wordBlock 18 60 0x48d8d2a66c644f2076c899b267426e90ab6131e48ca8832b28cdaa440b9167445e511840476b126f14a461403351bc94b4bc40bb1364c52a31b18c9a274303d1c4b4a88d2d2c96d129bc8c1ac336b118d146d651d614b6894074c52a71959c9bcb415cd09d34674250ac97122a86caa1e2ae91281b4a56f211bc85709a1e4a565195951d33474c ++
      wordBlock 18 10 0x44d8d47925364b2488d140c9ca9c5205201e489992276⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h28 : BetaIrreducible6Modes.m3324.check models[3]! input28=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input29 : Chunk := ⟨146,
      wordBlock 18 60 0x31234ca8946657102bc644c94a8280d4a81d2b694c79232b28cc2b45e511dac48981227049d254033509c146f2536ab1364c52a31b5cc8a172689c9bc72b61d00af40f2d09c3471226d64c794336b116d1473451d61536b31b59d19d34b4c250b497124656d26744a56f10adc446f1712256b097944a0752c604b584ab1a2ae89474cc846b474c ++
      wordBlock 18 8 0xd1111126048e954992c92149c2b276a89dad⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h29 : BetaIrreducible6Modes.m3324.check models[3]! input29=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

theorem span3324 : BetaIrreducible6Modes.m3324.Ranked models[3]! BetaPrefixes.p331 31 61 :=
  (((((ModeRow.Ranked.leaf (j:=31) (ids:=BetaPrefixes.p331) input0 (by decide +kernel) h0).append ((ModeRow.Ranked.leaf (j:=32) (ids:=BetaPrefixes.p331) input1 (by decide +kernel) h1).append (ModeRow.Ranked.leaf (j:=33) (ids:=BetaPrefixes.p331) input2 (by decide +kernel) h2))).append (((ModeRow.Ranked.leaf (j:=34) (ids:=BetaPrefixes.p331) input3 (by decide +kernel) h3).append (ModeRow.Ranked.leaf (j:=35) (ids:=BetaPrefixes.p331) input4 (by decide +kernel) h4)).append ((ModeRow.Ranked.leaf (j:=36) (ids:=BetaPrefixes.p331) input5 (by decide +kernel) h5).append (ModeRow.Ranked.leaf (j:=37) (ids:=BetaPrefixes.p331) input6 (by decide +kernel) h6)))).append ((((ModeRow.Ranked.leaf (j:=38) (ids:=BetaPrefixes.p331) input7 (by decide +kernel) h7).append (ModeRow.Ranked.leaf (j:=39) (ids:=BetaPrefixes.p331) input8 (by decide +kernel) h8)).append ((ModeRow.Ranked.leaf (j:=40) (ids:=BetaPrefixes.p331) input9 (by decide +kernel) h9).append (ModeRow.Ranked.leaf (j:=41) (ids:=BetaPrefixes.p331) input10 (by decide +kernel) h10))).append (((ModeRow.Ranked.leaf (j:=42) (ids:=BetaPrefixes.p331) input11 (by decide +kernel) h11).append (ModeRow.Ranked.leaf (j:=43) (ids:=BetaPrefixes.p331) input12 (by decide +kernel) h12)).append ((ModeRow.Ranked.leaf (j:=44) (ids:=BetaPrefixes.p331) input13 (by decide +kernel) h13).append (ModeRow.Ranked.leaf (j:=45) (ids:=BetaPrefixes.p331) input14 (by decide +kernel) h14))))).append ((((ModeRow.Ranked.leaf (j:=46) (ids:=BetaPrefixes.p331) input15 (by decide +kernel) h15).append ((ModeRow.Ranked.leaf (j:=47) (ids:=BetaPrefixes.p331) input16 (by decide +kernel) h16).append (ModeRow.Ranked.leaf (j:=48) (ids:=BetaPrefixes.p331) input17 (by decide +kernel) h17))).append (((ModeRow.Ranked.leaf (j:=49) (ids:=BetaPrefixes.p331) input18 (by decide +kernel) h18).append (ModeRow.Ranked.leaf (j:=50) (ids:=BetaPrefixes.p331) input19 (by decide +kernel) h19)).append ((ModeRow.Ranked.leaf (j:=51) (ids:=BetaPrefixes.p331) input20 (by decide +kernel) h20).append (ModeRow.Ranked.leaf (j:=52) (ids:=BetaPrefixes.p331) input21 (by decide +kernel) h21)))).append ((((ModeRow.Ranked.leaf (j:=53) (ids:=BetaPrefixes.p331) input22 (by decide +kernel) h22).append (ModeRow.Ranked.leaf (j:=54) (ids:=BetaPrefixes.p331) input23 (by decide +kernel) h23)).append ((ModeRow.Ranked.leaf (j:=55) (ids:=BetaPrefixes.p331) input24 (by decide +kernel) h24).append (ModeRow.Ranked.leaf (j:=56) (ids:=BetaPrefixes.p331) input25 (by decide +kernel) h25))).append (((ModeRow.Ranked.leaf (j:=57) (ids:=BetaPrefixes.p331) input26 (by decide +kernel) h26).append (ModeRow.Ranked.leaf (j:=58) (ids:=BetaPrefixes.p331) input27 (by decide +kernel) h27)).append ((ModeRow.Ranked.leaf (j:=59) (ids:=BetaPrefixes.p331) input28 (by decide +kernel) h28).append (ModeRow.Ranked.leaf (j:=60) (ids:=BetaPrefixes.p331) input29 (by decide +kernel) h29))))))


end Seven.GateBits.BetaIrreducible6Rows11
