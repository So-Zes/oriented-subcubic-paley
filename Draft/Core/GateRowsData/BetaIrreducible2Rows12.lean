module

public import Draft.Core.GateRowsData.Suffix21212
public import Draft.Core.GateRowsData.Suffix32111
public import Draft.Core.GateRankedSpan
public import Draft.Core.GateRowsData.BetaIrreducible2Modes
public import Draft.Core.GateRowsData.BetaPrefixLists

@[expose] public section

/-! # Scalar-representative centre-word blocks -/

namespace Seven.GateBits.BetaIrreducible2Rows12

def input0 : Chunk := ⟨319,
      wordBlock 18 57 0x6daa940773953d889a3384d9d47695b0d32457511ae3256d19686e6b8c9b2b73226cd2073749cddc7515bd52076b4c0ed8c54851563462e6940d65d959889a624699b3b3173ced8f5035d9b3835850d6b459828ca0232a094a026280cca035280d8a0367490cb98398214e1063841a60a32268f38b5374d5d475771156163a23⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h0 : BetaIrreducible2Modes.m3330.check models[3]! input0=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input1 : Chunk := ⟨320,
      wordBlock 18 60 0xcd2033485d585b5636d6443612bda463691b0f688591318e9064851ae7232f69682e5a1b989126cadcc0bb3712d446f5481d921766cad9c4b691a152145d958c0ae50b597296601e9891a66ced40d7660ed9b3833a414bda32808f296528094ac262809a82e6a89cca035280d4ac357120d3a4398214e1063841961469828ea863cea156165c15 ++
      wordBlock 18 12 0xdbc46da21b6ab36368c0ce501dce44f60ee0d21438401491a3260⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h1 : BetaIrreducible2Modes.m3330.check models[3]! input1=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input2 : Chunk := ⟨321,
      wordBlock 18 60 0x194006900d491b5500d59583cea14910595b192346b5c9491254c195b465a1b96a265c549b0b734a9cdc4b3732d456f56d1d8d9367120ed8c62468e82e3b63942d6601e9983a66cecc0af3133cc5cf3903d40d76246d983852c614bd864c98f0966a899ab273300d4c035712d8c0032c60d30438c214dd054c18c89a32c6d5dc462c68e88e62c6 ++
      wordBlock 18 10 0x16d725b5c982b6501d980b8524614cc05500164405cd2⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h2 : BetaIrreducible2Modes.m3330.check models[3]! input2=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input3 : Chunk := ⟨336,
      wordBlock 18 60 0x394a13260561615992cc2d732b0d6443612bd9220b4e92d8d8bdaa3644cda1b3688cdb9c4c99953745b0b56d64cc3bb3226cda2736b1cdc4b511bd456f60add9c4b6b5c37654e61639b393a234ed8d5d95cc5cf605ed9b38b5ad35858d7923a82d3c644f59156165a161695bccd9352b0d5c4b66893ae7157712e88ce60e57055660ecc4af50b5 ++
      wordBlock 18 15 0x3505e3b6b530764dbc93992cd9db36f2d6d67602d2c0ccd19d580bb60ee36440e488⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h3 : BetaIrreducible2Modes.m3330.check models[3]! input3=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input4 : Chunk := ⟨337,
      wordBlock 18 60 0xda40cb9822ea84bb612f688da1b3688cdba43a608eba44d95936764e40939824f6a969025a6096b5c5b0956c6ccc1bb34a9cdc4b3732ced875481d5b4764852e40cd0354e40d5035589196656cc4cf3903ced8f5035d5217605e2d614bba4358d8e5003a86d38404f0953c645595958505a06d68405a161695bcca035280d5c4b628057150d585 ++
      wordBlock 18 17 0xeda23b694edaa3b6b0edad5b6a9501dd4077606e2f6b0bdad3a40d59105a4016903d491b5656⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h4 : BetaIrreducible2Modes.m3330.check models[3]! input4=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input5 : Chunk := ⟨338,
      wordBlock 18 60 0x4c9813264549195900cc2d73500d4918b6362e608baa12f688bdaa35504d6b136c2cdb1b36e90eba44c0b936364f68957495719169825b0b56c6cd52076244d9234b90335034e6ce4c0ad6246cc0af509d2ee90d50039400ea0b3ac6d38405610167495a10169435a56f30adcca033300d4a03611bd8c0356b1d8277670a35614e60e4e50f50b5 ++
      wordBlock 18 6 0x36a64edad56d655b5cd6d67606e⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h5 : BetaIrreducible2Modes.m3330.check models[3]! input5=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input6 : Chunk := ⟨339,
      wordBlock 18 60 0xd940367512d8d8b7322f688d4c139e4938c24e4093ce24f68956d157591678a5b0b56d545b59334a9cdac73712cdccb5953d9234b02b2e40cba0b35634dd9539b3939534ed8d5d955891b3b63d8918bba435400d7923a82d3840559d958405614167495a1033300d4c035712d8c03668939634eb8c55d455953571515d54d5d44e60e5983b50b5 ++
      wordBlock 18 7 0xb6b13b655602ecc2d752c6d54035656⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h6 : BetaIrreducible2Modes.m3330.check models[3]! input6=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input7 : Chunk := ⟨340,
      wordBlock 18 60 0x3686cdb1b4d9d939024f6a956f155d2568c25a6696b4ccd5073712cdccb5274d520756d1d8913648d2e40cbb0b35214dd95398593813576556656cc4cf5485d891b62c62d4a0b5ad35400d61635c48d73239400ea1b3ac2d3840558595656559d958405614167495a1016943cca033344d4c035732d846f63003ae715813d44cf609d4e50d5c15 ++
      wordBlock 18 18 0x2dbc4ba8936a24edaa3b6b136f2380b9602e2d214ea89cd2033485d4bdb612bd9220b6162dcc8bdaa⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h7 : BetaIrreducible2Modes.m3330.check models[3]! input7=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input8 : Chunk := ⟨341,
      wordBlock 18 60 0x2de28bda23686d36764dd4539024f389534455b45581b58d11678a5ad316d54cc99b3751ced875274d52075689d9234d48535634dd9539b3939534e88d5d955817966cecc5cf3903ce50f3b63d40d7509dd817b66ce2d400d50035e48e5003ac2ceb1b559d967495a50f3280d4a03628039c28e78a3ae315751575535751d8277670a2e88d3943 ++
      wordBlock 18 6 0xd5234ea89cd2173500d59d8b636⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h8 : BetaIrreducible2Modes.m3330.check models[3]! input8=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input9 : Chunk := ⟨342,
      wordBlock 18 60 0x5660b3480cd2175910d84af64802ea84bae12ed84bda22f6a8da1b36c6cdba43a608eb4c4e6093da25a6696c6c5b5933266cdc4b5481da46b6b4c2c0acbb6335634dd954e54d3b6358079624659b3b3b63d5217601ed8918b5852ee90d6164e1013c645585958405a06d6840cc2b73364d5c4b611b39e28eb8c55d455953d5d44d58557057312b ++
      wordBlock 18 5 0x1602ed80b8b48036440e528⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h9 : BetaIrreducible2Modes.m3330.check models[3]! input9=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input10 : Chunk := ⟨343,
      wordBlock 18 60 0x5ad64b9822ea84bda235504d6d136c2cdb1b36e90e48d3a608eba44c1b936564d9d938c24e40957495644d691a5ad316c6ccd2a73541cdc2b3712cdccb3aa1d49d35481d5a27648d2ec2d6656cc4cf509dd5214bba435400e5003ac2d384055959567656101585059d2568405a50d695bcc2b73280d4c03611bd9d24e70a571536344d9c293943 ++
      wordBlock 18 14 0x36a24da993b688edaa3b6b0edad56d675b59d81b8bdac3aa653850564415cd2⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h10 : BetaIrreducible2Modes.m3330.check models[3]! input10=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input11 : Chunk := ⟨344,
      wordBlock 18 60 0x3aa653364cd21735002d8d8bae12f688da0b39e4937514e4093ce24f689534455b4556f158d11678a5b0b56d54cda275481d9234b9032e82cbb6335214dd9539b395035576573903ce50f3b63d427766ce2d400bba435400e5003ac6d67495a50d695bcc2b73280d4a03611bd8a00eb8c55d455d54d5ac75751d8277670a3983939435983b50b5 ++
      wordBlock 18 3 0xb6b136a653033⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h11 : BetaIrreducible2Modes.m3330.check models[3]! input11=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input12 : Chunk := ⟨345,
      wordBlock 18 60 0xd54035656d59db612bd9400b7322f688bdaa35b44da1b36e70dba43ad3139024f38969025a6696c2dccb1b3712cdccb3751d5bc76b4c2e40cd58d37654e61639b3939534ed8d5d9558079624659b3b3133ced8f601ed8b1b66ce2d4a0b5ad2ee90d6164e101567656101585059d25681b5a1035300d5c4b611b39e28eb8c55d45595357057312b ++
      wordBlock 18 6 0x3b6b73656cdbc736f2cdbdb52c6⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h12 : BetaIrreducible2Modes.m3330.check models[3]! input12=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input13 : Chunk := ⟨346,
      wordBlock 18 60 0x2d8d8bdaa3686cdb1b4c99936764dd25390254d11537458d11699a5ad333481cdc4b3b61d52075541d5a27648d2e40cd03535214dd953985938134e88d3b6357655605ece40f3943d42775485d8178b5002d4a0b5ad35400d79239400eb0b4f1915616559d967495a1616943cca035280d5c4b6280d8c00eb9c55dc55943d8d10ba234e50d5c15 ++
      wordBlock 18 12 0x3b6a8edac3b6b4dc25380b9602e3aa273485cd4035676d84af6488⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h13 : BetaIrreducible2Modes.m3330.check models[3]! input13=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input14 : Chunk := ⟨347,
      wordBlock 18 60 0xd59db64802d8d8b9822ea84bda22f6a8da1b3a608eb4c4dd2539824f389537455b456c6ccc1bb3226cc99b34a9cdd273aa1d52076b4c35634dd9539b393953540d55d9558079624659b3b3173ced8f5035d5217601ed8178d7924e10156765610167495a06d68405a16330add4a03615bd8a00e58539e28eb8c55d4559535755357512e88cd585 ++
      wordBlock 18 4 0xd4077606ecd2033485⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h14 : BetaIrreducible2Modes.m3330.check models[3]! input14=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input15 : Chunk := ⟨348,
      wordBlock 18 60 0x5664b30b5cd2035246d6443612bd9220b6362e608baa12f688da1b36e90e91a3a60936364e6093d2a4f68950335a46969825b0b56c6ccdc4b511bd4913601dd89136485d923766ca2e82cd40d37654e6ce4e04d5d955891b5485d891b66ce35858d7124e1013c645585958405a10330adcca035280d5c4b611b39034eb9cd5ac4e60e57055660e ++
      wordBlock 18 11 0xedad5899336f2d80b530335899b30333644132604c9915246⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h15 : BetaIrreducible2Modes.m3330.check models[3]! input15=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input16 : Chunk := ⟨349,
      wordBlock 18 60 0xd595b65002d838b6362dcc8d4c135ac4d6d13686ce01d3a40936564ddc53902589116b5c5b0956c2dcd2a73689cdc4b3732d456f60ad2c0acb90339b393b63540d5601e589196656cc4cf3173ced8f62c635400e5003a82cea1b4e1013c645595958405614168405a161695bcc2b73300ccd935300d5c4b6300d9a255c542e88ce60e5983b50b5 ++
      wordBlock 18 12 0x3b0b4d01d37095501d580bb501d2f0b4ea894cd915910d491b5500⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h16 : BetaIrreducible2Modes.m3330.check models[3]! input16=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input17 : Chunk := ⟨0,
      wordBlock 18 60 0x25b58971225e489a1b26c6c9b5c298d8a6f12a86cab1b2ad64ab61316b4c6ca31bc8cb4b45b59181b4656d1d94476b1267649bc5281b4a461295b4b1912da5518d946ca51bc94c2d86d721c2d876521dac88bda2a1b8ad662b618b696427090bda4a8992d2e4cad936a894a925b44a6f22a990c67632d3116d1472b52da251a261d128b68a4b4c ++
      wordBlock 18 60 0x5364a12608759222269364894e926d84a6ca49b29299a536521b6190dd24d94254a0c50831cc8ca0b458591850471b1285888a822a998b09642b09282cab5c2ad8cc48d32b25191351b3946f1876561daa8899a2d64251a09656269709a6429cc8c440311a1188049a2526b14a2612ca5531b21a9988c02233090cc24b0b9344a4d2a250b495ad ++
      wordBlock 18 10 0x29c294c5486a849b6429220aac931035181349b254910⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h17 : BetaIrreducible2Modes.m1872.check models[3]! input17=true := by
  apply ModeRow.check_shared (columns := Suffix21212.fits)
  all_goals decide +kernel

def input18 : Chunk := ⟨1,
      wordBlock 18 60 0xb30b5175146261268949ac52ca5531b190ee6ab25c8d2a53a69d64a9526c17345b59181b464611c2d476511dac498d9267649bc5295b4b1912d64518d9467651b2946f251d254c2d536a990ad66d71a9186ad65c07672d2e911ba52a29cd2a7652a076a83daada5b03dac4c9b36a916d1472b5291a4b6894689536b1a91a72d32a15bab68acdac ++
      wordBlock 18 60 0xb31514771524414d1253649c0b572441c91272c2ea133a92219ae1a5506cd5449b294d9466d85a902b365127494a1619a6468675a8586a261aaa1a51a29c64a9402c133b1402c508b33a91913464691d12476a9901d640ad902d6644d991a6686d9b1b68079a0336a86dc02d700d6901da40ae9d95a76aa9dada807aa033b00bac035b1236c4a9 ++
      wordBlock 18 7 0x191336688d260e684cd4c5466a86a541⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h18 : BetaIrreducible2Modes.m1872.check models[3]! input18=true := by
  apply ModeRow.check_shared (columns := Suffix21212.fits)
  all_goals decide +kernel

def input19 : Chunk := ⟨3,
      wordBlock 18 60 0xb32b414e90a668437484c021a998b38a433092c2e4d2aa53a6a549b05cecc6c06348195b0664822f608d9029180a56c427010bd84488113244549116b61a1b86d721c2d872b61d94876b222f68a86e2da592a264cada446e9cd2a81daa0f6a846eada5b00aec0f6b122014a90606c22360a06c4236109d0442d8b68a427492d324daca52a6ada2 ++
      wordBlock 18 60 0x8491a1260871521c6ca9222a48db3550181308898440d86d864d94a85cecd9404d9013a40932425491234849928aa262a998b2964a0b9334a90eea51029528a71529c64a9326c440b1422ccd2b344819130646822640899822741123444a9112b61d95876b62266889d22b5c8ad8e2c64a4076902ba76569daaa76b6a01ea80cec035b1236c4a9 ++
      wordBlock 18 11 0x21a2304e121ae1049801266051a018500654c22e609220458d⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h19 : BetaIrreducible2Modes.m1872.check models[3]! input19=true := by
  apply ModeRow.check_shared (columns := Suffix21212.fits)
  all_goals decide +kernel

def input20 : Chunk := ⟨7,
      wordBlock 18 60 0xb30b7101dc40af102dc806f201ec80cf2266c89d32636d00b74035d1bd990ee66a65a99a6ab25c8d272e329d54a9526ace2b31b313a4c5d472732d0dd3478a6407990ad666499b5c68075aa646ae91c076706b5ca89a734a9d12a76b2a076a846eac64b01dac4c9c42b7115bc5c4b211bc8d934689d1d25a0f6703d9cb4ca456eada2c5b4741ad ++
      wordBlock 18 60 0xc9839a133a4277406e702d5c91072449cb0ba817aa488a9226aca5c44af1260c4993165666b86cd54c9e299b61b36519850669919ba46a261aaa1a51a29c64a9102c500b1422ccd2b344b1300c8a832689c9d274330d1c49902b6644d9b1b68079a0336ad6dc02e700d6901ba4076902ba70b69dada807aa033a80dac02eb00d6c036b1236c4a9 ++
      wordBlock 18 5 0x191336688ec09db3057206e⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h20 : BetaIrreducible2Modes.m1872.check models[3]! input20=true := by
  apply ModeRow.check_shared (columns := Suffix21212.fits)
  all_goals decide +kernel

def input21 : Chunk := ⟨8,
      wordBlock 18 60 0xc98db2676d00bb4035d18db46f60a668437484c021a9988cc22ce292c2e4d12934ab13a4c5d47219dc9ccb4374056b418d20656c199208d9023a40a460295b115261a1b86d721cd2876521dac88bda2a1b90bda4a89930b64cadc42b716d6c5c4b211bc856f2364c9bc740add1b28142d052a4181b088d84236109d0442d86c6e2da292d3316d1 ++
      wordBlock 18 60 0x9220248d111a0458d1244212608499a1c6c873aa1d64c44af1260c49931266c595b278a0520418130889829021103642449365326cad0910136404e9025491234849928aa662ac98b0962ca590ac24cd2c4d932689c9d27412bd05cf42b0d0cc34712064682266089d022761123444a9112b62266889d22b5b8b193101dc40af201ec89932266 ++
      wordBlock 18 9 0x24689305712a086b87270a0498018500654c22e6⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h21 : BetaIrreducible2Modes.m1872.check models[3]! input21=true := by
  apply ModeRow.check_shared (columns := Suffix21212.fits)
  all_goals decide +kernel

def input22 : Chunk := ⟨10,
      wordBlock 18 60 0x49a2526b14a2612ca5531b313a4c5d474374d1e48942d256b496d625c489b1b26d70a6f12a86cab1b2ad64ab61310b4c63631b28c6f232d2d16d64606d1c2d476511dac498d926764a06d29184a56d2c644b591463651b2946f2530b54daac446f115bc8077211bc8d9340add09c346ca25b44a67629bc8cb4c45b452da251a254dacc46b716d1 ++
      wordBlock 18 60 0x29220aa992aa84aae12ae70c40d4604d26c951c294910534494d92c498326c9c9e2894e926a649b6129b2926ca5365326ca254a0c732471b128584b0971364c8a832749d04af4173d0ac3433031234c4a932a251913464691d1251bdb101dc40af201ec899b2274c98db2676d00bb4035d1bd89440251a09656269709a6429cc8c46832e311898 ++
      wordBlock 18 7 0x3206ec4a83406e29c294c5453553270a⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h22 : BetaIrreducible2Modes.m1872.check models[3]! input22=true := by
  apply ModeRow.check_shared (columns := Suffix21212.fits)
  all_goals decide +kernel

theorem span3330 : BetaIrreducible2Modes.m3330.Ranked models[3]! BetaPrefixes.p331 119 136 :=
  (((((ModeRow.Ranked.leaf (j:=119) (ids:=BetaPrefixes.p331) input0 (by decide +kernel) h0).append (ModeRow.Ranked.leaf (j:=120) (ids:=BetaPrefixes.p331) input1 (by decide +kernel) h1)).append ((ModeRow.Ranked.leaf (j:=121) (ids:=BetaPrefixes.p331) input2 (by decide +kernel) h2).append (ModeRow.Ranked.leaf (j:=122) (ids:=BetaPrefixes.p331) input3 (by decide +kernel) h3))).append (((ModeRow.Ranked.leaf (j:=123) (ids:=BetaPrefixes.p331) input4 (by decide +kernel) h4).append (ModeRow.Ranked.leaf (j:=124) (ids:=BetaPrefixes.p331) input5 (by decide +kernel) h5)).append ((ModeRow.Ranked.leaf (j:=125) (ids:=BetaPrefixes.p331) input6 (by decide +kernel) h6).append (ModeRow.Ranked.leaf (j:=126) (ids:=BetaPrefixes.p331) input7 (by decide +kernel) h7)))).append ((((ModeRow.Ranked.leaf (j:=127) (ids:=BetaPrefixes.p331) input8 (by decide +kernel) h8).append (ModeRow.Ranked.leaf (j:=128) (ids:=BetaPrefixes.p331) input9 (by decide +kernel) h9)).append ((ModeRow.Ranked.leaf (j:=129) (ids:=BetaPrefixes.p331) input10 (by decide +kernel) h10).append (ModeRow.Ranked.leaf (j:=130) (ids:=BetaPrefixes.p331) input11 (by decide +kernel) h11))).append (((ModeRow.Ranked.leaf (j:=131) (ids:=BetaPrefixes.p331) input12 (by decide +kernel) h12).append (ModeRow.Ranked.leaf (j:=132) (ids:=BetaPrefixes.p331) input13 (by decide +kernel) h13)).append ((ModeRow.Ranked.leaf (j:=133) (ids:=BetaPrefixes.p331) input14 (by decide +kernel) h14).append ((ModeRow.Ranked.leaf (j:=134) (ids:=BetaPrefixes.p331) input15 (by decide +kernel) h15).append (ModeRow.Ranked.leaf (j:=135) (ids:=BetaPrefixes.p331) input16 (by decide +kernel) h16))))))

theorem span1872 : BetaIrreducible2Modes.m1872.Ranked models[3]! BetaPrefixes.p33 0 6 :=
  (((ModeRow.Ranked.leaf (j:=0) (ids:=BetaPrefixes.p33) input17 (by decide +kernel) h17).append ((ModeRow.Ranked.leaf (j:=1) (ids:=BetaPrefixes.p33) input18 (by decide +kernel) h18).append (ModeRow.Ranked.leaf (j:=2) (ids:=BetaPrefixes.p33) input19 (by decide +kernel) h19))).append ((ModeRow.Ranked.leaf (j:=3) (ids:=BetaPrefixes.p33) input20 (by decide +kernel) h20).append ((ModeRow.Ranked.leaf (j:=4) (ids:=BetaPrefixes.p33) input21 (by decide +kernel) h21).append (ModeRow.Ranked.leaf (j:=5) (ids:=BetaPrefixes.p33) input22 (by decide +kernel) h22))))


end Seven.GateBits.BetaIrreducible2Rows12
