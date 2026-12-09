module

public import Draft.Core.GateRowsData.Suffix32111
public import Draft.Core.GateRankedSpan
public import Draft.Core.GateRowsData.BetaIrreducible12Modes
public import Draft.Core.GateRowsData.BetaPrefixLists

@[expose] public section

/-! # Scalar-representative centre-word blocks -/

namespace Seven.GateBits.BetaIrreducible12Rows3

def input0 : Chunk := ⟨240,
      wordBlock 18 60 0xce9033a50e344591318d9063a418e9464441952e3c2d8f2a23cad94a025a1b96b265d949a86e6a889aa266c2d9b2b6b076ac3dab481ad2a6bc60b43dadd10b9216e48db940c644c8c81653b497242bd20b4366d403b836434c60e5045374156105943165445953196106585196363aa18eb86b4c1b715058d198a16b446b540c53b498816e44c ++
      wordBlock 18 7 0x2d05e9b6b6ecadb437854c696b86e09d⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h0 : BetaIrreducible12Modes.m1074.check models[3]! input0=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input1 : Chunk := ⟨241,
      wordBlock 18 60 0xb437a5d5498e0a6b8aaf286e09db8676e40dbb3aaed2a1635863a21923465ad8ca02523694a0252f6976526b4c9ad72b076af2a6bd12b511ad4c9b7652e01db9216e48dbb19252069a932dc91b9016ed220d50439821550465851963468c28c89a32c68f2863ce18f38ab46ead306bce1af4aadc540ce8a3ca99ab2ab4460d5a6320697246bd22 ++
      wordBlock 18 8 0xb407a5b9cb417832761611864adb92b458de⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h1 : BetaIrreducible12Modes.m1074.check models[3]! input1=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input2 : Chunk := ⟨242,
      wordBlock 18 60 0xbb4a8326614bd858d61656c654b8cbda3cad8f68a3daa94a0252f69686e5a8996b266a889aa266c2d9b2b6b440ad206b4a9b40ced0f2b446ed440b5206d4c9b734ae01db9102e4c90cec858919481a5ad99b256e448bb48832e60d3a438c60e50459531a30869821a614699a8c89a32c68ea865c1398b0abce2b44ced5030d5a468da8c81abd22 ++
      wordBlock 18 16 0xac2d432761611a3da59491abda516378656b0e616338298e0a6a0b9aa66d50bb942eecea⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h2 : BetaIrreducible12Modes.m1074.check models[3]! input2=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input3 : Chunk := ⟨243,
      wordBlock 18 60 0x94b1a6a0b9ae2a6ceaaf286d05cb942eeceabb4a832661644c595b949125a1b976526a1b9aa226b4cac1dad11bb5102d481b5326dd94b9326e503bb34a3c919880edc91b9122ed220cb18394114dcc53841650c59511654c634418e123a268f2863ce1ac1babce1af38abce9af4aadc548f2a652339ab2ad5030d5a453b48c81a5c919ab6abd22 ++
      wordBlock 18 4 0xc9d8656b96b786943⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h3 : BetaIrreducible12Modes.m1074.check models[3]! input3=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input4 : Chunk := ⟨244,
      wordBlock 18 60 0xb9422eceabb4a859031656c648d8ca163ca896a265ac9976526c2d9b2b6b0f2ad102bca9b40ced11bb5102dc64b7652e01db9234644c8f2466c95b5132dc91b748eed220e308398214dd0554415610595319510658c1963468c21a614699a8f2863ce18f38a5c13af386bce2af3a6bd2ab7150654c9734662859ab2ad444b744c53b4972466205 ++
      wordBlock 18 9 0x232b5969723235ad216d01b0ced63c2594e12bca1⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h4 : BetaIrreducible12Modes.m1074.check models[3]! input4=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input5 : Chunk := ⟨245,
      wordBlock 18 60 0xb942c32660cbd833a50e35858d61644c654b8c8da3cad94bda5a1b976526a1b9aa226c2d9b2b6b481b5102d4c9b7192dd10b7652e485b9236e503bb192520694ed25ad9972426c95b513032e60d3a438c60e504398214dd055841650c595319614658c1963468c21a66a32268cb9a3aa18eb8662c2ad3a433a216346d444b540c68da98816e44c ++
      wordBlock 18 5 0x232b59b6b6ecad0d61652c6⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h5 : BetaIrreducible12Modes.m1074.check models[3]! input5=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input6 : Chunk := ⟨246,
      wordBlock 18 60 0x9aa626b8aaf286d4c6b542ee19db9036e50bbb3aaed2a0d6b459131656c654b196b63cd28f68a5a1b976526b4cac1dab481ad402d076b43dad446b5326e01db9216e48db9402ec64ad01adc91b8366e405b9122ed220d31838c10e5045941165445953196163ca18f3863ce2ad1babce1af38abce9b71523ca9973466acab540c3569972466ada ++
      wordBlock 18 12 0x9ad8c544eac6d6d05e1511ad0de0d61454c61a50e3aa09688e5ce1⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h6 : BetaIrreducible12Modes.m1074.check models[3]! input6=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input7 : Chunk := ⟨247,
      wordBlock 18 60 0x9ae2a6c259b296bca1bb3aaed2a0c99832f60e11852f61635859031656c68851a56e32f68f58652f696a265ac9976526a899ad326c2d9b2b6bc64b43caec649481a5ad99a932dc91b748eed220e31839821650c59531a30869821a668699d8c89a32c68f2863ce18f3aa5c1398b0abce1af3a6bceaaf4aadc540ce8a3ca997346dd13b846a3206 ++
      wordBlock 18 12 0xac2d66d6b9697032761611a3da5af696d01b9693039851a50e52c6⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h7 : BetaIrreducible12Modes.m1074.check models[3]! input7=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input8 : Chunk := ⟨248,
      wordBlock 18 60 0xe61652c694e12d05cb942eece2bb3aaed2a1656c654b9686e5a89989126a889aa266cadac1dab0f6ad102b481ad2a6b4c9af68ad440b5326e01db9324589194ed262039a9326c95b748ee448bb48832e60e504398214dcc53841630459431a30869851a668699d8cb1a3a268ea863ce28f3aa5c13ac1babd2ab744ee11a0d5a453b48c81abd22 ++
      wordBlock 18 6 0xc9da3da5af694656b96b7ad0de⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h8 : BetaIrreducible12Modes.m1074.check models[3]! input8=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input9 : Chunk := ⟨249,
      wordBlock 18 60 0xd61452c697552bca1bb3aaed2a0ce94530318e94648d8ca0232858f2a23d619686e5a89976526a1b9aa266c2d9b2b6b076b43dad11bb7652e11bb9216e48dbb190356c191323c91b7246ed220cb18534314dcc5544156106585196363a268f3863ce2ac1babce1af3a6bceab715252339734662859ab2ad444b911053b48c81a5203972466205 ++
      wordBlock 18 2 0x18c0e5ade⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h9 : BetaIrreducible12Modes.m1074.check models[3]! input9=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input10 : Chunk := ⟨250,
      wordBlock 18 60 0x9b3aad4c6b9422eceabb4a833a50e64855491640c595b192363c2d8f2b65d949b0b66cadac1dab0f6ad206d11bb5326dc64b734ae01db9236e500bb192320594ed25c909b256d44cbb48834c60d504398214dd054c11551055841654c658c1963468c21a608699a8f38abceab7150654c98a16b446b5112e4440d5a453b498816bd22b836ae44c ++
      wordBlock 18 7 0x23da5b406c33b5b437839851531a3ca5⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h10 : BetaIrreducible12Modes.m1074.check models[3]! input10=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input11 : Chunk := ⟨251,
      wordBlock 18 60 0x8ca8262e298e0a6a0bb8274326614c0c55491634858d618e88648d196b469028ca0232f68ce8a52809686e6b4c9ad72b076ad206d11bb511ad481b5326e01db846ee485b9236e4c90cc8a53b49880e6a4cad13832e60d3a434ee0d504398214d10537314dd053841963632e28e89a3ae698b0ab4c1ad3a6d133b817033a2ad11835691a36a5203 ++
      wordBlock 18 14 0x96e72e12b0c9da5b5c98e8a6b4bb90b6e4ad162425adeb437ad44e0d6146343⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h11 : BetaIrreducible12Modes.m1074.check models[3]! input11=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input12 : Chunk := ⟨294,
      wordBlock 18 54 0x6c6d6d0ded85adba267654edc13b963732e6d9835b885782b5e1adac1dab0f6b446ed446d446f515cd8c0dd80376931e805ad01ab44eb9016ed22cc81b3691d480db982742c5e89d7a609e99d7ae32b4c1ad3babce2af4aad4c1b8173312ad4ccf5344d4dd356b1d8d11b0a96e99add13d9a35ea4caf48b5691⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h12 : BetaIrreducible12Modes.m1074.check models[3]! input12=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input13 : Chunk := ⟨295,
      wordBlock 18 60 0xb96373226cca9732c6ccb9b63436c0b9b0766e991bba476649dba4786b1e8407a201eb4c7ae92b076ac3dabc60b40ced0f6b446ed500b7442dd94b846ee48dcc0bb3280ccd933712d45735712d856f66cad9c49b80676241da4caf482d1b4b5133316ccc81b5203d8c89b06e7a609ea5cb44cedc54d4dd3670a6e99ae444ccc0b53037a932e44c ++
      wordBlock 18 17 0x3602b785aeb585b84adeb4baf696ec2dd5b59d806ad016d0ded85add85676e72d05cb5612e40d⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h13 : BetaIrreducible12Modes.m1074.check models[3]! input13=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input14 : Chunk := ⟨297,
      wordBlock 18 60 0xb501b520676159da5c76e72d4c6bb3ab3226cddc762c2d9835b0766ed85dba478075e0ad786b5e880ac1dad076b511add94cc99b5159d4a035689d82b76300d9b29b1696e019d89076932b406b8366e405bb48b3206cda4763226c1b9baa17a609ea5c7ae29eb8c7ae72b46ead306b4c6af386bce9af3ab5751d5d53609dd9c29b0a9d9a36bd22 ++
      wordBlock 18 7 0x2d01ead615e02dd5b5b602d7601ad0de⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h14 : BetaIrreducible12Modes.m1074.check models[3]! input14=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input15 : Chunk := ⟨301,
      wordBlock 18 60 0xaf696ec2dbb2b73636cd9db56d66e921e803ad0175206d9a41d81376159d9537aa61ea99af1a2e40db942ee58cb96373226cca9732e2ccb9b5730d5cc9b9926ea25bb6176102d4c9b7192dd10b76535712d8d936688d9b2b67126e019b891af482d403d8815baa17a609e99aad306b4e9b71535344d4dd3670a6e11ad503d8a15d891b91333322 ++
      wordBlock 18 10 0x6e545ea0baf096d58cd585b62e27686ddb1b7ad2ebda4⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h15 : BetaIrreducible12Modes.m1074.check models[3]! input15=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input16 : Chunk := ⟨302,
      wordBlock 18 60 0x76e72e50bb9616eceacdac73771d9835b0766e101bb61741d9d8407644de0ad786b6b076b41dad446b7652e500bb193302ecdc4b3749d45675674d5b47601dd82b766cad9c49d80376932b406b4366d403b9016e448bb48b36916ea85e09d7ae69eb9cad31abce1af38abce9af3aabd2ab530756b1d5d53670a6e205bba276206b446b540f674c ++
      wordBlock 18 12 0xd4379e943ad61756d6d80b5b1b57a00ed0de6e505d8137650dda5c⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h16 : BetaIrreducible12Modes.m1074.check models[3]! input16=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input17 : Chunk := ⟨304,
      wordBlock 18 60 0x7654ed05cb704ee50bbb3ab3226ccb9b63436ed85d992782b5e1adac1dab0f6b446ed440b5326e440b9326ed12cc91b3364d446f515cd48cf5244d82b763036c6c9b8917600dda4c7a016d1b4b500edd23b9122ed22cc5b33206d480f5323d8369b06e6ea85e89d7a609e99d7ae32b4c1ad3a6bce2af3aabd2ad4dcdb881b744dd1b47a932bd22 ++
      wordBlock 18 8 0xac0dabda5bb696d0deb900f616bd880db985⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h17 : BetaIrreducible12Modes.m1074.check models[3]! input17=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input18 : Chunk := ⟨308,
      wordBlock 18 60 0xcdac737710c99859131a21632368cbda52449686e5cd29b0b66cadcc91b3266d446f515cd4913601dd82b7615bd89136303d9d2653b49880e6a4c9b2573206cda475203d4c8c32e60d31834e90d3b835410e308537414e1055411650c59531963468c21a608699a1a67632c68e89a3ce29704f312ad4ccf5344948cf668d0d5a453b41a36b5691 ++
      wordBlock 18 4 0x8f6965ade8f2966cea⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h18 : BetaIrreducible12Modes.m1074.check models[3]! input18=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input19 : Chunk := ⟨309,
      wordBlock 18 60 0x96b7b616bcc89b32a50ce94384616358648d8c8da32858cbda3a668f0b63cad9491252f69686e5d949b0b7302ecc99b3285d446f515cd49135274d5c4b611bd856c332219130656c94ed25c909a9326c95cc5b33206d480f5690d881763220cb9838c214d0c53731561065851963468c21a66a32e2d4ccf670a0ce8b330214ed25203988173322 ++
      wordBlock 18 1 0x58de⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h19 : BetaIrreducible12Modes.m1074.check models[3]! input19=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input20 : Chunk := ⟨310,
      wordBlock 18 60 0xd61454c68f0965c549b0966ca50ce9434461640c59131656c63641952c695b8ca163ca89491252749686e5d94989126a1b9aa266ac99b0b7302ecca173300d4913601dd82b76364d9d24644c94ed26c95ccc833691d881766950d31834ee0e304394114dd0558416504595319610658519630658d8eb875751d5dc458d198a17668dcc5a75691 ++
      wordBlock 18 10 0xd585b56561646c69038c8d66dadcd9db56d60ced73205⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h20 : BetaIrreducible12Modes.m1074.check models[3]! input20=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input21 : Chunk := ⟨311,
      wordBlock 18 60 0xd5858584696d7352461637858c694b1a5c5498e0a6b8a9ae726ceacdac73771d983458d6192146902948da52f6976526280cc91b3266d5c43601dd82b762800cc8a520696b666a4cd993032e60d3b835410e318398219614658d1a308699a8c89a32c68f2863ce18f38a62c2d5d535771d9c2833a2cc2a73302d8c0b668d0d5a468da8c81a5c91 ++
      wordBlock 18 2 0xd417a5b9c⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h21 : BetaIrreducible12Modes.m1074.check models[3]! input21=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input22 : Chunk := ⟨312,
      wordBlock 18 60 0x9b3ab3226d84a858d61640c591319324654b1a21632368c99a3daa948da5a1b96a265ac99734a6a889aa266c2d9b2b73246d446f515bd4c03601dd82b7615bd9a20332214ec8589196b673206d5a4363220cb9834e90e31839411630459411654c68c21a60869851a66a32c68ea863ae19704f312ad45cf670a0ce8b3302d846835691a36b3322 ++
      wordBlock 18 8 0xc9d858468f6965246d491b616b94b1a6a0b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h22 : BetaIrreducible12Modes.m1074.check models[3]! input22=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input23 : Chunk := ⟨313,
      wordBlock 18 60 0x96b7b616bd880c694394b1a6b8a9b3ab36b1cddc432661644e32368e99a3daa9686e5a89976526a1b9aa23302ecc91b3712d446f515cd4913611bd8d923c919880e6a4ccc81b36910cb1832e60d3a438c10e504537314e1058c11650c595118d1232c68e89a3ca18f3863cead4ccf56b1d5dc7670a163463ca99ab2b5303d9d3053b49480f5691 ++
      wordBlock 18 4 0xd80af612b1a40c656b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h23 : BetaIrreducible12Modes.m1074.check models[3]! input23=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input24 : Chunk := ⟨314,
      wordBlock 18 60 0x1646e3235d406c33b5cc8163c2594e125c54cdac73771d595033a51640c59131923632858f68a52449b0b66cadcc2b73285d446f515bd59d35689d807760add8c00644c94ed26a4cccc833691d8817664c0e308398214dd055441561059431654c658c1963468c21a614699d8f3863ce29704f5751d5dc7670a8f2a66aca14ed068da972466205⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h24 : BetaIrreducible12Modes.m1074.check models[3]! input24=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input25 : Chunk := ⟨315,
      wordBlock 18 60 0x9b6b766481631a52c6cc89833a51635859131656c654b1a46a32368f2b6523694bda5a1b96b265d949a86e6a889b0b66cadcc99b3285cdc4b5244d49d36364d9b2a520694ed25ad9972433206d5a436205d8c8832e60d3a438c60e504398214dd055841630459411654c658519630658d1a30a32c68ea863ae198b0b6344d9c2833a2195333322 ++
      wordBlock 18 1 0x652b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h25 : BetaIrreducible12Modes.m1074.check models[3]! input25=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input26 : Chunk := ⟨316,
      wordBlock 18 60 0x1531869438ea825a23971525ca19a9726a989ae2a6b9ccdac73732cddc75654d983434460d6b4554b1640c59131656c654b8eb2a3da29686e5ac9976526a1bcda273712d59d35712d807760ad1a3663c9196b666a4ccda4766950d31834ee0e50459411654c6585196363ca18f3863ce2d5ac75751d5d535771d8277670a8f2a66acad9d325c91 ++
      wordBlock 18 14 0xd407a5a5cd585854461a40c691b9b6ab3636cd9db5636d5b5b602d0d1b83585⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h26 : BetaIrreducible12Modes.m1074.check models[3]! input26=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input27 : Chunk := ⟨317,
      wordBlock 18 60 0xd85ac694394b1a5c549ae2a6b8ccdac73771d5953612a0e11858d61640c59131a56e32368cbda528096a265d949b0b73246cc99b511bd456f5674d807760add8a00332214eca52069a9326c95cc81b3691d8c8b664c0cb9838c60e60859431654c68c21a60869851a66a32268cb1a3ca18f3863ce9cc4ab5751d5dd3670a8f2a65cd19ab2868da ++
      wordBlock 18 2 0x1611a3da5⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h27 : BetaIrreducible12Modes.m1074.check models[3]! input27=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input28 : Chunk := ⟨318,
      wordBlock 18 60 0xd8d0c591319524654b8c8da3a66949125a1b9734a6a889aa266cadcc91b3266d446f515cd4913601dd82b7615bd89136303d8d9253b49880e6a4c9b2573206d480f53230cb9834e90e30439410e608537314dd053841630459431654459531a30869821a66a32c68e89a3aa18eb9a3ce29704f312ad4ccf5344d4dd3609d948cc356914ed068da ++
      wordBlock 18 6 0xc9da3da596b7b616b9b3ab3226⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h28 : BetaIrreducible12Modes.m1074.check models[3]! input28=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input29 : Chunk := ⟨319,
      wordBlock 18 58 0x18c0e5aded85ae52c6cdac737710c91833a51923632368f2a23d618f6aa5a1b976526a1b9b0b73266cca17511bd4913611bd8d90356c1913253b4cc81b3320cda475203d85b36205d993032c60cb9853431551055841961065851963632c68e89a3ca18f3863cead4ccf5344d5ac75754d5dc7670a973466aca14ed25203972466205⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h29 : BetaIrreducible12Modes.m1074.check models[3]! input29=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

theorem span1074 : BetaIrreducible12Modes.m1074.Ranked models[3]! BetaPrefixes.p331 90 120 :=
  (((((ModeRow.Ranked.leaf (j:=90) (ids:=BetaPrefixes.p331) input0 (by decide +kernel) h0).append ((ModeRow.Ranked.leaf (j:=91) (ids:=BetaPrefixes.p331) input1 (by decide +kernel) h1).append (ModeRow.Ranked.leaf (j:=92) (ids:=BetaPrefixes.p331) input2 (by decide +kernel) h2))).append (((ModeRow.Ranked.leaf (j:=93) (ids:=BetaPrefixes.p331) input3 (by decide +kernel) h3).append (ModeRow.Ranked.leaf (j:=94) (ids:=BetaPrefixes.p331) input4 (by decide +kernel) h4)).append ((ModeRow.Ranked.leaf (j:=95) (ids:=BetaPrefixes.p331) input5 (by decide +kernel) h5).append (ModeRow.Ranked.leaf (j:=96) (ids:=BetaPrefixes.p331) input6 (by decide +kernel) h6)))).append ((((ModeRow.Ranked.leaf (j:=97) (ids:=BetaPrefixes.p331) input7 (by decide +kernel) h7).append (ModeRow.Ranked.leaf (j:=98) (ids:=BetaPrefixes.p331) input8 (by decide +kernel) h8)).append ((ModeRow.Ranked.leaf (j:=99) (ids:=BetaPrefixes.p331) input9 (by decide +kernel) h9).append (ModeRow.Ranked.leaf (j:=100) (ids:=BetaPrefixes.p331) input10 (by decide +kernel) h10))).append (((ModeRow.Ranked.leaf (j:=101) (ids:=BetaPrefixes.p331) input11 (by decide +kernel) h11).append (ModeRow.Ranked.leaf (j:=102) (ids:=BetaPrefixes.p331) input12 (by decide +kernel) h12)).append ((ModeRow.Ranked.leaf (j:=103) (ids:=BetaPrefixes.p331) input13 (by decide +kernel) h13).append (ModeRow.Ranked.leaf (j:=104) (ids:=BetaPrefixes.p331) input14 (by decide +kernel) h14))))).append ((((ModeRow.Ranked.leaf (j:=105) (ids:=BetaPrefixes.p331) input15 (by decide +kernel) h15).append ((ModeRow.Ranked.leaf (j:=106) (ids:=BetaPrefixes.p331) input16 (by decide +kernel) h16).append (ModeRow.Ranked.leaf (j:=107) (ids:=BetaPrefixes.p331) input17 (by decide +kernel) h17))).append (((ModeRow.Ranked.leaf (j:=108) (ids:=BetaPrefixes.p331) input18 (by decide +kernel) h18).append (ModeRow.Ranked.leaf (j:=109) (ids:=BetaPrefixes.p331) input19 (by decide +kernel) h19)).append ((ModeRow.Ranked.leaf (j:=110) (ids:=BetaPrefixes.p331) input20 (by decide +kernel) h20).append (ModeRow.Ranked.leaf (j:=111) (ids:=BetaPrefixes.p331) input21 (by decide +kernel) h21)))).append ((((ModeRow.Ranked.leaf (j:=112) (ids:=BetaPrefixes.p331) input22 (by decide +kernel) h22).append (ModeRow.Ranked.leaf (j:=113) (ids:=BetaPrefixes.p331) input23 (by decide +kernel) h23)).append ((ModeRow.Ranked.leaf (j:=114) (ids:=BetaPrefixes.p331) input24 (by decide +kernel) h24).append (ModeRow.Ranked.leaf (j:=115) (ids:=BetaPrefixes.p331) input25 (by decide +kernel) h25))).append (((ModeRow.Ranked.leaf (j:=116) (ids:=BetaPrefixes.p331) input26 (by decide +kernel) h26).append (ModeRow.Ranked.leaf (j:=117) (ids:=BetaPrefixes.p331) input27 (by decide +kernel) h27)).append ((ModeRow.Ranked.leaf (j:=118) (ids:=BetaPrefixes.p331) input28 (by decide +kernel) h28).append (ModeRow.Ranked.leaf (j:=119) (ids:=BetaPrefixes.p331) input29 (by decide +kernel) h29))))))


end Seven.GateBits.BetaIrreducible12Rows3
