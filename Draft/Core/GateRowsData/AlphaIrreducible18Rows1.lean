module

public import Draft.Core.GateRowsData.Suffix21112
public import Draft.Core.GateRowsData.Suffix22112
public import Draft.Core.GateRankedSpan
public import Draft.Core.GateRowsData.AlphaIrreducible18Modes
public import Draft.Core.GateRowsData.AlphaPrefixLists

@[expose] public section

/-! # Scalar-representative centre-word blocks -/

namespace Seven.GateBits.AlphaIrreducible18Rows1

def input0 : Chunk := ⟨73,
      wordBlock 15 60 0xb265a2234b5eb74609cc5adcc139b27522ed8ddda502ba09d448e8dad468aa415616ecae173c40d8db33b8b60e6ea36c0ed85eca5da98c9d195034486910d615e363d95a6415ccac886488d121a40f5a66b63636ae241d265448b8d9748b0b5e320cd239cc9b48b7b2b647b2576916d6c ++
      wordBlock 15 8 0x694b56d6ec2b5696b6b481a9da570a⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h0 : AlphaIrreducible18Modes.m1827.check models[1]! input0=true := by
  apply ModeRow.check_shared (columns := Suffix21112.fits)
  all_goals decide +kernel

def input1 : Chunk := ⟨74,
      wordBlock 15 60 0xc80b956744c696bd686c5adca1b9b276b2eed282751b5a80b54a2ac2dc4cba55765700f605ec13b84cf1486310c6618d131b667696c1cdaa6d81ec15da54ced1a2434a97b2b491ab995903b23595a74486903d221a50d82f31b57120e93282f512ba89185af348b64e6f65693364aed6c ++
      wordBlock 15 11 0x14e11da1d195bb0b6ed1ab4b5b5a6214ed2c01d92b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h1 : AlphaIrreducible18Modes.m1827.check models[1]! input1=true := by
  apply ModeRow.check_shared (columns := Suffix21112.fits)
  all_goals decide +kernel

def input2 : Chunk := ⟨75,
      wordBlock 15 60 0xda89b57192f35b5a6214ed2b855803cab3a221ca1bb63776946d6a02d520b899746b04ae163c6218d1339137516f45688ed85eca5daa8ca819da34486911491a990564eb221646b2446890d235a50f5a66b59d6c6c1798dab99a74995122e9162a0c6419ccb3a8b64e6f656932d91ec95 ++
      wordBlock 15 9 0x559dbb3ad295eceb163ab6b887b1ae5b9c⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h2 : AlphaIrreducible18Modes.m1827.check models[1]! input2=true := by
  apply ModeRow.check_shared (columns := Suffix21112.fits)
  all_goals decide +kernel

def input3 : Chunk := ⟨76,
      wordBlock 15 60 0x613ac5adca1ba917698ed8e815d460a8d154a2ac2dd1abb5982771a2636cce44d919b54b7516f45688ed81db0bd94ac91993032a0690ad221a54b5857b44f6b29235260a641646b242e4a9ca11a243481e910d287aa675a66b63712144aea845d22c2d78a83348e751b647b2576916d6c ++
      wordBlock 15 17 0x3559a7094eb2b9531a572d6ed46ec2b66eb488d5a5ec2d310ae155c8ac01e96b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h3 : AlphaIrreducible18Modes.m1827.check models[1]! input3=true := by
  apply ModeRow.check_shared (columns := Suffix21112.fits)
  all_goals decide +kernel

def input4 : Chunk := ⟨0,
      wordBlock 15 60 0x56c6b0696a6401e805703d610f44298d9d28d2568cc1a251c4b389a724d54a2a9656431c9639346440c882921e334470d1021a34c486b134630d482b28525414b191a19374698c93a7281a5086b0b211a4286943330b266a92342b2a5878b8d1a2b4852b0d563a42ce903528ae554cc35 ++
      wordBlock 15 22 0x8d199ab429c858d1af40d589ea407881a91ab2c525e88c0d1a343b4480ad01aa15e446898a5323282b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h4 : AlphaIrreducible18Modes.m1837.check models[1]! input4=true := by
  apply ModeRow.check_shared (columns := Suffix22112.fits)
  all_goals decide +kernel

def input5 : Chunk := ⟨1,
      wordBlock 15 60 0x2b405c18cc81a3442bca0ad5a62b635a99007a015c21e85a1121626446f294693230944128c269c94412c8259590c5258e4d0110626204c789d619a038688115023234c469c918123aaa2c810b1342415a74e5086b0b261612342b205654b0f171a3456987961a42c8859d23425164cf2 ++
      wordBlock 15 24 0x4a3040ccb172033460cb468842a10629105320b791a8c5220a46a531cc62232a60ad1af271a90864078815911e⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h5 : AlphaIrreducible18Modes.m1837.check models[1]! input5=true := by
  apply ModeRow.check_shared (columns := Suffix22112.fits)
  all_goals decide +kernel

def input6 : Chunk := ⟨3,
      wordBlock 15 60 0x2f445ea4dc8a01e406a9d896a62d5a803d03d610f42d089912bd2642cccc259c94412c8c86090c5258a4d11106243c4eb0cd11c35408c8d3121aa5595453021604344d12b525e44d0ca67252b4b58a14342f494332b3266a95102b225864b0f1a294c32a18161ac2cc91a128a661accf4 ++
      wordBlock 15 16 0x33548c416a5108627288419218a74a5221318910f40ce250c407881a911e⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h6 : AlphaIrreducible18Modes.m1837.check models[1]! input6=true := by
  apply ModeRow.check_shared (columns := Suffix22112.fits)
  all_goals decide +kernel

def input7 : Chunk := ⟨7,
      wordBlock 15 60 0x232a858e067111e2b405c18cc81b113b2a81d51b026464cc4a5215b1ac4581570b42254c4c88d9d1bca541cc8599184a20946134849a09441288c86090c52680881931027204eb0cd02046469091812aca560810b134244448c891e45c456314a8c2b2a5c68dd6275952c6b1d21674cf2 ++
      wordBlock 15 36 0x2d02b40a52211a53156852d18f40d688ea42acb549883423c8c1968d4075888b29d084190854206841a022c046291052a4b791a8c4e22a44148d2dac84c109d25b1cc62⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h7 : AlphaIrreducible18Modes.m1837.check models[1]! input7=true := by
  apply ModeRow.check_shared (columns := Suffix22112.fits)
  all_goals decide +kernel

def input8 : Chunk := ⟨8,
      wordBlock 15 60 0x36066e4500f203546c098a53b129485432ad316a62d5a803d03d610f4ad195e93330944128e25984b3928825919344440c9d619a24698906521aa560810b021a268c4d58c3d222247914292b525e44d0ca95a5ac50bd250ccacc99aa5644b0c961e345298793aca963586b28a661accf4 ++
      wordBlock 15 18 0x20174cca919452214882cd5443d033a06ac41989ea4a1967a101e206a50d4bd49903⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h8 : AlphaIrreducible18Modes.m1837.check models[1]! input8=true := by
  apply ModeRow.check_shared (columns := Suffix22112.fits)
  all_goals decide +kernel

def input9 : Chunk := ⟨10,
      wordBlock 15 60 0x5290ad6560d2d4c803d00d6055c4a994692a0e60d1288269c9446431c963220a487891613103344668ce1a234c469c90d52aca5608107187a415c832911122aca82963236326e8d319274e5034b0b211a4c2c24685654b0d17193756952130d261e52c0b0d161aac74903528ae5164aa9 ++
      wordBlock 15 21 0x441d2d53290c841c043808c52a61234a63335710d61a74843203c50d4d1a1da2406a85791232646⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h9 : AlphaIrreducible18Modes.m1837.check models[1]! input9=true := by
  apply ModeRow.check_shared (columns := Suffix22112.fits)
  all_goals decide +kernel

def input10 : Chunk := ⟨14,
      wordBlock 15 60 0x7b2af68a831d115ada3610ec8d5d05ba3584570a764a9ca0b9a1b48d6b4c6c3cdc69baf5a2cb5536eaf63a6cf5651cd655b54b7a278e94b3ab8d5863b4e96b4728ae963d553b531c21ba63aa0b7356e8ae286cd1cc10d82338637344eeae881d105a9a35356e7ae085c10d8a3b1a6675e ++
      wordBlock 15 22 0x1dae5daacde2d69696b694b73558d71a8ab7aaa51d6bc7431ed5c6e9d6e8f66ab063611cc9d19433a43⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h10 : AlphaIrreducible18Modes.m1837.check models[1]! input10=true := by
  apply ModeRow.check_shared (columns := Suffix22112.fits)
  all_goals decide +kernel

def input11 : Chunk := ⟨15,
      wordBlock 15 60 0xa19d5b3ab795910ba35853b0b1e35ec90bad335b1b61e6ebd68aedd66c34d9e4ca2194635906b2ad919b313c75a5914b3ab8d571eb0c5618ed3a6510d2c7aab3642ec8c60eae10dcc83a637519447aa645c62c23d8c19823367270c6e681d563baca9a15442e796085c5119c6b38f675e ++
      wordBlock 15 24 0xb729a3ca8cad3a0ba05859b6425d95c5099bc99c85310a63d5c1ac796888745756576163445690af189ecabdac⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h11 : AlphaIrreducible18Modes.m1837.check models[1]! input11=true := by
  apply ModeRow.check_shared (columns := Suffix22112.fits)
  all_goals decide +kernel

def input12 : Chunk := ⟨17,
      wordBlock 15 60 0xa9eb6442c8d5cccc63d9217354e910d235a56b5a637596eb568a6dd4dbacd8e5b3d367ab28e6b22daa696652ceae3d6182c315af4ca21a58b554ec85dab543d688f54c8b8c5735708f6286608cd9c9bc8b8627552eea5dd65046a9a35442d665cf4b9eb821b147634cce359c7b3ace75a ++
      wordBlock 15 19 0xc199c383a81a8e0e865da63b59c1eb8bd1a306cd5611cca19a42b5a970e4f68a9835460⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h12 : AlphaIrreducible18Modes.m1837.check models[1]! input12=true := by
  apply ModeRow.check_shared (columns := Suffix22112.fits)
  all_goals decide +kernel

def input13 : Chunk := ⟨21,
      wordBlock 15 60 0xae23746b354e883d519ad8dbacdbacd9e4ca2194635906b2ad919b3136a978e94b22967571ab0c169d2d81db11ca2194474b06963d557b2176466d1a60eac2adc41b990751941d688f5445a991718b055e11ec60d8d83388b0466ce4e181dd65045a2075342d8cdcf2c1078a233acecac ++
      wordBlock 15 22 0x18b1d195c19ced8eecae6ce68ead681e22d310a63d5c1b455e94870e4e9d1e313d957b595466b6756f2⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h13 : AlphaIrreducible18Modes.m1837.check models[1]! input13=true := by
  apply ModeRow.check_shared (columns := Suffix22112.fits)
  all_goals decide +kernel

def input14 : Chunk := ⟨22,
      wordBlock 15 60 0x7b59435697a54f5aa335c46c81d910b999823b1886485c953a44358ceb4c6e32dd65bad5a29b557b3d367ab2886b22de89bd4d2ceae336b46d7a5b03ca21a58b4b1eaabd90bb569855b883a1eb82af1436360cd1d9c45842b68e6f22eaa5dd654d1aa2173d2e7ae085c5118a3b1a66759 ++
      wordBlock 15 23 0xc52dab031636a91423b18c6c8d72b4ec65da63b63a15776b300f3c85a620e58da42b4886b52e2addc8bda2⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h14 : AlphaIrreducible18Modes.m1837.check models[1]! input14=true := by
  apply ModeRow.check_shared (columns := Suffix22112.fits)
  all_goals decide +kernel

def input15 : Chunk := ⟨24,
      wordBlock 15 60 0xaa335c46c21dd05ba35853b1af64a9ca91a46b5a66b636c34dc69bacda2cb756ca21acab6466f44f1d2b8d5863b48769d2d88e511ca2ba5834b1eaa9d557b4176a631ab70875416e8ae0abc2bd8d83388e74e6086c119841b8637344eeae8235103a20b5446a8adb19c1078d333ace75e ++
      wordBlock 15 27 0x176aa98c57a2a3475463340ed5c76b3768a9886559cac1a2af4a4374eb74770d58d1b2467486e9d1ecabda2a0c744569235274⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h15 : AlphaIrreducible18Modes.m1837.check models[1]! input15=true := by
  apply ModeRow.check_shared (columns := Suffix22112.fits)
  all_goals decide +kernel

def input16 : Chunk := ⟨0,
      wordBlock 15 60 0x819d1ba4895999a382a76b102f226046e8a88d5acab63816b1222254c4e98de44a20967251090c0487898813ac3046883921aa4604ab31056415c88891e45838d11a60e582b288e60a94152a205878bcd1a2b3656987932f282350c0b0d56ba420e851128ae574cc35996a483920ac823 ++
      wordBlock 15 16 0x2952a4696d6427496b32d8c8071023232a7669007201542c6add200ac023⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h16 : AlphaIrreducible18Modes.m1845.check models[1]! input16=true := by
  apply ModeRow.check_shared (columns := Suffix22112.fits)
  all_goals decide +kernel

def input17 : Chunk := ⟨1,
      wordBlock 15 60 0x25404cc09ba138490a1230a5364bac9ae8407881a94352f446440d819da2403c80d51ba2b5956c7007a01ac21e8de5321528848602206461490f13102758608ccd11c35408c90d52302559818d134647915853446a14163642c694465440b0f1bac4c3c997961aad74955330d522848a0 ++
      wordBlock 15 36 0x2d4326a8cd5202646212160a5017822f546e1111326265264b075081a57188a052a4b68a7715206a441612c27496b331b26d6102342c688791282b74804710d63549226⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h17 : AlphaIrreducible18Modes.m1845.check models[1]! input17=true := by
  apply ModeRow.check_shared (columns := Suffix22112.fits)
  all_goals decide +kernel

def input18 : Chunk := ⟨3,
      wordBlock 15 60 0x56a3033a21a92c635526ba5206a4e951c4b4ca42848c2205640d4bd11d95405680d512322744c8cad316a6402b806b2b44967251092c6440c98819a2386a811910724355457031a268c82b2c1c5cc8dc6260e4ea30b1a67115953456a58d61ac20e95532ba6679120e271891412a8c8e2 ++
      wordBlock 15 33 0x1ab15a044aa0b5891a5311088b918812b02d52a4ca12846b195e295862284595291052a4a749b634e64a40d6d14274941736548071195305664c90072163⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h18 : AlphaIrreducible18Modes.m1845.check models[1]! input18=true := by
  apply ModeRow.check_shared (columns := Suffix22112.fits)
  all_goals decide +kernel

def input19 : Chunk := ⟨7,
      wordBlock 15 60 0x84e931b26d11d1a3b0aa9d15a1c6a98d8c4a8099813842d325d6523425084a82b3c969948509131230a5364bac2f446468ed11dac44e899195a62b595a9912a6368c6f295a24a212884860230a4c409d62143469891812acc0c689a3222247915082b0aa1414a1c2a0858c6eb13acccf2 ++
      wordBlock 15 52 0x211a844e03314982d426260d40a3304e04a4c1685426888d129526221aa14e15315088999aa40cc8d72046c4f129325280b54978233046c4d3d129085264b4696a2425084d929d2560cd4c26306281184247088a122a0a549a9936989b45399291a⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h19 : AlphaIrreducible18Modes.m1845.check models[1]! input19=true := by
  apply ModeRow.check_shared (columns := Suffix22112.fits)
  all_goals decide +kernel

def input20 : Chunk := ⟨8,
      wordBlock 15 60 0x201c4654c159d1a401c858e067169935526ba5206a4e94a82a389679102b206a50d4bd1191a3b2a80ad01aa82b56c6b532015c035816b12163674ad14b2b258e4d11103334488391a624354ab2a8ae268c82b91e454213a8ca9999c45c68d15a759586b083a515cae999e448389c648e2 ++
      wordBlock 15 30 0x168512a82d62458d1ae400d2d52a3c94842d445ab90b5a206ca33981a42149ca2561919452a4b791a9936b26d8d379291a52a70b9a570cd95⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h20 : AlphaIrreducible18Modes.m1845.check models[1]! input20=true := by
  apply ModeRow.check_shared (columns := Suffix22112.fits)
  all_goals decide +kernel

def input21 : Chunk := ⟨10,
      wordBlock 15 60 0x8699204e44c494398e935d080f102b286a6440e0a9dac403c80ad01aa05e44c0ad315acad4c803d00ae01ac485251094412cac86092c6440c90f13102758608d0a1a34c486a91812acc085882a688d4a1ac1594473054b0f179a36566eb132f27595046b0d56ba4288945730d520ac823 ++
      wordBlock 15 27 0x121c252e10138c5d2160a1294992c5d29d0842948529105858dce291a584b098213a4b4c96c6408c8ca982b402a887a011c435⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h21 : AlphaIrreducible18Modes.m1845.check models[1]! input21=true := by
  apply ModeRow.check_shared (columns := Suffix22112.fits)
  all_goals decide +kernel

def input22 : Chunk := ⟨14,
      wordBlock 15 60 0x6c1ce08dcb1bb2ba82b5656d11dcb5c41d8b3b32f6c15632ac98193a34886952e9d1ed650cea4c149d2b795910b235746b0b1e488c9539aa7488691ad6b2d879b8d5a2bb553b0d763a359578e94b3ab8d6963d552c179ccd512ba9d382d71ba3bacb9e59d65b2f379ab5d36caf65aed74 ++
      wordBlock 15 54 0x1cb9bb73ab3b767717766ee6ec36e536653173a33b83b9a2c3559a6514eb345868f26ee36e736753163a32b83399073666b0476c4f20aec8d7446ed65db1dc15bb2b76b330766cecde4c9799d63460696af66a92f5310add363cac95e4b5cab3a223495eb74⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h22 : AlphaIrreducible18Modes.m1845.check models[1]! input22=true := by
  apply ModeRow.check_shared (columns := Suffix22112.fits)
  all_goals decide +kernel

def input23 : Chunk := ⟨15,
      wordBlock 15 60 0xc18db295923326064e8d215a54b58574e8f689ed65260a58d5b46b795850b20764430b1e485cd53ad675b1b61e6eb36eb1a2836466f44f1d2b2f5860b5a36c0f28868a0d2c7b21582f3850a0bd71b31506374ce64c1198c2b9a274d8eaa68635103a8a15346e3a5cf2c10ad97ad366d74 ++
      wordBlock 15 39 0x1835b60ed3acaf45a2a347933847150e6aa889d330bb0b9b1ad60ed5c606aed8e899d585bb4576b300f62c6cda39bc992f33ac68c0f6169365310ad8d64cb2506559d265add1b2b5a23⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h23 : AlphaIrreducible18Modes.m1845.check models[1]! input23=true := by
  apply ModeRow.check_shared (columns := Suffix22112.fits)
  all_goals decide +kernel

def input24 : Chunk := ⟨17,
      wordBlock 15 60 0x6f14e58ed70db8cc18d883b6716d54632ac919a4434a97110e9d1ecabda2a48d49d29635850b2078c4324464a9cd53a40f5a66b63b553b3c994434506b2ad919b54b7a278e94b3ac715a74b5a36c0f2a8e963da98c2d5c283b8ca9d3738b05ae732608ce68a86354d1b8e974cb081e288 ++
      wordBlock 15 42 0x332b32a86b4b495982b318d634ad635c54398a7488ed4682b5195a9e37112ec666e2a5114e32d99e8e2da04ed8e81ad133bb2b80af15862c6cd9d9bc9a5ad6c6add364cb25ae888d265ad45b2b3751⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h24 : AlphaIrreducible18Modes.m1845.check models[1]! input24=true := by
  apply ModeRow.check_shared (columns := Suffix22112.fits)
  all_goals decide +kernel

def input25 : Chunk := ⟨21,
      wordBlock 15 60 0x6cadb29592334856910d2a5ac2ba747b44f6b29235260a4e94b1ab68d732b2078c43242e508cd53a40f48d6943d698dd66dd66cf26510d141b54b7a278e94c22b8d5860b4e96b46d81e510d141aaa7642ed4c70a0ea671506732608cc615c5039a2a18d440ea2854d1b9e582170a1e34c ++
      wordBlock 15 37 0x3066634ad1a1da1bc54a2274cc2e855d85c11b844f0a5e6c6d131aa85bc15ac1da88e261ca1bb4c76b344ceac2dda2bb598b1b368e6f268c0f616b635932c933a2234996b43⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h25 : AlphaIrreducible18Modes.m1845.check models[1]! input25=true := by
  apply ModeRow.check_shared (columns := Suffix22112.fits)
  all_goals decide +kernel

def input26 : Chunk := ⟨22,
      wordBlock 15 60 0x6286dac5ba8b78a72c74216acadae1b6176e32e1adcb5daa8c655a42b4887b2af68ab68d903b235858f242e488cd53a40f48d6943d699ad8db8d3759b553b3c9944338c6b2ade8a9675308b607a58f642ed1a616aea65dc654e9b9c582d5cd13aa9a2075346e796288cd32da66d74ecb5 ++
      wordBlock 15 40 0x6a82d69696b64b1d216c58dc543b5177294656a78dd8cc5518d733816953d616d546d78e8e2d93ae50ddacbb63a9537657015e09dc5618d1336766f26932f216c846499cab3a2235a1b103⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h26 : AlphaIrreducible18Modes.m1845.check models[1]! input26=true := by
  apply ModeRow.check_shared (columns := Suffix22112.fits)
  all_goals decide +kernel

def input27 : Chunk := ⟨24,
      wordBlock 15 60 0xd111a4af5a1eb746286ecaea0ada23b61770d593034857110e9d1ecabdaca4c149d2a305903ba358c43242e910d235a50f54ceb4cb4576eb361aec746b2b4c22b2f571ab0c16c0f2886963d90bb53182f399aa25784af1ba308570c0eeb2881d510b8e9850f14466996cbcde6ad95ed74 ++
      wordBlock 15 48 0x7a88edceacedd9d6ec36e528cebd4ca7595c0b485eb7362c6e0adda1d195ba05742b0a5e328c6b99c0b3b0e8986698d999b40ec9dda88c4adca1bb4c76b340d6ecaddacc13b85cf1a2325e6758d181a4cbd9aa4bd4c4324ce559⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h27 : AlphaIrreducible18Modes.m1845.check models[1]! input27=true := by
  apply ModeRow.check_shared (columns := Suffix22112.fits)
  all_goals decide +kernel

theorem span1827 : AlphaIrreducible18Modes.m1827.Ranked models[1]! AlphaPrefixes.p32 30 34 :=
  (((ModeRow.Ranked.leaf (j:=30) (ids:=AlphaPrefixes.p32) input0 (by decide +kernel) h0).append (ModeRow.Ranked.leaf (j:=31) (ids:=AlphaPrefixes.p32) input1 (by decide +kernel) h1)).append ((ModeRow.Ranked.leaf (j:=32) (ids:=AlphaPrefixes.p32) input2 (by decide +kernel) h2).append (ModeRow.Ranked.leaf (j:=33) (ids:=AlphaPrefixes.p32) input3 (by decide +kernel) h3)))

theorem span1837 : AlphaIrreducible18Modes.m1837.Ranked models[1]! AlphaPrefixes.p31 0 12 :=
  ((((ModeRow.Ranked.leaf (j:=0) (ids:=AlphaPrefixes.p31) input4 (by decide +kernel) h4).append ((ModeRow.Ranked.leaf (j:=1) (ids:=AlphaPrefixes.p31) input5 (by decide +kernel) h5).append (ModeRow.Ranked.leaf (j:=2) (ids:=AlphaPrefixes.p31) input6 (by decide +kernel) h6))).append ((ModeRow.Ranked.leaf (j:=3) (ids:=AlphaPrefixes.p31) input7 (by decide +kernel) h7).append ((ModeRow.Ranked.leaf (j:=4) (ids:=AlphaPrefixes.p31) input8 (by decide +kernel) h8).append (ModeRow.Ranked.leaf (j:=5) (ids:=AlphaPrefixes.p31) input9 (by decide +kernel) h9)))).append (((ModeRow.Ranked.leaf (j:=6) (ids:=AlphaPrefixes.p31) input10 (by decide +kernel) h10).append ((ModeRow.Ranked.leaf (j:=7) (ids:=AlphaPrefixes.p31) input11 (by decide +kernel) h11).append (ModeRow.Ranked.leaf (j:=8) (ids:=AlphaPrefixes.p31) input12 (by decide +kernel) h12))).append ((ModeRow.Ranked.leaf (j:=9) (ids:=AlphaPrefixes.p31) input13 (by decide +kernel) h13).append ((ModeRow.Ranked.leaf (j:=10) (ids:=AlphaPrefixes.p31) input14 (by decide +kernel) h14).append (ModeRow.Ranked.leaf (j:=11) (ids:=AlphaPrefixes.p31) input15 (by decide +kernel) h15)))))

theorem span1845 : AlphaIrreducible18Modes.m1845.Ranked models[1]! AlphaPrefixes.p31 0 12 :=
  ((((ModeRow.Ranked.leaf (j:=0) (ids:=AlphaPrefixes.p31) input16 (by decide +kernel) h16).append ((ModeRow.Ranked.leaf (j:=1) (ids:=AlphaPrefixes.p31) input17 (by decide +kernel) h17).append (ModeRow.Ranked.leaf (j:=2) (ids:=AlphaPrefixes.p31) input18 (by decide +kernel) h18))).append ((ModeRow.Ranked.leaf (j:=3) (ids:=AlphaPrefixes.p31) input19 (by decide +kernel) h19).append ((ModeRow.Ranked.leaf (j:=4) (ids:=AlphaPrefixes.p31) input20 (by decide +kernel) h20).append (ModeRow.Ranked.leaf (j:=5) (ids:=AlphaPrefixes.p31) input21 (by decide +kernel) h21)))).append (((ModeRow.Ranked.leaf (j:=6) (ids:=AlphaPrefixes.p31) input22 (by decide +kernel) h22).append ((ModeRow.Ranked.leaf (j:=7) (ids:=AlphaPrefixes.p31) input23 (by decide +kernel) h23).append (ModeRow.Ranked.leaf (j:=8) (ids:=AlphaPrefixes.p31) input24 (by decide +kernel) h24))).append ((ModeRow.Ranked.leaf (j:=9) (ids:=AlphaPrefixes.p31) input25 (by decide +kernel) h25).append ((ModeRow.Ranked.leaf (j:=10) (ids:=AlphaPrefixes.p31) input26 (by decide +kernel) h26).append (ModeRow.Ranked.leaf (j:=11) (ids:=AlphaPrefixes.p31) input27 (by decide +kernel) h27)))))


end Seven.GateBits.AlphaIrreducible18Rows1
