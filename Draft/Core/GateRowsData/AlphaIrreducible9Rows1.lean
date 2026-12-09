module

public import Draft.Core.GateComputedColumn
public import Draft.Core.GateRowsData.Suffix21211
public import Draft.Core.GateRowsData.Suffix22211
public import Draft.Core.GateRankedSpan
public import Draft.Core.GateRowsData.AlphaIrreducible9Modes
public import Draft.Core.GateRowsData.AlphaPrefixLists

@[expose] public section

/-! # Scalar-representative centre-word blocks -/

namespace Seven.GateBits.AlphaIrreducible9Rows1

def input0 : Chunk := ⟨73,
      wordBlock 15 55 0x143ba8715c5ed111a531c4cd05ea8d9532aa8160b5c56b8d87254e54cd221a46b4aceb1ad699ad669675c70c51ac2218cab1a270e8e221c54b9ac748ce9d1dcad060a19d51d2e675d1ac1118443154e359708d43cae305d10c153846b142b8607344eaa6a68e085⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h0 : AlphaIrreducible9Modes.m879.check models[1]! input0=true := by
  apply ModeRow.check_shared (columns := Suffix21211.fits)
  all_goals decide +kernel

def input1 : Chunk := ⟨74,
      wordBlock 15 53 0x506ec6e3a2828716351cac7417a83854caaa57735b095e132c541a217488691ad6c6d655dd55513b8e182071a5e9636110e221dcad060a19d4346a795ccec2218c431acb0a9708ce215ccabba2a1e5540ee8860a9c2b2e181cd13aa9a20773cb081e288⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h1 : AlphaIrreducible9Modes.m879.check models[1]! input1=true := by
  apply ModeRow.check_shared (columns := Suffix21211.fits)
  all_goals decide +kernel

def input2 : Chunk := ⟨75,
      wordBlock 15 57 0x50e6d2578ac3199d4e2b8bce179c4cb994a0bd51b2a655903b23571b2e6b5d2bc23184af140e4a9ca99a46b4aceb63d2c6c221c3a5060a19d43468885474a9e5546ae235ccec22185330b1e31060e8c2a5c233a6077458567181e3637344eaa5dd65046a2075346e3a6288⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h2 : AlphaIrreducible9Modes.m879.check models[1]! input2=true := by
  apply ModeRow.check_shared (columns := Suffix21211.fits)
  all_goals decide +kernel

def input3 : Chunk := ⟨76,
      wordBlock 15 54 0x34996951c631958d85430b57132f655ed65118a8d9532aa95d903c16b846324464a9ca99a21748d6959d6b3ad8d8223595a089a58dc3a38887358e9d1dcad060a2215182a3a54f2c620e215ccad074aa077182e88308570c0e689d54bbaca9a371d3144634c⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h3 : AlphaIrreducible9Modes.m879.check models[1]! input3=true := by
  apply ModeRow.check_shared (columns := Suffix21211.fits)
  all_goals decide +kernel

def input4 : Chunk := ⟨0,
      wordBlock 15 56 0x9419308a6429922324689311274491892a5054ada97222f34680cd95a6064cbca089411a96b5898b5d210642de94072a46574ccb528525414d0c9ba34e9ca069421c234850d30b266a94052a2a5654b8d17b234566c8d327286352c6b0d563a2d6c851d0b3a554cad9⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h4 : AlphaIrreducible9Modes.m883.check models[1]! input4=true := by
  apply ModeRow.check_shared (columns := Suffix22211.fits)
  all_goals decide +kernel

def input5 : Chunk := ⟨1,
      wordBlock 15 58 0x10b5c0de2b10a0ad42d2c555a99087a16342e0944732148019006324480191272b6b8007124224ac6da2a4056d4d019bb44c0c9979424296b5898b5d214842de996b3369339274e585908d25464cac2a205640d159bac4c3c99393af286252c6b0d163ac28c85912ab261a4cf2⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h5 : AlphaIrreducible9Modes.m883.check models[1]! input5=true := by
  apply ModeRow.check_shared (columns := Suffix22211.fits)
  all_goals decide +kernel

def input6 : Chunk := ⟨3,
      wordBlock 15 60 0x81bc5064a84264650a0a169439421e858d3214803192032448019124224e800d1254a0a97222f346ed1303265a4ed2a1216b92d74841d2a46574cc05996b3368a1495a92f2299c94ad2c62850d28665664cd5280a5440ac8971a2f6468a4dd6261950c0a5896392d6c851d0b3a554cc35⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h6 : AlphaIrreducible9Modes.m883.check models[1]! input6=true := by
  apply ModeRow.check_shared (columns := Suffix22211.fits)
  all_goals decide +kernel

def input7 : Chunk := ⟨7,
      wordBlock 15 60 0x2b105680b83170e36069919428285a5286a5214a82c4558ab0a8215a42c685a10b82541caa3990a6488c919db5449889395b5c491892b1b78ada972236526ed132d276952d6b132548ccb499b46c653394cac2a205444b8d1b23375899393aca86050c4b1d2144428c95572ab264accf2 ++
      wordBlock 15 13 0x295885e112a48da99a042d68d2206f44d02a105464a949585⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h7 : AlphaIrreducible9Modes.m883.check models[1]! input7=true := by
  apply ModeRow.check_shared (columns := Suffix22211.fits)
  all_goals decide +kernel

def input8 : Chunk := ⟨8,
      wordBlock 15 60 0x4ee4a50d4a429505a99087a1634af499d876d10032b6c800d1b78a0894152c0c6cacdda296b841d0a4216f4a9195d3301665accda285256a4b88979134326c654ad2d62850d28665664cd5280a5440a8895912c3c5c64bd91b23375898653aca96252c6b0d6144428e85992aa656ccc35 ++
      wordBlock 15 5 0x19a281bc5464a94a611⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h8 : AlphaIrreducible9Modes.m883.check models[1]! input8=true := by
  apply ModeRow.check_shared (columns := Suffix22211.fits)
  all_goals decide +kernel

def input9 : Chunk := ⟨10,
      wordBlock 15 60 0x85412832511ca99954730566111923400a8931127449089225054ada97222f34680cd94a65e4ed2a0894b5ac4c5ae9083a1484a0395233014a82971136326e8d319274e5034a10d6164234280a5454aca961e2e345ec8d159b23375699393aca80350c6a5814b1ac745ad90a22554cc34 ++
      wordBlock 15 4 0x42d66c0cd88c22c⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h9 : AlphaIrreducible9Modes.m883.check models[1]! input9=true := by
  apply ModeRow.check_shared (columns := Suffix22211.fits)
  all_goals decide +kernel

def input10 : Chunk := ⟨14,
      wordBlock 15 60 0x735741ae895d4c5a9eb71b2e8d609ec26b853b1af6374cd539cc992734957b65493ab6cd922c923a48f5b6304e7364e9add363a91a2475366e265d35c12b8db334f31ab7086e98ddd1d0f5aa0b7356e8ae15ec50d9a3b3a73046610cc6d5cd13a4ca087437a882d4d1c20785af147634c ++
      wordBlock 15 7 0xe64e93a54cdc6cd92a748d399a⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h10 : AlphaIrreducible9Modes.m883.check models[1]! input10=true := by
  apply ModeRow.check_shared (columns := Suffix22211.fits)
  all_goals decide +kernel

def input11 : Chunk := ⟨15,
      wordBlock 15 60 0xba3582d715062b4c6e99cc9a4abdb5adb55b7ac916495d6d6c2558c2ba6b74d8eed282750c6a8a15482e265cdac12b8a43184630ec6d99c8983ab8437320e98dd465075a23d5116a64611ec60d9d39842b8627120e681dd65045a1bd441aa245510b8e973cae916106c2d78a2338d675e ++
      wordBlock 15 8 0xade4f25696758dad2c6e16a8675ce2⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h11 : AlphaIrreducible9Modes.m883.check models[1]! input11=true := by
  apply ModeRow.check_shared (columns := Suffix22211.fits)
  all_goals decide +kernel

def input12 : Chunk := ⟨17,
      wordBlock 15 60 0xa98b53a6a845cecba3582d7188631ec6e99aa739967726490d245a4abdb4a491648b24ae922d6d2c139c2439b27522eed28275450aa4174cb04ae308c61d8db334ce722a1eb718b08f6286cd1cc215843386070c4eaa5dd4bbaca08d437a8835448a9a35442e395cf5c51d8c831a6675a ++
      wordBlock 15 12 0xb235a441ac8bc9560bce141c2d399a7532ee6682f5460⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h12 : AlphaIrreducible9Modes.m883.check models[1]! input12=true := by
  apply ModeRow.check_shared (columns := Suffix22211.fits)
  all_goals decide +kernel

def input13 : Chunk := ⟨21,
      wordBlock 15 60 0xba358ab315a67327b6b5b7b5b5b8487146e9b1d48bbb4a2475156a905c4cb9b58257091e290c61d9a6739167696156e20dcc85075a88b532308f6306c6c0c115841b1b570c0e189c4839a07498eaadd563baca08d437a8835448a9a15446e3a5cf2ba45820f081e16bc5198d23348e759 ++
      wordBlock 15 2 0x1d4cd519⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h13 : AlphaIrreducible9Modes.m883.check models[1]! input13=true := by
  apply ModeRow.check_shared (columns := Suffix22211.fits)
  all_goals decide +kernel

def input14 : Chunk := ⟨22,
      wordBlock 15 60 0x7334ea65d51bb8c77335316a74d4f5aa1154a6e665ce2b9d984af0b1e310c6e99aa73b167727b64f6d2c91e495d6d7adb184ab8a07364ea45dda50c6aa41736b091e143c5218c231b66699cd3cc2adc41d0f5b9ab82af1436360cd1d9c45842b086a1bd440ea6ae103c51d8d23348e759 ++
      wordBlock 15 12 0xc2e6f689ed655016b22f256c6d6b23611cc279c4438ab⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h14 : AlphaIrreducible9Modes.m883.check models[1]! input14=true := by
  apply ModeRow.check_shared (columns := Suffix22211.fits)
  all_goals decide +kernel

def input15 : Chunk := ⟨24,
      wordBlock 15 60 0xaa3354a6e365d1ac26b853b0b1e310c6bd8dd3354e732cea2d245ed93db5a499493ac916490c923a48f5b6304e7140e6c9d48d123aa417132e996290c6d99a6739167696156e10dc41ba6377475416e8ae15ece22c10d82338637120e689d263aa97757410ea88e083c5118c833ace75e ++
      wordBlock 15 11 0xc2cdacad64ecad2e2adccd3aa3a0bd41ae89ad508⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h15 : AlphaIrreducible9Modes.m883.check models[1]! input15=true := by
  apply ModeRow.check_shared (columns := Suffix22211.fits)
  all_goals decide +kernel

def input16 : Chunk := ⟨0,
      wordBlock 15 60 0x899c440c8da204642d685b2042c0da81bd1344a07141e2c1c6c0cdc626464ea2a05541aa943844708ae1634a0e9447321667119233b6489311274495282a56d4d031b2b376898153b4a82352d7083a16f4c0399b45e54d0f2d63959c5014aca97b536466eb1327275952c6b5ae101cade ++
      wordBlock 15 9 0x140d2f1aa04d6a9c22695cc8566054c0f2⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h16 : AlphaIrreducible9Modes.m885.check models[1]! input16=true := by
  apply ModeRow.check_shared (columns := Suffix22211.fits)
  all_goals decide +kernel

def input17 : Chunk := ⟨1,
      wordBlock 15 60 0x81bc6c0cdc6264650a0a17a1714a23982b322265019204498adb2001c490892a5480ada17222f346818d95a6064cbca1216242d74841d0a5616f4a03980b32d4ad61710503ca11a11ac28585e52b38a0295102b2a5c68bd91a2b4c3c99213272860586ab5b21034288859d28ae56f4c35 ++
      wordBlock 15 4 0x95dc8d8d338234c⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h17 : AlphaIrreducible9Modes.m885.check models[1]! input17=true := by
  apply ModeRow.check_shared (columns := Suffix22211.fits)
  all_goals decide +kernel

def input18 : Chunk := ⟨3,
      wordBlock 15 60 0x843d0a82571100632406488ed92005400c89211272b69800b124624a94152b6a5c80b91179a37646ed1303265e4ed2a1214272c4c85210b6a548cae999b33368b1a97102f2a6c68dd126354ce89d3140f284685e532a666894052e346eb130f275950c0b1d16b6420685110b3a554cad9 ++
      wordBlock 15 3 0x10214a0f2d51⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h18 : AlphaIrreducible9Modes.m885.check models[1]! input18=true := by
  apply ModeRow.check_shared (columns := Suffix22211.fits)
  all_goals decide +kernel

def input19 : Chunk := ⟨7,
      wordBlock 15 57 0x14152b6a5c88bcd1b2b4c0c9979411a84e52d6b1316ba420e85210a5616d4a0395212a46574cc052a0656b0b88281e508ca565630428585e52a20a0194052a205654b0f171a2f6468acd901b234c3c9921327280350c0a58d61aac745ad9081614442ce95532b6661acc95⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h19 : AlphaIrreducible9Modes.m885.check models[1]! input19=true := by
  apply ModeRow.check_shared (columns := Suffix22211.fits)
  all_goals decide +kernel

def input20 : Chunk := ⟨8,
      wordBlock 15 60 0x50a0a50d6a62d51954133a48029923400d001a248c495282a5480a9195b52e445e68d019b2b37649819411a84852d6b132501ca9195d3336666d142b2a065e54d8d1ba24c6a99d13a62959951132a666895102c3c5c68bda1a2b36446eb132627595006a1814b1ac745ad928ae56cccf2 ++
      wordBlock 15 4 0x2b0a5838bc61b8c⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h20 : AlphaIrreducible9Modes.m885.check models[1]! input20=true := by
  apply ModeRow.check_shared (columns := Suffix22211.fits)
  all_goals decide +kernel

def input21 : Chunk := ⟨10,
      wordBlock 15 60 0x810b037a26895082a566c0cdc628155056a0d5428294352a2b05610f422384570b1a5074a9995412b448031922324676c9003224c449d001624844912a46680cd959bb45046a1214b4ac05841d2a4265accda285668794acad63943d2a20a881a2b36466eb14302c3584070b3a56cccf2 ++
      wordBlock 15 9 0x19953b2aa07625491b4334481190b5a16c⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h21 : AlphaIrreducible9Modes.m885.check models[1]! input21=true := by
  apply ModeRow.check_shared (columns := Suffix22211.fits)
  all_goals decide +kernel

def input22 : Chunk := ⟨14,
      wordBlock 15 60 0xa9d3740ee95e099c16b84af1a1e685cd6ac939a48b4957b6b493292756deb24792474916923d6d6c615cd939b574d8eed282750c6a9b3537ae6d5d32c12b8daf1b6676960e8c6b1c42b995a0e943ca88d5446c606c119842b1b5712ae689d2650dea207513aa68dd22c2d78c8f1a66691 ++
      wordBlock 15 16 0x74ad742f352dccac6b99d859da58dacad2e615ccd3a4674bd417a83654c6⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h22 : AlphaIrreducible9Modes.m885.check models[1]! input22=true := by
  apply ModeRow.check_shared (columns := Suffix22211.fits)
  all_goals decide +kernel

def input23 : Chunk := ⟨15,
      wordBlock 15 60 0x60bce179c44399a748ce979dc6546ca8e971b3095e14cc2e98ad718d6332ce64d255eda56deb24592575b5b8a07364eed282650c6a2475142a905c4cc247850f1486308c6d79c898d65074ba218c0f1b1e688ce20c1198da38607120e689dd65046a1bd5122a265510ba418d33348671a ++
      wordBlock 15 13 0x3a56ba31ac0de5ad2de6910f6b30ae3c95a59d636b2b66b23⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h23 : AlphaIrreducible9Modes.m885.check models[1]! input23=true := by
  apply ModeRow.check_shared (columns := Suffix22211.fits)
  all_goals decide +kernel

def input24 : Chunk := ⟨17,
      wordBlock 15 60 0x733543a6a6354e9ba358c4318d6332cd0b9ad739967746491493ab6f5922c923a48b5b4b04e630ae139cd93a6c7522eed282750c6a9b37132e6d5d32c1238a43390676c6152e119dd15446a99d7347054e159cd119d31842b1b570c0e241cd13a4c7759411a86f5c74ba4582171446320 ++
      wordBlock 15 7 0x1646b48833b26b2b95a5c2f3888⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h24 : AlphaIrreducible9Modes.m885.check models[1]! input24=true := by
  apply ModeRow.check_shared (columns := Suffix22211.fits)
  all_goals decide +kernel

def input25 : Chunk := ⟨21,
      wordBlock 15 60 0x6b2af2569675320a645593b4486891d2c7ac8dc2f38887132e2a5ccd3a99754151b2a3a54e9aa577142e3662b5c6218c6b1996374ce119cc9a4abdb47b6b5b6ab6f6923d6d6e121cd93a90aa4171231b6384674c0ea22a81dc60ba218a17344671070c0e241cd13aa9a89153471a6671a ++
      wordBlock 15 14 0x1ad638817b594bcaa2256f2c6059217481e959d6b3ad8da24344c⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h25 : AlphaIrreducible9Modes.m885.check models[1]! input25=true := by
  apply ModeRow.check_shared (columns := Suffix22211.fits)
  all_goals decide +kernel

def input26 : Chunk := ⟨22,
      wordBlock 15 60 0x7718ee6aa3054e9b9c573a6e8d6099cd0b9ad739967747b64f6d2b6f6495d241a48f5b5b04e630ae121c503a6c7520eeca82750c6a8a1537aa905c4cb9b3824704ae7696152e981d445446a99d540ee68e0a9c2b39d31842b1b570c0e245d243baca08d437aa885cf2ba458217348e71a ++
      wordBlock 15 16 0xc2e2d6d5a2334886953a4435ace151689cd656c6ceb2360bcc655c4cba74⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h26 : AlphaIrreducible9Modes.m885.check models[1]! input26=true := by
  apply ModeRow.check_shared (columns := Suffix22211.fits)
  all_goals decide +kernel

def input27 : Chunk := ⟨24,
      wordBlock 15 60 0xa0d9433aa74d508b9c574af05ae12bc2658d0f1ba324e6920f6d69276490d245adad84ab1857090e281cdaba6c7520eed2826504ea9b35482e6d5d32c245850f1b63074710ae981d4450f2a235540f181e363608cc215c3038957344e931d54d046a1b5437a881d4d1b9e585af191e34c ++
      wordBlock 15 12 0xd153a283442e910d235a5672b4e8956344e2a5ccd505e⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h27 : AlphaIrreducible9Modes.m885.check models[1]! input27=true := by
  apply ModeRow.check_shared (columns := Suffix22211.fits)
  all_goals decide +kernel

def input28 : Chunk := ⟨0,
      wordBlock 15 60 0xb8c57356e8ae0abc2bd8a1b1836360cd1d9c473a714282f2c6c71338a8185acac6b9c413a6184612b2e65550f3a8837453182668a2a0056b4b89179236366e9133b27495036a101616ac6460ecc2b58d6b880732508da14042f69513334a87b511ba8815326a8060adc2b78a031806364 ++
      wordBlock 15 60 0x303688d913b236464c8c9d99d234ad6b5af6b6056c42d895b132693b52f6aded644ac8de4add225a46f4adeb49d6b650a4a8295a92e225e44d0c9b19374698c9339274e5034a10d4ad2c2c58c4b58983ab1ab7086e20dcc83a637518ee8e11a428685e92b326564cd5a1eb5116a645505 ++
      wordBlock 15 9 0x31ac691143ca930591ac2b392a74886b4c⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h28 : AlphaIrreducible9Modes.m896.check models[1]! input28=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input29 : Chunk := ⟨0,
      wordBlock 15 60 0xc6c79c433a615022b5458ccb899ba54e96a1114ae2c2e58ccc1c1c223994751aee96140c2f1943b2a366174cd6a0e14462a655502b8cd735b0546118c5038d87389e74b285a5400ad697122f246e9140dac6460ecc2b5c2039927512ee921404a89a0ed5326e695d12c2378d93344e749 ++
      wordBlock 15 60 0x6b5af691ed6c02d806d02b6256c4c9a4c94bdab6956f6b23792b72a4e912d2b7ad275ad942b2a0656b0b1a9710343c6c68dd126354ce89d3140f284652b2b1816b1b0746152c6b1c233885732aea21dd1423585e530ae668d074a1e5446aa2354ceaa077346e8860a9c2358567142e303 ++
      wordBlock 15 17 0x1b1944e899ca17a4488895332b080d99003236664901b2076448089d91b234ad⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h29 : AlphaIrreducible9Modes.m898.check models[1]! input29=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

theorem span879 : AlphaIrreducible9Modes.m879.Ranked models[1]! AlphaPrefixes.p32 30 34 :=
  (((ModeRow.Ranked.leaf (j:=30) (ids:=AlphaPrefixes.p32) input0 (by decide +kernel) h0).append (ModeRow.Ranked.leaf (j:=31) (ids:=AlphaPrefixes.p32) input1 (by decide +kernel) h1)).append ((ModeRow.Ranked.leaf (j:=32) (ids:=AlphaPrefixes.p32) input2 (by decide +kernel) h2).append (ModeRow.Ranked.leaf (j:=33) (ids:=AlphaPrefixes.p32) input3 (by decide +kernel) h3)))

theorem span883 : AlphaIrreducible9Modes.m883.Ranked models[1]! AlphaPrefixes.p31 0 12 :=
  ((((ModeRow.Ranked.leaf (j:=0) (ids:=AlphaPrefixes.p31) input4 (by decide +kernel) h4).append ((ModeRow.Ranked.leaf (j:=1) (ids:=AlphaPrefixes.p31) input5 (by decide +kernel) h5).append (ModeRow.Ranked.leaf (j:=2) (ids:=AlphaPrefixes.p31) input6 (by decide +kernel) h6))).append ((ModeRow.Ranked.leaf (j:=3) (ids:=AlphaPrefixes.p31) input7 (by decide +kernel) h7).append ((ModeRow.Ranked.leaf (j:=4) (ids:=AlphaPrefixes.p31) input8 (by decide +kernel) h8).append (ModeRow.Ranked.leaf (j:=5) (ids:=AlphaPrefixes.p31) input9 (by decide +kernel) h9)))).append (((ModeRow.Ranked.leaf (j:=6) (ids:=AlphaPrefixes.p31) input10 (by decide +kernel) h10).append ((ModeRow.Ranked.leaf (j:=7) (ids:=AlphaPrefixes.p31) input11 (by decide +kernel) h11).append (ModeRow.Ranked.leaf (j:=8) (ids:=AlphaPrefixes.p31) input12 (by decide +kernel) h12))).append ((ModeRow.Ranked.leaf (j:=9) (ids:=AlphaPrefixes.p31) input13 (by decide +kernel) h13).append ((ModeRow.Ranked.leaf (j:=10) (ids:=AlphaPrefixes.p31) input14 (by decide +kernel) h14).append (ModeRow.Ranked.leaf (j:=11) (ids:=AlphaPrefixes.p31) input15 (by decide +kernel) h15)))))

theorem span885 : AlphaIrreducible9Modes.m885.Ranked models[1]! AlphaPrefixes.p31 0 12 :=
  ((((ModeRow.Ranked.leaf (j:=0) (ids:=AlphaPrefixes.p31) input16 (by decide +kernel) h16).append ((ModeRow.Ranked.leaf (j:=1) (ids:=AlphaPrefixes.p31) input17 (by decide +kernel) h17).append (ModeRow.Ranked.leaf (j:=2) (ids:=AlphaPrefixes.p31) input18 (by decide +kernel) h18))).append ((ModeRow.Ranked.leaf (j:=3) (ids:=AlphaPrefixes.p31) input19 (by decide +kernel) h19).append ((ModeRow.Ranked.leaf (j:=4) (ids:=AlphaPrefixes.p31) input20 (by decide +kernel) h20).append (ModeRow.Ranked.leaf (j:=5) (ids:=AlphaPrefixes.p31) input21 (by decide +kernel) h21)))).append (((ModeRow.Ranked.leaf (j:=6) (ids:=AlphaPrefixes.p31) input22 (by decide +kernel) h22).append ((ModeRow.Ranked.leaf (j:=7) (ids:=AlphaPrefixes.p31) input23 (by decide +kernel) h23).append (ModeRow.Ranked.leaf (j:=8) (ids:=AlphaPrefixes.p31) input24 (by decide +kernel) h24))).append ((ModeRow.Ranked.leaf (j:=9) (ids:=AlphaPrefixes.p31) input25 (by decide +kernel) h25).append ((ModeRow.Ranked.leaf (j:=10) (ids:=AlphaPrefixes.p31) input26 (by decide +kernel) h26).append (ModeRow.Ranked.leaf (j:=11) (ids:=AlphaPrefixes.p31) input27 (by decide +kernel) h27)))))

theorem span896 : AlphaIrreducible9Modes.m896.Ranked models[1]! AlphaPrefixes.p0 0 1 :=
  (ModeRow.Ranked.leaf (j:=0) (ids:=AlphaPrefixes.p0) input28 (by decide +kernel) h28)

theorem span898 : AlphaIrreducible9Modes.m898.Ranked models[1]! AlphaPrefixes.p0 0 1 :=
  (ModeRow.Ranked.leaf (j:=0) (ids:=AlphaPrefixes.p0) input29 (by decide +kernel) h29)


end Seven.GateBits.AlphaIrreducible9Rows1
