module

public import Draft.Core.GateRowsData.Suffix32111
public import Draft.Core.GateRankedSpan
public import Draft.Core.GateRowsData.BetaIrreducible8Modes
public import Draft.Core.GateRowsData.BetaPrefixLists

@[expose] public section

/-! # Scalar-representative centre-word blocks -/

namespace Seven.GateBits.BetaIrreducible8Rows14

def input0 : Chunk := ⟨316,
      wordBlock 18 60 0xda40c6baa9a8ac34f6153d8555b19694694b8ebc75b03d6c4c3ba20f688595b17650654b1a56c6b4c1ad7234a98f34a56d19686e668d9aa226cd2cdc4b3881d540f574cd62075903d644f6485d923434d61535a3aa8998775513d5d703561163c63a818f2065a3396a066ccacc5873681cdaa73761d82366acad9a343961153473081d42076085 ++
      wordBlock 18 5 0x2561e943585b5c1b6aa56d6⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h0 : BetaIrreducible8Modes.m2568.check models[3]! input0=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input1 : Chunk := ⟨317,
      wordBlock 18 60 0x95b5b5b5c0e3d852d618eaa36818daa652d69706c32f60ed843d610f6883daa15e505d9418e886aca8ca0232f68f34a52f695b4662809b2b73b61d5c435712d5d27574cd640f5913d8c036902da46b6b4c0e6943baa8f3c730858c8ba3a8196b466c1d9b2166c8dcda075113d8c6b67029ab2b3302d846b63020e68a5c3398b2b5103d8217675c ++
      wordBlock 18 3 0x2561e948785b5c⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h1 : BetaIrreducible8Modes.m2568.check models[3]! input1=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input2 : Chunk := ⟨318,
      wordBlock 18 60 0x8f216521b96b5a5c1b9886c32f60e3443b6114bd853a41552c595b1952c6b4c1ad7232f68eb3a3cad8f34a54819686e6cad9b34b34a9ce2073b61d540f5903d8c0f6364da217691a0cb38534c18d2e32ce973cb3085d4d33634b0d5845394153c468ca8c8ba3a81968ce5a8196b466c1d9b2175113d8d735303d846839a218d323a2ecc40b6085 ++
      wordBlock 18 10 0x1ad2e3c359a8ac34f11556c5ad116e5063ac1a6b63af6⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h2 : BetaIrreducible8Modes.m2568.check models[3]! input2=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input3 : Chunk := ⟨319,
      wordBlock 18 60 0xcb5835a51557236818ebda521b96b5b31640cbd833a50ee8852f615b4456f11765063a51ab2a302e8cbda3ace992166cadcca175364d5d27574cd8d93648d0cb383baa8f3c63cf2d4d2f575cd840c5394195723a818f2065a3396a065ad197206621d9b0766c85cda0736a9cdc0b3761d444f6702195326acad4c0f628515652628dd440f628d ++
      wordBlock 18 1 0x230f6⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h3 : BetaIrreducible8Modes.m2568.check models[3]! input3=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input4 : Chunk := ⟨320,
      wordBlock 18 60 0x155725c1bccaa35310d4d7357610ce9453a41656e34818f2b63cd2940ce50f19520656d195bc66485992366cadcca173300cd20734a9cdd275481d640f5913d82b76364d9217648dd95336885da40834d10e697534cd5d64539419572621dcc5873681cdd8751131953330a9d846b6285d9a3439a215650634c970ce628dcc2075103d8217628d ++
      wordBlock 18 5 0x3555c15b5a3c350d3d8535c⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h4 : BetaIrreducible8Modes.m2568.check models[3]! input4=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input5 : Chunk := ⟨321,
      wordBlock 18 60 0xe3d85b948da063af69486c32f615bc458d618e8a32808cbda34819520656f19686e648599b2a6a1bcd207515cd5c435712d5d2760add856f6300d8d936485da40b691adad3034d114d2c534c1535a661dd4d2f67180d5845394968cf3161cda0736a9cdc0b3761d444f5313d823433a2cc2a75303d8c0b668d0e68854d118b28634c8e8bb3081 ++
      wordBlock 18 3 0x2541e9587a6a2b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h5 : BetaIrreducible8Modes.m2568.check models[3]! input5=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input6 : Chunk := ⟨336,
      wordBlock 18 60 0x2d694ba363ac0ced024c5855d5b598b5682d5a52d6d4bd6c4cbdaa3744ce7954c9993a664f0b5507455d25595b5857167495ad733902d45735481d640f60add8c0f648dd9d276902da468b9a22eeb0e5954c11950445658f534cd9d64da3336c0cdb944d9193761560cf3161cdaa73761d444f5313d8237614cd8d70b42ed9a34e61dcc2075103 ++
      wordBlock 18 2 0xce214b436⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h6 : BetaIrreducible8Modes.m2568.check models[3]! input6=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input7 : Chunk := ⟨337,
      wordBlock 18 60 0x2d694ba3639ea8eb034e9195c4057570b02e2d8d8d71036e90e5ad3a4093676541d156765610158465b0b73285d45735364d5c4b615bd9217648dd95336688da40b691adad336b5c2e688bbac39c613046541116044d4d30db0336e50e7024d8b9382e571116c1d5b1133702d4c4f614cd9c0b3302d8a14ba2e35650e71a4e19b5103d8a37634c ++
      wordBlock 18 7 0xb0362f6973485dad2cea2b4f0d5561e⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h7 : BetaIrreducible8Modes.m2568.check models[3]! input7=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input8 : Chunk := ⟨338,
      wordBlock 18 60 0x3ac0d5646571015d5c598b5694bd4d735b03d6c4cd9033644cdb1b37650e01d396b4e7954c0b9367654911574956101595b5807567495a1016c2dcca173300cd2073881ced875749d640f60add9234e5954c1195c7059d673aa9d4d336759350ccda334d8b93646560cd6c445b5333161cdd87608dd9a34d5944e585661dcc2075081d8a37634c ++
      wordBlock 18 3 0x369033a8ad5046⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h8 : BetaIrreducible8Modes.m2568.check models[3]! input8=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input9 : Chunk := ⟨339,
      wordBlock 18 60 0x5491b5b5c54118ed02598b75149d4584e5ad3ae8932464c9993676559c158405611b3481ced875481d5c43574cd82b7648dda40b691a2e688e5953aea93046d5d7362882de88db9439074e7023ac09362e4d919382e559115c44599116d4c5b5733161cdd87608dd8c68b42e2ee88d7943ac6938464f5876302d9a353866571d1661dcc2075081 ++
      wordBlock 18 2 0x34078d81e⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h9 : BetaIrreducible8Modes.m2568.check models[3]! input9=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input10 : Chunk := ⟨340,
      wordBlock 18 60 0x5a0b569495a52d6d4bd4c4b5b132d8d8bda235c40d7923744ce5033a408e91a3ac6d32464c99936764ed853c2d559d958465656d601d5a10169595b0b730adcd20734a9cdc4b3b61d456f5481d5c435712d82b76688da468b9a239c615963cc2173aa92dc08b7a2350ccdb0336c4ce7024d919382ed8234d503ccc0b611ad8c093961cc40b5103 ++
      wordBlock 18 13 0xe42b549196b59dad2f6b592e694ea2b4f0d4bb002f408ed02559195d5b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h10 : BetaIrreducible8Modes.m2568.check models[3]! input10=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input11 : Chunk := ⟨341,
      wordBlock 18 60 0xdad2ce7aa3b4093a46cd587614bdac08b02e3940d32464c9993b61cd20734a9ce207574cd644f615bdac6b6b4c3aea930464e1833aa9d4d2f534cd5d736103d8d2cb7022de88b7aa350ccda3336c0cdb1336e50e7023ac0937615591158335711166445b1116d5ccda073761d4c4f5681d8530d7943ac693d6159d30d51339c69396159d735103 ++
      wordBlock 18 3 0xb036d952f6903⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h11 : BetaIrreducible8Modes.m2568.check models[3]! input11=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input12 : Chunk := ⟨342,
      wordBlock 18 60 0x2e6953c352d694e7aa56910d0333744ceba24ed85524455d25595b5ad316c2dcca173712ced87515bd5d275913d82b76485d92376902dad30b9a23aea8ebac5658f3085ceaa7534cd5d70b7022de88b7aa2ec08db9439c08eb024dd8556445b1133681cdaa73761d444f608dd9c08bba24f585681dd8a17674c356515c3359d733102d8a37671a ++
      wordBlock 18 2 0x4c0d53835⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h12 : BetaIrreducible8Modes.m2568.check models[3]! input12=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input13 : Chunk := ⟨343,
      wordBlock 18 60 0x2d694b82e39694eb0355919594b571015d5cd4d735b132d8d8d7103640cdb1b396b4e9023ac6d36764ed853c605491156765656d6c2dcca173481cd2a73712d5c4b5903d9217648dd95336688da40b691a2e688e7185658f3aa9d4d30b62e2dc08db0339074e7024d999382e571116c445b53367023540f3302d8a14d59439c693961571d3628d ++
      wordBlock 18 7 0xb4352e0d8bda5d55336b4b3a8ad3c35⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h13 : BetaIrreducible8Modes.m2568.check models[3]! input13=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input14 : Chunk := ⟨344,
      wordBlock 18 60 0xda40d50462d0d8b5a53b409662d5a52f5b03d6c4f66ad2f6a8e5ad3ae8936765656d5d61cd2073881ced875903d82b7648ddad30e5953aea8ebac4c1193860ceaa7575c368ccdb0336c4cdb9439c08eb024d8b936464d9995644560cd5c44599116d4c5b5733161cdd87608dd9a14b42e35e50eb1a559d3674c3544d3961571d1661dcc2075081 ++
      wordBlock 18 1 0x1682b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h14 : BetaIrreducible8Modes.m2568.check models[3]! input14=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input15 : Chunk := ⟨345,
      wordBlock 18 60 0x56911682d5b52cb636358d8d91336e90dd133ae8932464c99936764ed8558405656f30adced87515bd5c435712d5d2760add8c00b9a23aea8ebac5658f3085ceaa7575cd8a20b7a22dea8db9439c08eb024d8b936464e0b95644571133681cdaa73702d444f608dd9c08bba235e50eb1a559d1674c5a077611ad8c0b674c4e1995c33d840b675c ++
      wordBlock 18 7 0xb9955491b5b4c2e6953c352c688e7aa⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h15 : BetaIrreducible8Modes.m2568.check models[3]! input15=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input16 : Chunk := ⟨346,
      wordBlock 18 60 0x3ac0ced025756d682d5a52d6d4bcd5875112d6c4cb1aa3640cdd133940ce9023ac6d32464c99938404f0b55074549d158405656d601d5a10169595ad3330adcd2073881ced87515cd4d935481d82b76303d8d93691a2e688bbac4c1193860541133085d4d2f634b350ccda3336c4cdb94560cf5113d8530d503d4c0f615c2e8b93961cc40b634c ++
      wordBlock 18 6 0xdad2cb9a53a8ad3c352e8d8e51b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h16 : BetaIrreducible8Modes.m2568.check models[3]! input16=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input17 : Chunk := ⟨347,
      wordBlock 18 60 0x2d6553c352d694ba36571036b022c0b8e5ad39e48eba24c9993b614f18152745b0b73285cdc4b3b61d45735712d5d27615bd9237654cdad336b5c3aea93046571c33aa9d4d33575cd840cb7022de88bb02368ccdb0336c4ce7023ac093761559115c44599116c1d5b1133681cdd875113d4c4f5681d9c08d7943ac693d61d4c0cd59459d73628d ++
      wordBlock 18 4 0x2d0d4b0364c9db6b4b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h17 : BetaIrreducible8Modes.m2568.check models[3]! input17=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input18 : Chunk := ⟨348,
      wordBlock 18 60 0x2d695564657571662d5a0b5694b5b52cbdaa358d8d9033744cdd9439e55302e4d9d93c2d4f1813d64540cd5244559d957495656d601d59d273300cd2073902d456f5913d8d936485d92376749da40b691a2e688d5104c119596359d67534c4d8b936464d9993761571116c1d5b1133161cdaa73761d8237635cd846b6285d9a34d594cc2076085 ++
      wordBlock 18 9 0x1602d5b58f38852e694d61e4f0d5504655878b436⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h18 : BetaIrreducible8Modes.m2568.check models[3]! input18=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input19 : Chunk := ⟨349,
      wordBlock 18 56 0x2de55602d5ad2cd61e3a8ad561e2e8db5b13358d8dba44c91936764e9995074559c1584056119601d5ad316b5ccd207515cd52075712d82b76485d92376902da468b9a239654ebac4c1195044d4d33634b2de88b7aa36c0cdb9439c09362e4d91b3161cdd875113d4c4f608d2d0b93846d85736302d9a34e71a4e19b3081⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h19 : BetaIrreducible8Modes.m2568.check models[3]! input19=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input20 : Chunk := ⟨0,
      wordBlock 18 60 0x466491d12476a946c98764a23648a9922b5c8ad90cb134599a2c8d25b58aba4316b5195b49d25295b4b695474984bda1b5c872b622f6908da42f692b3a4b4b9334894d62565529634a6962c3390d2e4a2e29074a5a529e94ca33458b948335252d4d4b848ba12d686b5a2c1d250b9281d908ce4c2b258789a2e26eb1261d49d652c35930ce4cf2 ++
      wordBlock 18 3 0xc4c931a24c6f1⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h20 : BetaIrreducible8Modes.m1110.check models[3]! input20=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input21 : Chunk := ⟨1,
      wordBlock 18 60 0x2ad314d1031220c68831c40cb4b471811d64498d946ca88a022a1b92d2cc510328b91860498792866530d6228d930d49518258b8a41d290d4a51829694c7aa328cd162e460b91d5c4b076122e84aa212d686b5a221d8b0764c88256b09710460792c60519c21ca8888d6423390bca4ca8254409594258789a2e29c60ca2b4a1814c7090b2a4a2b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h21 : BetaIrreducible8Modes.m1110.check models[3]! input21=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input22 : Chunk := ⟨3,
      wordBlock 18 60 0x4a0d94d4986b4a4cc92ad64aba431a20c6ca31c40caca46441281e4a46147498734a226092a264ac9932a64cd2936a894d626ea9186088a224aa9933c4941e26e50a41d290d4a5a529e94c7aa458b9182e475712870521c2121e848ba12a884b5a2af1250b89794298d5181e498d5467092b28961e26eb0a71832ea9161e4987528608b3c642ca ++
      wordBlock 18 6 0x31bc4cb49524422b648b6911666⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h22 : BetaIrreducible8Modes.m1110.check models[3]! input22=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input23 : Chunk := ⟨7,
      wordBlock 18 53 0x97a24b5324ad131b2946ca8ad849a2b3144d186046199261e88a364c35258b8a41d290d4a5a5310ccca33458b9182e4b075482b520cd494b8487a122e84b5a221d8b0764a33256b0971026c60c42b4607926704a5652c60519c2223592a224ca825440959425878a7184a1812c35531c21aa890a2242ca⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h23 : BetaIrreducible8Modes.m1110.check models[3]! input23=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input24 : Chunk := ⟨8,
      wordBlock 18 59 0xc68951b261a608b6924cd14599a1ad225e48c488464411dac4b59147498686e1b5c8734a2a608aa222d6126ea8c510461812c74868aca51829694a7a5310ccc7aa328cd162e475712870520ad4833521c1494b8abc64a3393328942e25e50a6352ac6129594b5864a8892b289510258789bac29874ca2b45879261d4a1821aa88b3c64cf2⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h24 : BetaIrreducible8Modes.m1110.check models[3]! input24=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input25 : Chunk := ⟨10,
      wordBlock 18 56 0x2ad324ad1292221d92889922b5c8b23494a82ae91181d4610119104a1014840870b62a888ad662b618b2b4951331440ca2e46182434b25460a518310ccca334a1c12c1d520cd48705252d4d4b8487a122e84b5a1ad68b0749a1e310ad281d4a5654c2b908cc9510268b928604a5852c3586aa22c35928ae4aa8930ce4cf2⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h25 : BetaIrreducible8Modes.m1110.check models[3]! input25=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input26 : Chunk := ⟨14,
      wordBlock 18 60 0x6a235c089720cdca33a419a9476a53daa476a9696c113b11dacd0345b59195b4b69547495256d4daa646a99992669999ba4686b5a81d6a215aa646ae91c99272d2e90f6a446a911ba50ba9d13a8076a074a846ea4c9ab696c0f1b344d29634b0cd9046668b9ca2ba4112c102458b9482b520cd4d4ba93c5281d530aea0f14b0d54c336a69694d6 ++
      wordBlock 18 9 0x146c966449a15c6ad72a48db1226c4d164199a08d⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h26 : BetaIrreducible8Modes.m1110.check models[3]! input26=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input27 : Chunk := ⟨15,
      wordBlock 18 60 0xa8192a41d4a4612c2d4b6954c2d666499a1e66999a0766ae91c84072649cb4ba40ba911ba71829c64a83daa500ab696c033b03dac440b34411866471d1261e49c614c35641199860668b9a866728ae9046b040ec510458b9182e4b075919466e51a870721c1c888a54629d18a91c2a518ab462c470460792670519c2ac604a1814c70a5442cc70 ++
      wordBlock 18 4 0x524414d106a221ca33⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h27 : BetaIrreducible8Modes.m1110.check models[3]! input27=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input28 : Chunk := ⟨16,
      wordBlock 18 60 0x53441c833a919919104a4612da566981a1ad6a205aa88706b5c84072d2e902ea511a9c64a76b2a01da81daada5b03c6c42bb1326c503b3441161d461814c35641199860a544e9c74b1441162e49d85482b520cd48705252d98a868695a8707222290d6a54629d18a9462ad18b11c129596a981ca88ab181261d4a1812c35531c19aa8a535a9510⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h28 : BetaIrreducible8Modes.m1110.check models[3]! input28=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input29 : Chunk := ⟨17,
      wordBlock 18 60 0xb11d9281e4b59146ca51d254daa64079902e661019918666499a6468075a8406a461aa646ad65c0ad72101c99272a269076a511a9d12a76529daca8076a035ab192c076b03c6c4c9b344acdaa458751860471d1275c64119986066ea9a0856a199caa9a71d2ccf1458b9a1a5721c1c888a4359181e498d52670519c1161e4987527594a1819bac ++
      wordBlock 18 10 0x51c41ab5c72d26c489b3346c4d145999a888a419aa476⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h29 : BetaIrreducible8Modes.m1110.check models[3]! input29=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

theorem span2568 : BetaIrreducible8Modes.m2568.Ranked models[3]! BetaPrefixes.p331 116 136 :=
  (((((ModeRow.Ranked.leaf (j:=116) (ids:=BetaPrefixes.p331) input0 (by decide +kernel) h0).append (ModeRow.Ranked.leaf (j:=117) (ids:=BetaPrefixes.p331) input1 (by decide +kernel) h1)).append ((ModeRow.Ranked.leaf (j:=118) (ids:=BetaPrefixes.p331) input2 (by decide +kernel) h2).append ((ModeRow.Ranked.leaf (j:=119) (ids:=BetaPrefixes.p331) input3 (by decide +kernel) h3).append (ModeRow.Ranked.leaf (j:=120) (ids:=BetaPrefixes.p331) input4 (by decide +kernel) h4)))).append (((ModeRow.Ranked.leaf (j:=121) (ids:=BetaPrefixes.p331) input5 (by decide +kernel) h5).append (ModeRow.Ranked.leaf (j:=122) (ids:=BetaPrefixes.p331) input6 (by decide +kernel) h6)).append ((ModeRow.Ranked.leaf (j:=123) (ids:=BetaPrefixes.p331) input7 (by decide +kernel) h7).append ((ModeRow.Ranked.leaf (j:=124) (ids:=BetaPrefixes.p331) input8 (by decide +kernel) h8).append (ModeRow.Ranked.leaf (j:=125) (ids:=BetaPrefixes.p331) input9 (by decide +kernel) h9))))).append ((((ModeRow.Ranked.leaf (j:=126) (ids:=BetaPrefixes.p331) input10 (by decide +kernel) h10).append (ModeRow.Ranked.leaf (j:=127) (ids:=BetaPrefixes.p331) input11 (by decide +kernel) h11)).append ((ModeRow.Ranked.leaf (j:=128) (ids:=BetaPrefixes.p331) input12 (by decide +kernel) h12).append ((ModeRow.Ranked.leaf (j:=129) (ids:=BetaPrefixes.p331) input13 (by decide +kernel) h13).append (ModeRow.Ranked.leaf (j:=130) (ids:=BetaPrefixes.p331) input14 (by decide +kernel) h14)))).append (((ModeRow.Ranked.leaf (j:=131) (ids:=BetaPrefixes.p331) input15 (by decide +kernel) h15).append (ModeRow.Ranked.leaf (j:=132) (ids:=BetaPrefixes.p331) input16 (by decide +kernel) h16)).append ((ModeRow.Ranked.leaf (j:=133) (ids:=BetaPrefixes.p331) input17 (by decide +kernel) h17).append ((ModeRow.Ranked.leaf (j:=134) (ids:=BetaPrefixes.p331) input18 (by decide +kernel) h18).append (ModeRow.Ranked.leaf (j:=135) (ids:=BetaPrefixes.p331) input19 (by decide +kernel) h19))))))

theorem span1110 : BetaIrreducible8Modes.m1110.Ranked models[3]! BetaPrefixes.p331 0 10 :=
  ((((ModeRow.Ranked.leaf (j:=0) (ids:=BetaPrefixes.p331) input20 (by decide +kernel) h20).append (ModeRow.Ranked.leaf (j:=1) (ids:=BetaPrefixes.p331) input21 (by decide +kernel) h21)).append ((ModeRow.Ranked.leaf (j:=2) (ids:=BetaPrefixes.p331) input22 (by decide +kernel) h22).append ((ModeRow.Ranked.leaf (j:=3) (ids:=BetaPrefixes.p331) input23 (by decide +kernel) h23).append (ModeRow.Ranked.leaf (j:=4) (ids:=BetaPrefixes.p331) input24 (by decide +kernel) h24)))).append (((ModeRow.Ranked.leaf (j:=5) (ids:=BetaPrefixes.p331) input25 (by decide +kernel) h25).append (ModeRow.Ranked.leaf (j:=6) (ids:=BetaPrefixes.p331) input26 (by decide +kernel) h26)).append ((ModeRow.Ranked.leaf (j:=7) (ids:=BetaPrefixes.p331) input27 (by decide +kernel) h27).append ((ModeRow.Ranked.leaf (j:=8) (ids:=BetaPrefixes.p331) input28 (by decide +kernel) h28).append (ModeRow.Ranked.leaf (j:=9) (ids:=BetaPrefixes.p331) input29 (by decide +kernel) h29)))))


end Seven.GateBits.BetaIrreducible8Rows14
