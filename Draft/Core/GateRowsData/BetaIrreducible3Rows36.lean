module

public import Draft.Core.GateRowsData.Suffix21221
public import Draft.Core.GateRowsData.Suffix32111
public import Draft.Core.GateRankedSpan
public import Draft.Core.GateRowsData.BetaIrreducible3Modes
public import Draft.Core.GateRowsData.BetaPrefixLists

@[expose] public section

/-! # Scalar-representative centre-word blocks -/

namespace Seven.GateBits.BetaIrreducible3Rows36

def input0 : Chunk := ⟨24,
      wordBlock 18 60 0x4e46939a2576b166f2cc11b512bd82d762742d8d8b7a22dea8da3336c0cdb1336c6cdb9436e90e41d390b4e5ad39c08e7123ae9136364dd2557495606d5833571115c64575916c2d5b1116c645b5316d5c5b5933681cda2736a9cdc4b3761d444f511bd5a27608dd82b7635c390d4e595560ad5963d4d335759d8d33671a36eb1361e4dd656c74 ++
      wordBlock 18 43 0xb4a1cc39b526c4e32b32d64e389399acc178ba892eb24db0b36ccd39924e6a968d25b32b3066cda84b4d12d204bb6139034e48d3ae30eb9c55d455813571515d54576516902cc0bb5173d49135344d5b47609d39695594bd458cbaa9352a4e6f2⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h0 : BetaIrreducible3Modes.m1278.check models[3]! input0=true := by
  apply ModeRow.check_shared (columns := Suffix21221.fits)
  all_goals decide +kernel

def input1 : Chunk := ⟨0,
      wordBlock 18 60 0x266692374913a4aab1320ccc9aa44d71192851caa1c5c890d624f131220c5ad46441191888982227088bd8a425290d4a59d31ea9162e4757127614a1c1480b520ae12168487a12a88aac62c1d258589b9c314a0ca0b45859185849dc52c2588ac22c259282e4cea25440961e26eb0ca2b32cad161e4597927594b0d62c358b2d64288928ae4cf2⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h1 : BetaIrreducible3Modes.m3060.check models[3]! input1=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input2 : Chunk := ⟨1,
      wordBlock 18 60 0x44879135c871722435893c6426825c48aa1b2aa84aba4304ccc4a8336a919104656d201d505cd4732536aa16d686d721c6c8734a226089bc62a238ad6644a891bc8a61e4a58d4d32869b0a41d290d4a53029694ca3332ccd166e49d854833521a148708487a12a884b5a2c1d90aa24a3349dc52c2588a809510258789bac4587927598b0d64cf2 ++
      wordBlock 18 5 0x1236448dd0c435320ccc9aa⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h2 : BetaIrreducible3Modes.m3060.check models[3]! input2=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input3 : Chunk := ⟨3,
      wordBlock 18 60 0x8495224358938624f125b5899102ae90ada5300acc133312a0c58d464411953480d522704ad852da551839473251d25478a843ba16d6871521cad8765220b5889c222e688bda448892d2e4cad268ad2963533ca1a2b90b389b94290d4a5a532ccd162e49d85480b520ad4870848ba12a884b58ca0b459591d54933a8ca2b4b0d62c35928ae4cf2 ++
      wordBlock 18 10 0x2a2c1433091b24aab1320ccc98a448b91354460ad2930⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h3 : BetaIrreducible3Modes.m3060.check models[3]! input3=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input4 : Chunk := ⟨7,
      wordBlock 18 60 0x44d714933893c495ad25b589b5c29bc4aa992ac6cab592b694c13331220c4a8316b5106e46441191848981227049bc52da5509c1467651cc94b4b536aa14a885b5a1c6c872b61dac88276226088bda42f6912224b4b25c68a69929d64cd324b1d21a6c86eb24aa929460a5a531ea94868521c1494b84aa212d64614222a0254409bac49d664cf2 ++
      wordBlock 18 10 0x32221131089180989848cc244682a281430885140c9aa⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h4 : BetaIrreducible3Modes.m3060.check models[3]! input4=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input5 : Chunk := ⟨8,
      wordBlock 18 60 0x32629122e44d51135c460ad490a8435a24358938624f126460aa992ac6caba4312a0c58d46461195346d712b614b695402b518d9470a51d25478a85b5a1b5c870b61cad880d622e688bda26f1900ae42f691bc89595268aca699530d61a2b932d4a43529460a5a5328cd162e520ad48335252e122e84b58ca0b32c2d1d54933a927594b0d62c35 ++
      wordBlock 18 7 0x117924764a440d910b644e929274c833⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h5 : BetaIrreducible3Modes.m3060.check models[3]! input5=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input6 : Chunk := ⟨10,
      wordBlock 18 55 0x22460266492374320ccc9aa44d71192851caa1c5c890d4aa99304acc488316b51910464614daa869722260912224b4b930b52d74930d4a425290d4a59d520ad48705252e12168487a122e88a622c1d8b274961626e70cb0b4585927714b0962a998b0949510258789bac328ad161e4597927594a1812c358b0d64a2b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h6 : BetaIrreducible3Modes.m3060.check models[3]! input6=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input7 : Chunk := ⟨14,
      wordBlock 18 52 0xb12b5c470725cdcb73a444ea4b5b1ca94a0b666499d946ad65c076705cdcdaaa82d6a11bb01dac4c9499794a2b530d5c288728ae965eab0d6acb54717127615202d482b66e51a870721c1c9aaa5462a460a93c6ccca4585918584b095905e66e71a0b5a417a9528b04ad165e4b0d59bac6a1829510⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h7 : BetaIrreducible3Modes.m3060.check models[3]! input7=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input8 : Chunk := ⟨15,
      wordBlock 18 57 0x12a23528cdc973a829526f151bc9ab596ad85c173706b5c468a595a9910a817aa330ab296ada5b0cc2c732469b1265e4a58d4cf2534c9945072aa6965e475714868525cd9056721c1c8a8726aa90d6a9162a460a94c1165646141185849dc52c2564179985866971aaa1a417a906ea7152c133458792c3566eb1a8606a2829510⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h8 : BetaIrreducible3Modes.m3060.check models[3]! input8=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input9 : Chunk := ⟨16,
      wordBlock 18 60 0x716b5a5a57052dc94ba4c62966ea8296a4b5b12c119184b191463651b2946f251c294a0b533a9946868981ab596ae91ada5711a1cb4ba446e9918a8276a0b5a8982ada5b00cec70a469b14a2b70a21ca2b459b94833521a1494b6a2c1c888726aa9518a9182a4f1b042ecd0a471b1906e682d5aa99a41ba90eeb142128604b0d59bac6a182ccf2 ++
      wordBlock 18 2 0x51ba546c9⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h9 : BetaIrreducible3Modes.m3060.check models[3]! input9=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input10 : Chunk := ⟨17,
      wordBlock 18 60 0x691c1a5a56a9d1c4707252ea4b5489c12da5500cd427051b29474951e294a0b52d2d4c2d533a9ab616ae91ca0b72d2e94a8a595a96d6a744aa330a9bc6ada5b00aec330b1222c7324b1d14a2b534c9acb570a21ca2b72aa6ac35458b928705202d482b521c1905666e51a1a56a2c1c87072221c8a87262916564715290eea7152c1334b0d69450 ++
      wordBlock 18 10 0xb1a2546e951b2599537163690ada9ac6c0ad468ada963⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h10 : BetaIrreducible3Modes.m3060.check models[3]! input10=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input11 : Chunk := ⟨18,
      wordBlock 18 59 0x12af169565c5ad468ad1a5469675c470b242d227049bc546f2536a99dac681d9ab59709c1cb4b736aa912ba595aa19da9bc6c02bb03dac270b1c2ac732498792c74528ad4cf2534c9945070a22ac744b075482b5252d9b946a1c1c87072221c9aaa91c2a518b042d1616461411c5468675a898a54a2c12bb04cec508458799baca5142cd32⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h11 : BetaIrreducible3Modes.m3060.check models[3]! input11=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input12 : Chunk := ⟨19,
      wordBlock 18 60 0x716354a3365161a5a5711c1c833725cdcb737362a925ea746aa06645b591953469712270499d9478a52d2d9d94680d5a2606ae91c033701d9cb0ba7652a076a8276a11bab696c076b1c294c35a597aac35b0c212c1d520cd494b66e51a1a5721c1c8887262a90d6a51629c5ca9182a470a9386a518461612c2564179161e4597928604b0d5a860 ++
      wordBlock 18 3 0x2c6894a9912ae1⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h12 : BetaIrreducible3Modes.m3060.check models[3]! input12=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input13 : Chunk := ⟨20,
      wordBlock 18 60 0x69675a5a57252e966ea8296a4a5ab076ad9db1ca9101e4ad852da551b29478a64079991866669a2606ad85ada5711a1c4a872d2dcdaaa407a911ba64429d12a846ea260aa462aca5ab696c02bb1b291a6c498794a2b728ad18684b075482b5252dc98a726aa90d6a9182a4e1a94611616471b11d54641b99b9c686769c6c4587928606a1829510 ++
      wordBlock 18 7 0x2c6a9a9a851cd24ab85c58db12b6971a⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h13 : BetaIrreducible3Modes.m3060.check models[3]! input13=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input14 : Chunk := ⟨21,
      wordBlock 18 60 0x49999a5a57052e926ea8296a1a549bc5291851bc94b4b6ad65aba4709c1cb4ba446ea09da8982a6f1ab696c330b1c2ac732469b14cf2534c9945070a22c308475714868521c1494b64159a1a5721a1c870726aa9056a435aa460a93c6a530b042ecd0a459591850471511c6c641b9989868275aa99a41ba9c54b04cec50849d659bac6a182ccf2 ++
      wordBlock 18 3 0x12af1716b51a54⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h14 : BetaIrreducible3Modes.m3060.check models[3]! input14=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input15 : Chunk := ⟨22,
      wordBlock 18 60 0x6465593946969692eea4c62a49da92d6a5a5ab276c4b045b591953480d526f14b6954033518d946ca51bc9478a5282d4cea666499d946ad65ab616ae91c0ad70ac1cb0b72d2e911ba5b5a9918a7652a035a82d6a918b00aec4a8b1326c4e9b1bcac70a4a58dc288728aeacb5458b94833662a1a8b072221c8a87262a90d6b042e90ee49d652c35 ++
      wordBlock 18 17 0x146e96956517924764946c96654d995b7163690ada9ac51a2b65655a963a5c6aa699460ad4d8a⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h15 : BetaIrreducible3Modes.m3060.check models[3]! input15=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input16 : Chunk := ⟨23,
      wordBlock 18 59 0x12ae1a99d9a96369675a5a5a8c611c2d49bc546f2536a99dac689c1ab616b695c27072d2e912ba595aa01da846ea918ab696c076b03dac270b1326c732498792c74528ad4cf2534c99450728adcb2b4b07548705252d905666951a1a56a1c1c98a726aa9518a91c2a518b11c2ccca458591c54661419b9cb04aec133458799baca5142cd32⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h16 : BetaIrreducible3Modes.m3060.check models[3]! input16=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input17 : Chunk := ⟨24,
      wordBlock 18 55 0x1c470725cdcb73a444ea49d4697199926ad65c033701d9c173736aa9910a744aa076b1c29265e4b5d14a2b530d5c288728adcb2ba597aac35ab1d2c308471712761520ad48705252d9b946a1c1c87072221c9aaa51629c5ca9182a518b042ecd0a4585918584b095989866e729528b04ad165e4a1812c3566eb1a860⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h17 : BetaIrreducible3Modes.m3060.check models[3]! input17=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input18 : Chunk := ⟨25,
      wordBlock 18 60 0x72dce925ea59baa0a5a9295267651b294b4b68179a2a06ad65aba4700cdc076706b5c46872d2e9cd2a817aa076ab696c076b1326c6cab36a91a6c530d5caa9a597927614a1c14833521a19b9468695a870722a1c98aa435a9458a7172a458a9182a470a9386c470471b11d544a1612c2564179906e66161161e4597928604b0d59a6c6a181a8a0 ++
      wordBlock 18 5 0x12ae1716354a33720cdc973⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h18 : BetaIrreducible3Modes.m3060.check models[3]! input18=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input19 : Chunk := ⟨26,
      wordBlock 18 52 0x45e6a971a4b675a46069675a5a5a59baa4a5a92d6ad9d5282d4cea66649999a67651a260711a2911ba64629d12a82d6a0f6ab696c033b1326c6cab1bc91a6c498794c3570a21cb2bab0d5162e5202d482b521a1c888726aaa460a94611616641b99b9c68676906eb04ad161e4b0d59bac6a1829510⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h19 : BetaIrreducible3Modes.m3060.check models[3]! input19=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input20 : Chunk := ⟨27,
      wordBlock 18 53 0x1a561695c6c0ad711c1c97372dcea0665282d4c2d6ad85c173a595ac4c9b13a6c732499794a2b533c94d3265141c288728ae965eab0d6acb5458b92c1d5202d482b662a19a546a2c1c888a9162a460a94c11656461411c544b095905e66141985866971a0b5a43ba9c54b04ceccea45879165e6a1829510⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h20 : BetaIrreducible3Modes.m3060.check models[3]! input20=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input21 : Chunk := ⟨42,
      wordBlock 18 60 0x8ad9240ad0abc4492b92dcc29181132445ad843ba1b5c872b620b58ad662b61a76b2a0b5a8676a260aa162c02bb00cc1510056541bac0a18042888587aa860ab0d6acb504bb81394093c4255909584259d1232848ea123c84973126aa12168487a2c1d928ce4ccaa5162a458b11c2ccca88ac22c2590ac2905ea43bac12bb34aa4288933caccf2⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h21 : BetaIrreducible3Modes.m3060.check models[3]! input21=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input22 : Chunk := ⟨43,
      wordBlock 18 60 0x8ad924173089602af1124ce10d6882964b73a8696a258056b418580644026f110bd845ad11bca1b5c88bda2a238ad66403391bca4cada734a9daca817aa260a9bc6a858ab096ada5054401bac09d66161e869b21bacaa18012d604eb024f10956425a58487a12d68b07642a8a415a9458a7172a460a94c222a08aa86905ea41ba2c35933caccf2 ++
      wordBlock 18 1 0x4b33⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h22 : BetaIrreducible3Modes.m3060.check models[3]! input22=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input23 : Chunk := ⟨44,
      wordBlock 18 60 0xb21a2c8f2056b422b008bd829181142045ad843ba1b5c8827620b58898222f6900ce4b4ba8276a0b5ab696c02bb1b281bac09d64286010a221a6c86eb2269990b3aa860ab0d6c30804bb813ac093c425590969448ca123a848f21252e122e88a622c9d928ce4ccaa9182a4f1a9462c10bb332acd0a88a8242b0a41ba90eea51a29c6cb33aa4cf2 ++
      wordBlock 18 4 0x12c2e40f61242ec00b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h23 : BetaIrreducible3Modes.m3060.check models[3]! input23=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input24 : Chunk := ⟨45,
      wordBlock 18 60 0x12ba6c288062a01b94094c029300abc449338435a1354a9696a6e1b002ec87008b9823a409bc444c9116344b4b843ba16d6882d644a892d2e94a8a595a9850a744aa0b5a9bc6c02bb00cec4c90514015100a58e1a2bab0d6acb504b5825611232848ea1252e122e84b5a12ee8aac64a33a93c622b0933aa90eea71522c358b2d64288928ae9450 ++
      wordBlock 18 4 0xb20aec8a80ae922b64⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h24 : BetaIrreducible3Modes.m3060.check models[3]! input24=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input25 : Chunk := ⟨46,
      wordBlock 18 60 0x61401b9c0a56c4508114a045ad11bca1b5c8827622f69122246f292a264b4b936aa901ea44ae9850a734aa01da83daa19da9bc6c02bb09c01450054401bac09d64428810c221bacab1d0135c04e5013ac093c425590967448f21252c49aa8485a121e84a6212d68abc62c1d8b2769056a91c2a518b042ecd0a8aa669c54b04ae4288a5142ccf2 ++
      wordBlock 18 5 0x2c82b124ac49338435ac870⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h25 : BetaIrreducible3Modes.m3060.check models[3]! input25=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input26 : Chunk := ⟨47,
      wordBlock 18 60 0x92dcea6e105b5819180664822e608dd029180ab842da511420458d11e284b4b85b5a1cd287552209d88b9a40339122246ca92d2e911ba61629cd2a7652a076aa162ac25ab696c033b1b2ac70a0565427590a18043088587a965eaa182ac3504b58139409696121e84a6290d6a51629518a7172a460a91c2c4708aa662ae18b096905e8b0d64288 ++
      wordBlock 18 10 0x646c2ba412c2c1b940946044701242e10d684d521b54⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h26 : BetaIrreducible3Modes.m3060.check models[3]! input26=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input27 : Chunk := ⟨48,
      wordBlock 18 60 0xa9b86ac1dab676c8ca06668226008b9829180ad8444a811324452811524458d12d2e16d68734a1d5488b9a402b912a246ca92d2e901ea734aa01da846ea260aa462ac64ab696c02b05440159506eb028a010b3a1bac92aa6a86004b58135404e50139c09674494b1262a121e848ba12a884b5a4ccaa435a9518a91822aa18b296906ea51a2cd2a ++
      wordBlock 18 12 0x8766a414bb20ac47498ad904b2b0b674492b8435a1b54882969868⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h27 : BetaIrreducible3Modes.m3060.check models[3]! input27=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input28 : Chunk := ⟨49,
      wordBlock 18 58 0x883d8490b8435aa066b21a2c8f2056b42918114221b5c8827622f6909c246f292d2e4cad936aa96d6a83daa260a9bc6ada5b1bc81450054401bac09d64286010a204308869b21bac92aa6a86004b5813ac093c425590969448f21252c49aa84a6212a884b5a22988abc642a8a415aa460a93c6c10bb342a2ca5a41ba9c54933caccf2⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h28 : BetaIrreducible3Modes.m3060.check models[3]! input28=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input29 : Chunk := ⟨50,
      wordBlock 18 60 0x1242e10d6a746ac00bb23c819530a4602ae1116344b4b85b5a1b5c8827620b588b9a2da592d2e96d6a64629d94a82d6a11bab696c02bb13a415950a58c4308868ae2699932d6ac35ab2d412d604bb8135c04e5024f1095642561123a848f21252e12a884bba22988b27690d6a5462a4e1a93c6cccab342a42b0933aa90ee8b2d64288928ae4cf2 ++
      wordBlock 18 7 0x2982bb202ec8330ae904b0b06e502518⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h29 : BetaIrreducible3Modes.m3060.check models[3]! input29=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

theorem span1278 : BetaIrreducible3Modes.m1278.Ranked models[3]! BetaPrefixes.p33 11 12 :=
  (ModeRow.Ranked.leaf (j:=11) (ids:=BetaPrefixes.p33) input0 (by decide +kernel) h0)

theorem span3060 : BetaIrreducible3Modes.m3060.Ranked models[3]! BetaPrefixes.p331 0 29 :=
  (((((ModeRow.Ranked.leaf (j:=0) (ids:=BetaPrefixes.p331) input1 (by decide +kernel) h1).append ((ModeRow.Ranked.leaf (j:=1) (ids:=BetaPrefixes.p331) input2 (by decide +kernel) h2).append (ModeRow.Ranked.leaf (j:=2) (ids:=BetaPrefixes.p331) input3 (by decide +kernel) h3))).append (((ModeRow.Ranked.leaf (j:=3) (ids:=BetaPrefixes.p331) input4 (by decide +kernel) h4).append (ModeRow.Ranked.leaf (j:=4) (ids:=BetaPrefixes.p331) input5 (by decide +kernel) h5)).append ((ModeRow.Ranked.leaf (j:=5) (ids:=BetaPrefixes.p331) input6 (by decide +kernel) h6).append (ModeRow.Ranked.leaf (j:=6) (ids:=BetaPrefixes.p331) input7 (by decide +kernel) h7)))).append (((ModeRow.Ranked.leaf (j:=7) (ids:=BetaPrefixes.p331) input8 (by decide +kernel) h8).append ((ModeRow.Ranked.leaf (j:=8) (ids:=BetaPrefixes.p331) input9 (by decide +kernel) h9).append (ModeRow.Ranked.leaf (j:=9) (ids:=BetaPrefixes.p331) input10 (by decide +kernel) h10))).append (((ModeRow.Ranked.leaf (j:=10) (ids:=BetaPrefixes.p331) input11 (by decide +kernel) h11).append (ModeRow.Ranked.leaf (j:=11) (ids:=BetaPrefixes.p331) input12 (by decide +kernel) h12)).append ((ModeRow.Ranked.leaf (j:=12) (ids:=BetaPrefixes.p331) input13 (by decide +kernel) h13).append (ModeRow.Ranked.leaf (j:=13) (ids:=BetaPrefixes.p331) input14 (by decide +kernel) h14))))).append ((((ModeRow.Ranked.leaf (j:=14) (ids:=BetaPrefixes.p331) input15 (by decide +kernel) h15).append ((ModeRow.Ranked.leaf (j:=15) (ids:=BetaPrefixes.p331) input16 (by decide +kernel) h16).append (ModeRow.Ranked.leaf (j:=16) (ids:=BetaPrefixes.p331) input17 (by decide +kernel) h17))).append (((ModeRow.Ranked.leaf (j:=17) (ids:=BetaPrefixes.p331) input18 (by decide +kernel) h18).append (ModeRow.Ranked.leaf (j:=18) (ids:=BetaPrefixes.p331) input19 (by decide +kernel) h19)).append ((ModeRow.Ranked.leaf (j:=19) (ids:=BetaPrefixes.p331) input20 (by decide +kernel) h20).append (ModeRow.Ranked.leaf (j:=20) (ids:=BetaPrefixes.p331) input21 (by decide +kernel) h21)))).append ((((ModeRow.Ranked.leaf (j:=21) (ids:=BetaPrefixes.p331) input22 (by decide +kernel) h22).append (ModeRow.Ranked.leaf (j:=22) (ids:=BetaPrefixes.p331) input23 (by decide +kernel) h23)).append ((ModeRow.Ranked.leaf (j:=23) (ids:=BetaPrefixes.p331) input24 (by decide +kernel) h24).append (ModeRow.Ranked.leaf (j:=24) (ids:=BetaPrefixes.p331) input25 (by decide +kernel) h25))).append (((ModeRow.Ranked.leaf (j:=25) (ids:=BetaPrefixes.p331) input26 (by decide +kernel) h26).append (ModeRow.Ranked.leaf (j:=26) (ids:=BetaPrefixes.p331) input27 (by decide +kernel) h27)).append ((ModeRow.Ranked.leaf (j:=27) (ids:=BetaPrefixes.p331) input28 (by decide +kernel) h28).append (ModeRow.Ranked.leaf (j:=28) (ids:=BetaPrefixes.p331) input29 (by decide +kernel) h29))))))


end Seven.GateBits.BetaIrreducible3Rows36
