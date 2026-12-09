module

public import Draft.Core.GateRowsData.Suffix32111
public import Draft.Core.GateRankedSpan
public import Draft.Core.GateRowsData.BetaIrreducible3Modes
public import Draft.Core.GateRowsData.BetaPrefixLists

@[expose] public section

/-! # Scalar-representative centre-word blocks -/

namespace Seven.GateBits.BetaIrreducible3Rows31

def input0 : Chunk := ⟨8,
      wordBlock 18 60 0x89324aab1320acc83332629122e44d51135c8938624f1252a0950026e90aa99300acc48831e49163645b59191847591203549bc527494a4612b614b695402b51bc9478a5250d495384bda1b5c8ab262da5900ae403393348a759533c89518258b89b94290d4a5a54757127615202d482b84b5a12ee88a60c78a475524cea328ad27598b0d64cf2 ++
      wordBlock 18 1 0x11900⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h0 : BetaIrreducible3Modes.m3222.check models[3]! input0=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input1 : Chunk := ⟨10,
      wordBlock 18 60 0x851624470320ccc9aa44d711928890762425890d4aa99304acc48846441470a52d2d4daa889822280900ae448892d2ca75931441186088a209b9429094a43531ea9162e475712761520ad48705252d49738485a121e848ba129888a622c1d8b2764a33254a0961631420c70a4585927714a1612c258b094961e26eb0ca2b45879165e49d662c35 ++
      wordBlock 18 1 0xc888⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h1 : BetaIrreducible3Modes.m3222.check models[3]! input1=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input2 : Chunk := ⟨14,
      wordBlock 18 56 0x49b26c71269181a47069675ab7172dce9066b044ec72a4898142705282dab59705cdc2707264aa0b5b1222c6cab34494a2b533c9986070a21ca2ba597aac35ab2d6c510458b91d5c49d8528705202d482b66e51aab1722c1c9aaa7172a458a9182ccca4585928584b095985868676905ea43ba9528b34a92c356a1829510⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h2 : BetaIrreducible3Modes.m3222.check models[3]! input2=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input3 : Chunk := ⟨15,
      wordBlock 18 51 0x146d2528cd1a5c536a9a2606ad65ab61709c1c468712a1c8507260a9656b14011a6c533c94d326514198a06861690c6a597aac35b040ec45049d859868686969056a9182a530459591c5449dc528584b095905e661419858a41ba9468a7152c133b11a1161e49d659bac6a181a8a0a5442cd32⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h3 : BetaIrreducible3Modes.m3222.check models[3]! input3=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input4 : Chunk := ⟨16,
      wordBlock 18 58 0x7256d4ccaa518126f151b294a0b533a94daa651a1984066d71a8406ad65ada570ac1c46872609cb4b736aa9c64a82d6a500ab696c11bb1402c6f2b1c291860469b14a2b64119986066281a18570a21ca2bab0d6c103b0c21166e47571480b520cdaab1722229518a9182a518b042eccca471b2906ea51a127594a1812c3566eb1a860⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h4 : BetaIrreducible3Modes.m3222.check models[3]! input4=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input5 : Chunk := ⟨17,
      wordBlock 18 60 0xa9236a6b1b1c49c45046951c4704ad85402b51bc9473251e294a0b533a99076661019ba46a101ab61712a1c84072d2e9656a82d6a4c9a9402a6f1ab696c270b12a2c500b1b2ac732471d14a2b533c94d3265141c288a411aac35b1441162e4a1c1480b520ad905666e51a1a56a1c1a8b06aac6c470459591c546614290eea7152c1334b0d6cd32 ++
      wordBlock 18 2 0x4ab86a0ad⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h5 : BetaIrreducible3Modes.m3222.check models[3]! input5=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input6 : Chunk := ⟨18,
      wordBlock 18 59 0x126c14abc54cc2a9a651a5447111c4704ad65427051bc99840686b5a2706a101ab59709c1c99272d2dcdaaa8076a09da9306a6f1aa462c440b1c2ac732528ad4cf2534c9904665141a085728ae9046b0c21162e4a1c1482b5252d905666e51c870726aa9056a435ac10b458591c5466e71a19da54a29c54b04aec133b1421161e49d659bac⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h6 : BetaIrreducible3Modes.m3222.check models[3]! input6=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input7 : Chunk := ⟨19,
      wordBlock 18 57 0x12ae15334aa085a9a6526e1528cd4cca69161a5a56adc5c470a419916d64697146ca5250da2606aa25c033709c1cb4ba41da9c64a7652a500a9422ada5b046ec70a66182965eb040ec30849d852c1d5252d9b9468695a8707222290d6a5462a470b042ec4704755127714a1612c2564179989866971a8586aa65161e4b0d5a860⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h7 : BetaIrreducible3Modes.m3222.check models[3]! input7=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input8 : Chunk := ⟨20,
      wordBlock 18 58 0x5284d2ae1b1c491c445332a9066a59baa0a54719146ca5254d4b4b68981a8406ad85c468712a1c88072649c99a72d2dcdaab046ec440b1b2accd2b34491a6c528ad90466618198a068215ca2b72cae9046b1441162e461a12c1da435aa460a9386a518458591c6c47551906e66e71a19d6aa869468b04ad161e4a1819a6c6a1829510⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h8 : BetaIrreducible3Modes.m3222.check models[3]! input8=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input9 : Chunk := ⟨21,
      wordBlock 18 55 0x11a4451b094cc251b494cd2459191a544719126f1536a9a2706ad65c46872d2ea09da9402ada5b1c291a6c533c94d3264119945066281a18570a229046b040ec450459b948705252d986866951c870722229056a435aa460a9462a530b34291656461411c5466261aaa1a41ba9c6cb04cd275966eb1a860a5442ccf2⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h9 : BetaIrreducible3Modes.m3222.check models[3]! input9=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input10 : Chunk := ⟨22,
      wordBlock 18 60 0x458d916d6464611d64480d526f14a4612da5500ad46ca51e294a0b533a99ba467651ab596ad85ada5700adc2b072649cb4ba52a29500a7652a09da82d6a500a9422a6f1aa462ada5b00aec11bb1402c70a528ad4cf270a21ca2bb040d162e475712761520cd98a866e51a1a56a2c1c888722a1c8b0a435acccab342a90eeb1422ccea49d652c35 ++
      wordBlock 18 12 0x69505a5594ab85a58d6ad25c9437256ea69964e51a5a57052dcd8a⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h10 : BetaIrreducible3Modes.m3222.check models[3]! input10=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input11 : Chunk := ⟨23,
      wordBlock 18 57 0x126c94ab851a54471114cca711c126f14ad852da551b29478a661019dac686b5a2706a101ab61721029656a8676a4c9a9bc6a918ab696c330b1402c6cab1cc94a2b534c99450728adcb2bb040d162e4b0754870641599b9468695c87072629c9aaa415a90d6a9386a518b11c11616471519b9c686769528b04aec133a5142cd32⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h11 : BetaIrreducible3Modes.m3222.check models[3]! input11=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input12 : Chunk := ⟨24,
      wordBlock 18 60 0x5284d1a64a8216a699459994a3369181a59da41991a5c47191a2606ad85cb4ba41da9c64ab096c70ab34491860475d14a2b66181a08570a21ca2b72cae965eab0d6c103b0c21162e471712761520ad48705252da870721c1c888a9162a470b042d16164a1612c2564179989866e71a19d6a261aa99a417a9528b04aec50849d652c3566eb1a860⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h12 : BetaIrreducible3Modes.m3222.check models[3]! input12=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input13 : Chunk := ⟨25,
      wordBlock 18 60 0x533491c4449b854a33a59baa0a545b591a5c51b29495b6ad85c033709c1c4a872609c99272d2dcdaaa41da9d94a8982a4c9ab296c440b1b2accd2b36a91a6c6411998a0686169046a59791c5c49d85494b525cd986866e51a1a56a1c1c870a435a9c5ca9162a4604755128584b0959a5c6a161aaa1a41ba9468a71b1161e49d65286066eb1a860 ++
      wordBlock 18 1 0x2a6a1⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h13 : BetaIrreducible3Modes.m3222.check models[3]! input13=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input14 : Chunk := ⟨26,
      wordBlock 18 55 0x1c44051ea9a5a5709a29066a59baa0a5b044ec72a489814a0b533a94daa651a19ba468981a840711a1c98272649c99aa82d6ada5b046ec488b1b291860469b14a2b533c9904666181a18570a21ca2bb14412c1d5202d486866e52a460a93c6a51845859906e66e71a19da43ba9468b04ad161e4b0d5a8606a2829510⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h14 : BetaIrreducible3Modes.m3222.check models[3]! input14=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input15 : Chunk := ⟨27,
      wordBlock 18 56 0x49b25cb73a419947325282da2606ad65ab6172101c850a595aa0b5a9402c330b14011860528ad4cf2534c9945066181c288728ae965eb040d162e47171480b520ad497366951a8b06aac5c87072221c8a8a435a9c5ca9162a460a94c2ccca459591c5449dc528584b095905e66971a0b5a43ba9c54b04cd161e4b0d5a860⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h15 : BetaIrreducible3Modes.m3222.check models[3]! input15=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input16 : Chunk := ⟨42,
      wordBlock 18 59 0x2208d12cac2af192dcc15280932429181264a10ee882d62b598ad86448891bcaa0b5aa162c6cab3448151006eb027590a18042888587a1bac88a22965eaa182ac35ab2d412ee04d701394093c425590958425711232848ea126aa121e8b0764ccaa54629c5ca9162a460b11c2ccca88ac22c2590ac2905ea43bac12bb14a24288933caccf2⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h16 : BetaIrreducible3Modes.m3222.check models[3]! input16=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input17 : Chunk := ⟨43,
      wordBlock 18 57 0x1b84882b641730abc445308435a20a592dcc19100961446f212348498284b1a16d686d7222808ad6642809334a9daca9bc6c033b1102ccd2b36a81450054401bac09d6428600a2821baca431a965eaa182ac35b040ec45004b58135c04eb025a5123c849aa84aa22c1d90aa24a33a435a22a08aa86905ea41ba9c54933caccf2⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h17 : BetaIrreducible3Modes.m3222.check models[3]! input17=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input18 : Chunk := ⟨44,
      wordBlock 18 58 0x114002af1b23aac8f20a4604508126084b4b86d72209d882d62ac99122246f292d2e9c64a8982a6f1b00cec70a06eb027590a180428886eb22699a411aa860ab0d6acb5b040ec30804d7013ac093c425590969448ca123a848f284aa222988b2764ccaa5462a4f1b042eccca88a822aa190ac24ceaa41ba946890a224a2b933caccf2⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h18 : BetaIrreducible3Modes.m3222.check models[3]! input18=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input19 : Chunk := ⟨45,
      wordBlock 18 60 0x6e90451009d842af1114c210d686d52c8eab23c8185006440258d0ab84427011bca10ee8755220b58aa262da5900ae4b4b9334a9656a6142a0b5ab696c02bb09c2c488b12a2c6cab1ccacd1205140151010a2222888aba690c6ab0d6acb5b11402561123a848f21262a12d690aa24ccaa415aa4e1a93c62ae190ac24a0ba43ba9c548b2d6ccf2 ++
      wordBlock 18 1 0x24b53⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h19 : BetaIrreducible3Modes.m3222.check models[3]! input19=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input20 : Chunk := ⟨46,
      wordBlock 18 53 0x2a840b2308453084358191806e7024c10a460450812308499212d2c4daa84b1a209d88a02448892d2e902ea61429910a76b2a09da9306c02bb1bcac70ab33481450054401bac09d64428810c22161e88a22269904e50139c04eb02559126aa22988abc69056b11c22a99a71524288928ae4cf2a5142ccf2⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h20 : BetaIrreducible3Modes.m3222.check models[3]! input20=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input21 : Chunk := ⟨47,
      wordBlock 18 60 0x9b861b54875724b730963427710a4602ae111420499212d2e12e685b5a1a5c87552209d8ab2642809122246ca9334a9076a54029c64a7652a035a8276a270aa162ac25ab696c270b3348286010a22161e88a222699a597a9c74aa182ac35b040c135c04e50255909584257184a6212d68b0764a339332a90d6b042eccca8aa662ae1a417a4288 ++
      wordBlock 18 9 0x1500064001ba40a4002ac9114004b0b06e502518⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h21 : BetaIrreducible3Modes.m3222.check models[3]! input21=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input22 : Chunk := ⟨48,
      wordBlock 18 60 0x12cac1d9c8435a1b54882962c85a61a2c72ab21a0152805b581b9c096142ae10ad84452812648499a12d2e101e84a0212e6852a216d68755222808ab262cad90a0246caa407a9c64a8676a918ab696c02bb1102c6cab334acd12054401bac86eb22aa9a411aa86004e50139c04eb0259d1262849aa8485a121e90aa24cca8aa862ca5a41ba9c6c ++
      wordBlock 18 3 0x2414b92d4e20ad⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h22 : BetaIrreducible3Modes.m3222.check models[3]! input22=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input23 : Chunk := ⟨49,
      wordBlock 18 55 0x2c8c2114c210d60646029181142048d21260a1c5488982228090a0246f292d2e4cd2936aa9850a9bc6c440b1c2accd205140151006eb027590a1804288869b21bac89a6690c6aa182c103b0c2012d604d7024f10969449aa84a6212a884b5a2af1a415aa460a9462a53088a822a99a41ba9c54a71b24288933caccf2⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h23 : BetaIrreducible3Modes.m3222.check models[3]! input23=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input24 : Chunk := ⟨50,
      wordBlock 18 60 0xb232ac8eab23c81b5c0a4602ae11142046f2126484b4b86d7220b5900ce4b4b9334a9500a6462a0b5a9402ada5b00aec033b1402c6cab1c2accd209d64428888a222699ab0d6acb5b0c2012ee04e5024f10956425a5123a8494b84b5a12ee88a622af18b2764a33a435a9518a9386a4f1b042eccca8aa662ae190ac24ceaa43bac50890a224cf2 ++
      wordBlock 18 6 0xa8036ac0d06e904b0b06e502af1⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h24 : BetaIrreducible3Modes.m3222.check models[3]! input24=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input25 : Chunk := ⟨51,
      wordBlock 18 60 0x8435a1b5489b869928a8c62c8f205b58185006e70227009bc42ae10b694427011e284b4b136aa12c684b9a12f68755226f18ab262da592d2e4cd2a40ba9850a8076a19daa462c02bb1102c6ca05140151006eb21baca431ac45004e50139c09584259d123c8498a126aa121e848ba4ccaa9386a4f1a9462c470b332a2ae1a7152c12bb34aaccf2 ++
      wordBlock 18 9 0x241538439a414b92d4e10f6aa10210c6111c04530⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h25 : BetaIrreducible3Modes.m3222.check models[3]! input25=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input26 : Chunk := ⟨52,
      wordBlock 18 60 0x92dcc1910064601b9c076501dac09dc42918112204508114a0499212d2c4daa84a02161686d72209d8aa262b6190a024488a40ba9076a61629c64a76b2a01da80d6a270a9402a858ab096c033b1c2acd12054401bac09d64286010a2043088587a1bac88a222699a597aa860ab0d6c10304e5013ac095842571096762c1da9182c470a417a4288 ++
      wordBlock 18 3 0x4b2b882161d5c⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h26 : BetaIrreducible3Modes.m3222.check models[3]! input26=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input27 : Chunk := ⟨53,
      wordBlock 18 60 0x86d521d5c88294138409614258d096b42ae1126484b4b852a222808ab262b59900ce44a892d2e4cd2a41da96d6a76529daca9326a858ab696c6cab33481bac09d66161e86eb22aa9a597aa860ab0d4135404d70139404eb02561095c425a51252c498a126aa12a884b5a2c1d928ce4ccaa435a9458a7172a458b11c2ccca88a822aa1a417a906e ++
      wordBlock 18 6 0x6e101ba40ab2620ad905cc47aa⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h27 : BetaIrreducible3Modes.m3222.check models[3]! input27=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input28 : Chunk := ⟨54,
      wordBlock 18 57 0x2208d12caec8ea054a01b9c0a46046f21264a10ee84a8220b589bc62ac990a02448891b2a46f2a7192a01da82d6a6f1b3448151006eb0286010a22161e869b222888aba69046aa182ac35b1440139404e7013ac093c4259d0969448ca123aa121e8abc64a339332aa460a93c6ccca8aa86906ea71b2c12b8b2d64288933caccf2⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h28 : BetaIrreducible3Modes.m3222.check models[3]! input28=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input29 : Chunk := ⟨55,
      wordBlock 18 60 0xab2445100abc4453092dcc19100932424e91122046f286d7220b58ad662b619334a9656b00cc14500544027590a182161e88a229046a431aa860ab2d6c10304b5812ee04d7025590958448ca123a848f2125ce121e84b5a12ee8aac62c1d928ce90d6a5162a458a9182a530b332a22b08b09642b0a417a90eea7152c133b33aa4288928aeccf2 ++
      wordBlock 18 1 0x1900⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h29 : BetaIrreducible3Modes.m3222.check models[3]! input29=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

theorem span3222 : BetaIrreducible3Modes.m3222.Ranked models[3]! BetaPrefixes.p331 4 34 :=
  (((((ModeRow.Ranked.leaf (j:=4) (ids:=BetaPrefixes.p331) input0 (by decide +kernel) h0).append ((ModeRow.Ranked.leaf (j:=5) (ids:=BetaPrefixes.p331) input1 (by decide +kernel) h1).append (ModeRow.Ranked.leaf (j:=6) (ids:=BetaPrefixes.p331) input2 (by decide +kernel) h2))).append (((ModeRow.Ranked.leaf (j:=7) (ids:=BetaPrefixes.p331) input3 (by decide +kernel) h3).append (ModeRow.Ranked.leaf (j:=8) (ids:=BetaPrefixes.p331) input4 (by decide +kernel) h4)).append ((ModeRow.Ranked.leaf (j:=9) (ids:=BetaPrefixes.p331) input5 (by decide +kernel) h5).append (ModeRow.Ranked.leaf (j:=10) (ids:=BetaPrefixes.p331) input6 (by decide +kernel) h6)))).append ((((ModeRow.Ranked.leaf (j:=11) (ids:=BetaPrefixes.p331) input7 (by decide +kernel) h7).append (ModeRow.Ranked.leaf (j:=12) (ids:=BetaPrefixes.p331) input8 (by decide +kernel) h8)).append ((ModeRow.Ranked.leaf (j:=13) (ids:=BetaPrefixes.p331) input9 (by decide +kernel) h9).append (ModeRow.Ranked.leaf (j:=14) (ids:=BetaPrefixes.p331) input10 (by decide +kernel) h10))).append (((ModeRow.Ranked.leaf (j:=15) (ids:=BetaPrefixes.p331) input11 (by decide +kernel) h11).append (ModeRow.Ranked.leaf (j:=16) (ids:=BetaPrefixes.p331) input12 (by decide +kernel) h12)).append ((ModeRow.Ranked.leaf (j:=17) (ids:=BetaPrefixes.p331) input13 (by decide +kernel) h13).append (ModeRow.Ranked.leaf (j:=18) (ids:=BetaPrefixes.p331) input14 (by decide +kernel) h14))))).append ((((ModeRow.Ranked.leaf (j:=19) (ids:=BetaPrefixes.p331) input15 (by decide +kernel) h15).append ((ModeRow.Ranked.leaf (j:=20) (ids:=BetaPrefixes.p331) input16 (by decide +kernel) h16).append (ModeRow.Ranked.leaf (j:=21) (ids:=BetaPrefixes.p331) input17 (by decide +kernel) h17))).append (((ModeRow.Ranked.leaf (j:=22) (ids:=BetaPrefixes.p331) input18 (by decide +kernel) h18).append (ModeRow.Ranked.leaf (j:=23) (ids:=BetaPrefixes.p331) input19 (by decide +kernel) h19)).append ((ModeRow.Ranked.leaf (j:=24) (ids:=BetaPrefixes.p331) input20 (by decide +kernel) h20).append (ModeRow.Ranked.leaf (j:=25) (ids:=BetaPrefixes.p331) input21 (by decide +kernel) h21)))).append ((((ModeRow.Ranked.leaf (j:=26) (ids:=BetaPrefixes.p331) input22 (by decide +kernel) h22).append (ModeRow.Ranked.leaf (j:=27) (ids:=BetaPrefixes.p331) input23 (by decide +kernel) h23)).append ((ModeRow.Ranked.leaf (j:=28) (ids:=BetaPrefixes.p331) input24 (by decide +kernel) h24).append (ModeRow.Ranked.leaf (j:=29) (ids:=BetaPrefixes.p331) input25 (by decide +kernel) h25))).append (((ModeRow.Ranked.leaf (j:=30) (ids:=BetaPrefixes.p331) input26 (by decide +kernel) h26).append (ModeRow.Ranked.leaf (j:=31) (ids:=BetaPrefixes.p331) input27 (by decide +kernel) h27)).append ((ModeRow.Ranked.leaf (j:=32) (ids:=BetaPrefixes.p331) input28 (by decide +kernel) h28).append (ModeRow.Ranked.leaf (j:=33) (ids:=BetaPrefixes.p331) input29 (by decide +kernel) h29))))))


end Seven.GateBits.BetaIrreducible3Rows31
