module

public import Draft.Core.GateRowsData.Suffix32111
public import Draft.Core.GateRankedSpan
public import Draft.Core.GateRowsData.BetaIrreducible4Modes
public import Draft.Core.GateRowsData.BetaPrefixLists

@[expose] public section

/-! # Scalar-representative centre-word blocks -/

namespace Seven.GateBits.BetaIrreducible4Rows1

def input0 : Chunk := ⟨10,
      wordBlock 18 55 0xa9085004e10264405912164599a10168b2364a13240b8a9182ae70c033440b9201d48981474951dc54813870b6209d88a022a89900ae403331441186088a224c3526e50a43529460ca33458b927614a1c12c1d520ad494b8485a122e88a622c9d254a0961631420c70a461612c2525440961e32cad28608b0d64288⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h0 : BetaIrreducible4Modes.m2574.check models[3]! input0=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input1 : Chunk := ⟨14,
      wordBlock 18 58 0x5284d166664aa29328b044d2260509c147715204d4a0b676b1ab9c70ac1c48872a269c64a744aa0f6a846ea260a89c2a4c9b09c2c4c9b1b2ac6f2528ad4c3566182965eb1441162e4b075480b520ad98a86a2c1c888722a1c8b0a7172a460a93c6a5184616128584b0959b9c6867690eea54a2c12bb34a9165e49d659bac6a1829510⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h1 : BetaIrreducible4Modes.m2574.check models[3]! input1=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input2 : Chunk := ⟨15,
      wordBlock 18 57 0x14250b0c42c6f171141a458a49b9201d48981427051dc5aa5c706b5c270721429d12a8982a6f1b1ccacd12469b14c356514198a068615caa9a597ac103b1441166e49d852c1d521a14973662a1a870a9162a460a93c6a530b14c11656461611c6c4a1612c25641b99a5c6aa86906ea51a29c54b04cec4684597927596a2829510⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h2 : BetaIrreducible4Modes.m2574.check models[3]! input2=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input3 : Chunk := ⟨16,
      wordBlock 18 60 0x64a82c6f1459992d5c528cda29872ac692eea5182a318b13c516364656d2c6452d2da1ad68a81aba471221c982a446e9500a71929ceaa9422c500b1bcac70a528ad4c356411998a070a229046b040d166e520cd48685252d98a868695aab172221c8b0a5462a4f1a9462c10bb3429989868275a8986aa6690eea51a2c5084a1812c3566eb1a8a0⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h3 : BetaIrreducible4Modes.m2574.check models[3]! input3=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input4 : Chunk := ⟨17,
      wordBlock 18 60 0x51d45a58d6ae311a2b68a21122e460ad2c0d64aa1a18d69695a88872ac6a6e1459d91c2d4b591427051d254b4b66101a0ad6aa25aba4721429d12a8cc2a500b0cc2c4c9b13a6c500b1b2ac732528ad4c356411994506aaa5c288a71d2c103b1441162e49d852870520ad48335252d9056662a19b9468695c8b0b332916566614290ee4b0d69510 ++
      wordBlock 18 2 0x48d312b64⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h4 : BetaIrreducible4Modes.m2574.check models[3]! input4=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input5 : Chunk := ⟨18,
      wordBlock 18 59 0x1234c48d714a1369235a288448b999aa68a61a888711c29328b044d102e509c198806ae71c27071221c85072669ca89a44ae9d12a846ea133a9306a508b1c291c74528ad945068215c288a431aac74b040ec510458b92c1d520ad48705252dc9aaa435a9518a93c6c10bb3429165647151985068675a8986aa65161e49d659baca5442cd32⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h5 : BetaIrreducible4Modes.m2574.check models[3]! input5=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input6 : Chunk := ⟨19,
      wordBlock 18 60 0x459999066a439a92d6a5182cd1a505cd47715254d4b4b66649a2706a971c27071221c88072a269076a540296d6a71929cd2a8982a270a9326a500a9422c11bb09c11860530d5986068215c288a71d2c103b0c2127614b07548705252d9b94721c290d6a5462a4e1a9462c10bb11c2cd0a475512c2566261a09d6a261aa994597928604b0d5a860 ++
      wordBlock 18 3 0x147516499a92e6⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h6 : BetaIrreducible4Modes.m2574.check models[3]! input6=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input7 : Chunk := ⟨20,
      wordBlock 18 60 0xb0b3916665052da5a5706369328a8c62c113b0ca2cd1a489812c2d51d25481b5254d4b4b68a81ab9c6ae91ada5712a1c9927266a9440a744a9d2aa846ea440a9326a918b1b2acd12498794a2b6411998a072aa6c510459b92c1d520ad494b662a19b94a435aa518458591d54641b99b9c68675aaa1a41ba9528b14a1161e4a1819bac6a2829510 ++
      wordBlock 18 3 0x14b5351d46c6c9⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h7 : BetaIrreducible4Modes.m2574.check models[3]! input7=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input8 : Chunk := ⟨21,
      wordBlock 18 60 0x509412d5c68a61c470a49baa318b044d2c64509c14676686b5a2a06aa25aba4709c1c48872141c98272a269d12a83daa508b1cc91a6c64119945066281c28872aa690c6ab1d2c103b1441166e4a1c14868521c1494b66951c870726aa9518a93c6a518b042ecd0a459591c54471b1906e68275a8986aa86906ea51a127594a181a8a0a5442cd32⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h8 : BetaIrreducible4Modes.m2574.check models[3]! input8=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input9 : Chunk := ⟨22,
      wordBlock 18 60 0x68a22a308448b92c0d4b5714a3364aa1a18d6a221cab1a439a92d6a4bbaa318b13c516364654d195b518d9495352d2d988066e91a0ad68ac1aba472201ca89a43da9500a5b5a9cd2a9402c0f6b1402c70a528ad4c3568215c288b040ec308458b91d5c49d8548335252d98a868695c8b0a435a9518a9386a518b042ecd0a6a261aa994b0d6ccf2 ++
      wordBlock 18 6 0xa5b9923644ad914751a738999a2⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h9 : BetaIrreducible4Modes.m2574.check models[3]! input9=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input10 : Chunk := ⟨23,
      wordBlock 18 60 0x51d45ab8cb1bc5c4505052d99aa68635a5a5711c290e6a4ca2c1134b591427052d2d9840681d9a2706a101ab9c6ae91c84072141c99aa44ae9d12a846ea4c9a9bc6a918b0cc2c4c9b1402c732498794a2b651429c74458b927614b07548705252d905666e51a1a56a1c1c9aaa435aa4f1a9462ccca45959985066e729528b04ad161ea5442cd32 ++
      wordBlock 18 3 0x1ad8d48d912b64⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h10 : BetaIrreducible4Modes.m2574.check models[3]! input10=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input11 : Chunk := ⟨24,
      wordBlock 18 57 0x14a13459999066a419a9328b044d102e505cd477152d2d99926ae71c27071221ca89a44ae9c64a744aa076a8982a500a9422c076b09c2cd12461814c3566181c288a597ac103b0c22c510458b927614b07548705252dc870726aaa518b042d1616461612c2566e71a19d6a261aa99a54a2c508b34a9165e4a1812c3566eb1a860⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h11 : BetaIrreducible4Modes.m2574.check models[3]! input11=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input12 : Chunk := ⟨25,
      wordBlock 18 60 0x51d46c6c9b134516665052da458a49ba92d6a5182c0ce480752260509c1477152d2d99926a971c1ad709c1c4a8a734aa05ea8982a4c9b01bac270b1102c6cab33494c3566281a18572aa6965e459b92c1d521c1494b525cd98a866e51a1a56a1c1c8707262aa458a9182a470b11c11c6c4755128584b095906e6aa86906ea51a1165e66eb1a8a0 ++
      wordBlock 18 1 0x14153⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h12 : BetaIrreducible4Modes.m2574.check models[3]! input12=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input13 : Chunk := ⟨26,
      wordBlock 18 60 0x5284d16665002d4a3372ac69328b044d22605204d4a0b68a81ab9c6b695c2b071221c98272a269440a71929d12a83daa4c9aa462ac64b1326c6cab1bc9261e528ad4c3566281a185a411ac510459b92c1d520cd4868662a19b946a2c1aab172221c8b0a9182a4f1a94611616641b9a19da43ba9528a71b2c12bb34a9161e4a1812c356a2829510⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h13 : BetaIrreducible4Modes.m2574.check models[3]! input13=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input14 : Chunk := ⟨27,
      wordBlock 18 60 0x5094192a86916292eeb044d201d48981427051dc54a0b6a971c2b071221c85072a269c64a744aa05ea8982c330b1326c6cab1cc91860528ad4c3565141986070a21caa9a597ac103b1441162e49d852c1d5202d482b521c149736415998a866951a8b06aac5c8b0a9162a460a93c6a5304595928584b0959a5ca43baccea459792c356a1829510⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h14 : BetaIrreducible4Modes.m2574.check models[3]! input14=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input15 : Chunk := ⟨42,
      wordBlock 18 58 0xad9246c9b244c457112dce20258b2364a13a64a2ac5cb044ec8700664823640ad8444c98489a1616873aa4033a744aa0f6a846ea4c9aa460159506eb2161e868ae2288a597aa860ab1d2c51004e50139c0958425710967448ca125cc49aa84aa22af18b0764a33a9182a518b332a22b0a43ba9528b04aecd2a8b2d64288928ae9510⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h15 : BetaIrreducible4Modes.m2574.check models[3]! input15=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input16 : Chunk := ⟨43,
      wordBlock 18 60 0x66a8235c115c447aa12dce20a5a61a2ac5cb044ec9330634823a40ad8612a084b1a16d6872b6201d8889a2280900ce428091bca4a1b932b64cd2a43da96d6a64429d12a83daa858b01bac33006eb027590a58e161e92aa690c6aa182ac74b040c13ac095842571125cc49aa8b0764a33a9162a460a93c6c53088a822ca5a41ba2c35a5442cd32 ++
      wordBlock 18 8 0x92b46c310076a82b5c0ae92c6f1b244c44d1⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h16 : BetaIrreducible4Modes.m2574.check models[3]! input16=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input17 : Chunk := ⟨44,
      wordBlock 18 60 0x66a8235c113c69460a5bb8195b06d7023a409614454912d2e10ee84a821cea8827620b58b2b6403390a0246ca91bca911ba54029c64a73aaa0f6aa462ac64b046c1bac09d6442ce868ae2288a411aa860b040c12ee04d7025590969448f21252c49aa84a6212a88b2769518a9182a4f1a9462c10bb342a2a998aa8690eea51a2c5088b2d64288 ++
      wordBlock 18 7 0x17a20ad302ba411bc646f1b1bc419a2⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h17 : BetaIrreducible4Modes.m2574.check models[3]! input17=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input18 : Chunk := ⟨45,
      wordBlock 18 60 0x12ba444f18b23696eeb044ec93304b1812f60654c199208e90258d09bc42b610b69444e911524495312d2e14a885b5a1cad8734a1cea882d62cad900ae40339334a9500a5b5a9ceaa744aa0f6a9326a6f1056542963868ae2288a431a9c74b040ec510093c448ea123c8498a84bba4a33a435a22b0a43ba9c54b04ce2cb590a224a2ba5442cd32 ++
      wordBlock 18 7 0x2b8c882364ad10ae9246c9a5bd8238c⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h18 : BetaIrreducible4Modes.m2574.check models[3]! input18=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input19 : Chunk := ⟨46,
      wordBlock 18 60 0x8ab062c8d9284e4af1b044ec93306648454912d2e102e85b5a209d88a0226f18aa262c2d90a0296d6a74aaa0f6a8cc2a508aa462c0f6b0cc2c70a056541bac09d66161e868ae228889a6690c6ab1d2c103b144012d604e5024f109674494b126aa121e848ba12d688a622af18b27690d6a5462a4f1a9462c10ba54a2c12b90a224cf2a5442cd32 ++
      wordBlock 18 7 0x2b4c9004c2b9c08d30239c113c6162e⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h19 : BetaIrreducible4Modes.m2574.check models[3]! input19=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input20 : Chunk := ⟨47,
      wordBlock 18 60 0xb13444b738b23690e6a5182ac5cb21c2cd1a04b9816d60664823a409634454912d2e12e685b5a1a1b8734a20358827622e6900ce423690a024a1b9334a9076a5b5a9918aa462c076b09c2c500b1c28159509d66161e88a224c35a71d2a860b040c135c095c4494b125ce12d68b2764a33a435a9518a9182a470a9462c10b8ab86905e8b0d64288 ++
      wordBlock 18 6 0xae3246d10ae929ce20668a9860⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h20 : BetaIrreducible4Modes.m2574.check models[3]! input20=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input21 : Chunk := ⟨48,
      wordBlock 18 60 0x858ba221e9284ec1130664823a4096b42b6111524495312d2e16d6872b6201d88a0222e68ab262cad92b264cd2a446e96d6a64429918a71929d2aa846ea918ab192c11bb1100159506eb042ce8587a1a2b90b3aa860b144012d604eb0256109674494b126aa121e848ba12d68b07642a8a435a9518a9182a5188b296906ea54a2c12b928ae9510 ++
      wordBlock 18 8 0xae3240130ae9246c9b1b24238c11546261e⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h21 : BetaIrreducible4Modes.m2574.check models[3]! input21=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input22 : Chunk := ⟨49,
      wordBlock 18 60 0x113c62c8d92bc69868b044ec93306348195b06d7023a4115244b4b85b5a1cad8734a209d88a022cad90a0246f2a43da96d6a744aa918ab192c0f6b0cc2c70a06eb0275988a222699a431aa860b040ec51004eb024f109694494b126aa129884aa22af18b27690d6a5462a460a93c6a518b042e2a998b296906ea7152c13390a224cf2a5442cd32 ++
      wordBlock 18 5 0x2b4c92b441daa0ae9019aa⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h22 : BetaIrreducible4Modes.m2574.check models[3]! input22=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input23 : Chunk := ⟨50,
      wordBlock 18 60 0x113c62c8da439a96ee0656c199206d7023a40963445491254c4b4b852a216d6872b61cd2873aa209d88a024033a43da911ba540296d6a734a9ceaa83daa500a9422a918b046eccd20565427590a58e228889a66c10304bb848ea123c8494b1262a12a884b5a12ee8abc62c9d928ce90d6a5462a4e1a9462c10b8aa6642b0b33aa2cb590a22ccf2 ++
      wordBlock 18 8 0xae3246d10ae9246f1a7388238cb1344235c⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h23 : BetaIrreducible4Modes.m2574.check models[3]! input23=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input24 : Chunk := ⟨51,
      wordBlock 18 60 0xb044ec93304b98199208e90258d0ad842da511524495312d2e16d6870b6201d88b9a26f18a86e2ac98b0b6402b92b2696d6a64429d2aa9402a918b046ec330b1326c732056541bac0a58e161e868ae42cea431a9c74b040c1394093c4259d123c8494b1262849aa8487a122e84b5a2c1d9332a90d6a5462a4f1a9462cccaa54a2c12bb34aa9510 ++
      wordBlock 18 13 0x2b8c9004c2b9c0ae9246c9b1bc6c91308e3044f1858ba4a1392bc690e6⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h24 : BetaIrreducible4Modes.m2574.check models[3]! input24=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input25 : Chunk := ⟨52,
      wordBlock 18 59 0x2b4c05e482b64a61804b73858ba2c8d9284e9066ab172c113b21c0199208d904549840ba12268585a209d8889a4033a744a9d2aa81daa270aa462c076b09c0159506eb027598587a1a2b88a224c35a597aa860ab1d0139409584257109674494b125cc49aa848ba2c9d928ce9c5ca9182a470a9462c10bb342a9528b04ae2c3590a229510⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h25 : BetaIrreducible4Modes.m2574.check models[3]! input25=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input26 : Chunk := ⟨53,
      wordBlock 18 60 0xb134419aa08d704b73882969460ab172c87006648258d1152445ad12d2e16d688076228088b9a2a1b8ab26403392b264cd2a41da96d6a734aa858b09c2c440b1b2accd205654275910b3a161e930d6965eaa180135c04e5013ac095c4494b125cc49aa84aa212d68b07642a8928ce90d6a5162a458a9182a4e188a822ca5a417a906ea51a22c35 ++
      wordBlock 18 8 0xae3246d10ad702ba491b269ce2b1b24238c⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h26 : BetaIrreducible4Modes.m2574.check models[3]! input26=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input27 : Chunk := ⟨54,
      wordBlock 18 60 0xb244c239c113c62c8d9284e9928a819ac1130664823a41132444e984a821616873aa201d8a86e4033a64429d12a74aaa0f6a846ea6f1aa462ac64b046ecd1206eb2161e868ae2288a411aa860b144012ee04e50259d0969448ca123c849aa8487a12a884bba2c1d90aa24a33a5462a460a9462ccca88ac242b0a43ba9528b04ae2cb590a229510 ++
      wordBlock 18 4 0xae904ac991b2646f1⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h27 : BetaIrreducible4Modes.m2574.check models[3]! input27=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input28 : Chunk := ⟨55,
      wordBlock 18 60 0x91b26c6c9b244c457112dce2c8da5bbaac5cb044c18d208d902b611132444e985b5a1cd2873aa201d900ce4cd2a5b5a9910a71929ceaa744aa4c9a9402a85809d66161e868ae2288a597aa860ab1d2c103b144012d604bb825611232848ea123c849738487a12a88b0764a33a435a9458a7172a458a918222b0a417a90ee8b2d64288928ae9510 ++
      wordBlock 18 2 0x92b442b64⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h28 : BetaIrreducible4Modes.m2574.check models[3]! input28=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input29 : Chunk := ⟨98,
      wordBlock 18 57 0x2c8cac444f2561652a199926ae71c99272a269c64a74aaa4c9ab192c270b13271364c5c4b2364ca4632b61d1c4b477166181acb5a597ac510c8a234b2b66e51c888722c1c9aaa7172a460a93c6a518b332b1310c4ca3135cc9d85905e68675a858a43ba9528b04aec528c82d722b0d05cf42b066eb1a860a5442ccf2c9d674288⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h29 : BetaIrreducible4Modes.m2574.check models[3]! input29=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

theorem span2574 : BetaIrreducible4Modes.m2574.Ranked models[3]! BetaPrefixes.p331 5 35 :=
  (((((ModeRow.Ranked.leaf (j:=5) (ids:=BetaPrefixes.p331) input0 (by decide +kernel) h0).append ((ModeRow.Ranked.leaf (j:=6) (ids:=BetaPrefixes.p331) input1 (by decide +kernel) h1).append (ModeRow.Ranked.leaf (j:=7) (ids:=BetaPrefixes.p331) input2 (by decide +kernel) h2))).append (((ModeRow.Ranked.leaf (j:=8) (ids:=BetaPrefixes.p331) input3 (by decide +kernel) h3).append (ModeRow.Ranked.leaf (j:=9) (ids:=BetaPrefixes.p331) input4 (by decide +kernel) h4)).append ((ModeRow.Ranked.leaf (j:=10) (ids:=BetaPrefixes.p331) input5 (by decide +kernel) h5).append (ModeRow.Ranked.leaf (j:=11) (ids:=BetaPrefixes.p331) input6 (by decide +kernel) h6)))).append ((((ModeRow.Ranked.leaf (j:=12) (ids:=BetaPrefixes.p331) input7 (by decide +kernel) h7).append (ModeRow.Ranked.leaf (j:=13) (ids:=BetaPrefixes.p331) input8 (by decide +kernel) h8)).append ((ModeRow.Ranked.leaf (j:=14) (ids:=BetaPrefixes.p331) input9 (by decide +kernel) h9).append (ModeRow.Ranked.leaf (j:=15) (ids:=BetaPrefixes.p331) input10 (by decide +kernel) h10))).append (((ModeRow.Ranked.leaf (j:=16) (ids:=BetaPrefixes.p331) input11 (by decide +kernel) h11).append (ModeRow.Ranked.leaf (j:=17) (ids:=BetaPrefixes.p331) input12 (by decide +kernel) h12)).append ((ModeRow.Ranked.leaf (j:=18) (ids:=BetaPrefixes.p331) input13 (by decide +kernel) h13).append (ModeRow.Ranked.leaf (j:=19) (ids:=BetaPrefixes.p331) input14 (by decide +kernel) h14))))).append ((((ModeRow.Ranked.leaf (j:=20) (ids:=BetaPrefixes.p331) input15 (by decide +kernel) h15).append ((ModeRow.Ranked.leaf (j:=21) (ids:=BetaPrefixes.p331) input16 (by decide +kernel) h16).append (ModeRow.Ranked.leaf (j:=22) (ids:=BetaPrefixes.p331) input17 (by decide +kernel) h17))).append (((ModeRow.Ranked.leaf (j:=23) (ids:=BetaPrefixes.p331) input18 (by decide +kernel) h18).append (ModeRow.Ranked.leaf (j:=24) (ids:=BetaPrefixes.p331) input19 (by decide +kernel) h19)).append ((ModeRow.Ranked.leaf (j:=25) (ids:=BetaPrefixes.p331) input20 (by decide +kernel) h20).append (ModeRow.Ranked.leaf (j:=26) (ids:=BetaPrefixes.p331) input21 (by decide +kernel) h21)))).append ((((ModeRow.Ranked.leaf (j:=27) (ids:=BetaPrefixes.p331) input22 (by decide +kernel) h22).append (ModeRow.Ranked.leaf (j:=28) (ids:=BetaPrefixes.p331) input23 (by decide +kernel) h23)).append ((ModeRow.Ranked.leaf (j:=29) (ids:=BetaPrefixes.p331) input24 (by decide +kernel) h24).append (ModeRow.Ranked.leaf (j:=30) (ids:=BetaPrefixes.p331) input25 (by decide +kernel) h25))).append (((ModeRow.Ranked.leaf (j:=31) (ids:=BetaPrefixes.p331) input26 (by decide +kernel) h26).append (ModeRow.Ranked.leaf (j:=32) (ids:=BetaPrefixes.p331) input27 (by decide +kernel) h27)).append ((ModeRow.Ranked.leaf (j:=33) (ids:=BetaPrefixes.p331) input28 (by decide +kernel) h28).append (ModeRow.Ranked.leaf (j:=34) (ids:=BetaPrefixes.p331) input29 (by decide +kernel) h29))))))


end Seven.GateBits.BetaIrreducible4Rows1
