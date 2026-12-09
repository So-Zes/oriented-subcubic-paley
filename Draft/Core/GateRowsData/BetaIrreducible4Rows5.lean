module

public import Draft.Core.GateRowsData.Suffix32111
public import Draft.Core.GateRankedSpan
public import Draft.Core.GateRowsData.BetaIrreducible4Modes
public import Draft.Core.GateRowsData.BetaPrefixLists

@[expose] public section

/-! # Scalar-representative centre-word blocks -/

namespace Seven.GateBits.BetaIrreducible4Rows5

def input0 : Chunk := ⟨339,
      wordBlock 18 60 0x4f0d4b5a53ac0ceb94ccaa33561d6c0cd90339400e7923a408ea0b3ae91302e4c91936764ed853d645595968405b0b56d545b59334a9cdac73712cdd273751ced875330d82b76364da408b9a24c1195963ceaa7534cd554761032dc08b7a236c0cdb1336cccdb9439c093761571133761d454f5354d8234e58d39e28eb8c5654d5d54d440f634c ++
      wordBlock 18 7 0x1682bcd2c4bda54c9db30b5da44b6b4b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h0 : BetaIrreducible4Modes.m2574.check models[3]! input0=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input1 : Chunk := ⟨340,
      wordBlock 18 60 0xce4ab3b41d9ca8b5282d6b4d792396b4e9023ac2d302e4c91936564d9d938404f0b55656559d957495656d68405ad316c2dcd5073712cdccb3749d456f5330d5c4b648dda46b6b4cdad70bbac354413046cc217534c36c0cdb3336e50e59d39c0936465b5116d4c5b57337413ae715943571535133d4d13609dd8d13670a39e695c74d450f6085 ++
      wordBlock 18 9 0x3692a4c1d93276d9524eb034c8b93b41561c33328⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h1 : BetaIrreducible4Modes.m2574.check models[3]! input1=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input2 : Chunk := ⟨341,
      wordBlock 18 60 0x4c9d93d544f0d4b0262d694eb033b408ed8d4ed075b542ee90bda23a408eb0b4c99937514f0953d645656f3300cd5073751cddc73b61d456f5541d92176902da468b9a2396553860cc217534cd5544b7022de88da3336c0cdb9439c0936664dd0559735b0756d4cd454f5354d8237635c39634e78a3ae3159435654d5d54d9c2b5143d8217634c ++
      wordBlock 18 1 0x13076⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h2 : BetaIrreducible4Modes.m2574.check models[3]! input2=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input3 : Chunk := ⟨342,
      wordBlock 18 60 0x3b614ed8d4c19956465a52f30a5d852f672a2d614db8c396b4e9824c91932664ed853d645585957495606d601dcd2073b61d446f5280d4d935749d846f691adad30b9a22eeb0d5103965530464e1833085d4d3355512de08b7a236c4cdb8439e0936464d9995c445b1116d4ccda073761d454f5354d5a04e58d39e28eb8c3ae715953575536085 ++
      wordBlock 18 5 0x3692a2f694d61e3acacb5a5⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h3 : BetaIrreducible4Modes.m2574.check models[3]! input3=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input4 : Chunk := ⟨343,
      wordBlock 18 60 0x2d694eb033b42930664ed055870cc294b585396b4e91a3ac2ceba44c1b932464c99936764f19156565656d69435ad316b5c5b19334a9ce40b3aa1d456f5330d5ccb60add9237691a2e688d5103aeb138605450f3085d4d3357592de88b7aa36c4cdb3336e10e7824d99937415b51336a1cdc0b5113d82355943571535344d8d13670ad450f634c ++
      wordBlock 18 2 0x4c1d93276⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h4 : BetaIrreducible4Modes.m2574.check models[3]! input4=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input5 : Chunk := ⟨344,
      wordBlock 18 60 0x2f6953236cc2d53c352d694eb034ed0732a8d6d50e9023ac2ceb1b4d8d93b614f591595b5b0b730adccc0334a9cdac73b61d456f52b0d82b76485da40b691a2e68b3085ceaa7534cd5544b7a2368ccdb0336e50e7024d8b937414dd8558335b5116d4ccdaa73702cdd075153d4d53608d39634e78a3ae3159435654d5d54d8d13670ad450f634c ++
      wordBlock 18 1 0x1682b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h5 : BetaIrreducible4Modes.m2574.check models[3]! input5=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input6 : Chunk := ⟨345,
      wordBlock 18 60 0x2d694eb033b408ed8d5a52f3561ce4ab614bd9ca8b5ad2e408bda2396b4eba44c9193b614f59156565606d68405b5933300cdc4b3751ce40b3b61d446f5300d4cc35749d640f611bd8c03691adad30b9a22eeb13046d4d335551d840cb62e2dc08b7a236c0cdb1336ccce59d4d9193761571116c445b5333761d4d53670239e28eb8c575535103 ++
      wordBlock 18 6 0x2c697692a2f69530764c9d8eb2b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h6 : BetaIrreducible4Modes.m2574.check models[3]! input6=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input7 : Chunk := ⟨346,
      wordBlock 18 60 0x4c9d93c352c098b4253ac0d3b41cd587672a2d6b4d616396b4e9023ac2d32664f0953d6455859595b5ad316c2dcd5073771ce40b3b61d5c4b648dda46b6b4cdad70bbac39655386055d673085d4d30b626368ccdb0336c4cdb9439675362e4dd055973575116d445b5316d5cd8234e70a3ae7157715650f5173d4d135771d8d13670ad450f6085 ++
      wordBlock 18 2 0xda4a93076⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h7 : BetaIrreducible4Modes.m2574.check models[3]! input7=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input8 : Chunk := ⟨347,
      wordBlock 18 60 0x4f0d4b5a53b614ed8d55919694bcc2975b54d852ce5ad3a60932464ed853c254f591595b5a56f3280cd2a73751cddc73b61d456f5364d520760add8d936b5c2e688bbac4c119386055d673085ceaa7534cd5544b7822de88da3336e10db9439e08eb844d999366e565cd5c445b0756c445b5333681d454f535439614e58d39e295953d45cf6085 ++
      wordBlock 18 5 0x130764c9d96b4bdad2cd61e⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h8 : BetaIrreducible4Modes.m2574.check models[3]! input8=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input9 : Chunk := ⟨348,
      wordBlock 18 60 0xd6ac7672a2d614d616396b4e99a3a82d306e4c91936364f191524455859581b56101601d589116c2d5b19330adcca0332a0cd2a736b1cea87511bd4a0352b0d52075689d5c4b6689d9c4b691a2e688bbac3544130464e1833085d8a20b7822de88da3336c4cdb8436e50e59d39e093666560cd5c445b0356c1d5b110e40d39615581339e6b6085 ++
      wordBlock 18 11 0x3692a4c8db30b5daa24d61e4f0d4b5a53b61556465a02f30a5⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h9 : BetaIrreducible4Modes.m2574.check models[3]! input9=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input10 : Chunk := ⟨349,
      wordBlock 18 60 0x3b409680b2d0b4b90235c48e5003a408ea0b3a86d302e4c91932664ed853c254f59152445595958505656d601d5891168585ad716c2d5b59330adccc033364cd2a73689ced87515bd4c035330d640f60add856f63643544130465658f3aa9d5d6761032d898b70236c0cdb1336ccce7024d91937615711336a9cdd84e40d55dc55c54d4dd35103 ++
      wordBlock 18 13 0x1682bcd5c4d9124c9db30b5ce44b6489da44b6b644f0d4b0262d094eb03⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h10 : BetaIrreducible4Modes.m2574.check models[3]! input10=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input11 : Chunk := ⟨0,
      wordBlock 18 53 0xc6c94764a2b64258992c0d9284c94a82ae7129185183947715204e1226870561cea889822b61909c0c51046181296388a20a425290d4a51829674ca33458b9480b520ad49738487a12ee8b0764cca254a0961626e70ca0b4616127714a16242b0933a89510258789bac32cad27594a1812c3590a224cf2⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h11 : BetaIrreducible4Modes.m1116.check models[3]! input11=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input12 : Chunk := ⟨1,
      wordBlock 18 60 0x252a095002ad84aba431400c5ad318d919104656d284051dc5484052141495b8489a128084b1a1dac889822a238ad66427090a024a1b29878c51046181265e4a58e1a6c29074a425290d4a530314c0c7aa32ccd166e520cd4868521c212a884b5a2c1d90aa24a33459591850461611c54471b128584b09622a08b2949510258789bac4a1812c35 ++
      wordBlock 18 9 0x94a0909424ad151bc4962625ea8c78232c4d2d5c⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h12 : BetaIrreducible4Modes.m1116.check models[3]! input12=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input13 : Chunk := ⟨3,
      wordBlock 18 60 0x4b034950025e48a40d29634aba431220c4a8458d9184046441195349bc527494a1012c2d4b59146f252101485084b1a1cd2873aa1d94889c222e68b2b62da5909c09595268acc5104a58e1a2b88a224ae9932d4962e26e50a53029694c53032ccd2761520ce122e84bba4a3331e291656461411c5488ac242b025440ca2b4b0d62cb590a224a2b ++
      wordBlock 18 7 0xab4c2ad90ab8c51d461ce28764a2d64⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h13 : BetaIrreducible4Modes.m1116.check models[3]! input13=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input14 : Chunk := ⟨7,
      wordBlock 18 60 0x2ad64aba431220c500316b4c71232c6d19104656d267649d2528404a4612da5519d947495210149435256e12c684bda1b5c872b61cd2876b2226088bda2cad90a024b4b932b4a6993144118604b1d14d3288a20a518294c0a5a5314c1166e475714868521c1494b84a6212a884b5a229832c2d1656471522ca5254409bac49d65286090a224cf2 ++
      wordBlock 18 12 0x2528129089094097aa292752d5c524ce126e92bc494a825400a6f1⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h14 : BetaIrreducible4Modes.m1116.check models[3]! input14=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input15 : Chunk := ⟨8,
      wordBlock 18 60 0x51d461ce2876492c0d4b5724af125400979229634a6f12ad64aba43122116d64646119534656d29184b591463651d2549435254d495b84bda1c2d8734a1cea88b9a4cd2256549a2b29a654c3588a2242ce932d4962e26e50a51829694ca335202d482b520ce122e84a6212a884b5a2c9d31420c78a32c2e2ae190ac127594b0d62cb590a224a2b ++
      wordBlock 18 4 0x8768897a24a420ab8c⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h15 : BetaIrreducible4Modes.m1116.check models[3]! input15=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input16 : Chunk := ⟨10,
      wordBlock 18 55 0x129084764a1d922589a4a132ae70c488464411d944a4614daa87056226088a022b61909c24280256549b2b31441186088a224c35258b8a425290d4a51829674ca33458b94833521c1494b8485a121e848ba22988b0764a33254a09b9c31420c52831c29185849dc528584b094951032cad165e49d65286090a224a2b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h16 : BetaIrreducible4Modes.m1116.check models[3]! input16=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input17 : Chunk := ⟨14,
      wordBlock 18 58 0x4599990666a22290664765129184b59147715204d902e66649aa646ae71c173706b5c99272669ca0b72a26a19db00cec4c946181265e530d6acb5b1441162e4b075480b66e51a870721c1c888722a1c9aaa7172a460a91c2a4f1a9462c47045859185849dc52c2564179a0b5686769528b04aec528b34a927594a1812c3566eb29510⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h17 : BetaIrreducible4Modes.m1116.check models[3]! input17=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input18 : Chunk := ⟨15,
      wordBlock 18 60 0x6409946f15244e9daa45999ca3351dc5485068075aa5c705cdc1ad721429d12a8076aca5ab696c440b344acdaa534c9986066281a18572aa6c103b1142c5104b0754868661a1a1a56a1c1c870726aa90d6a9162a4f1a94c2c470b14c11656461411858471511c6c4b095905e641b99a5c6aa86906ea7152c1334587927594a1812c3566eb1a8a0⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h18 : BetaIrreducible4Modes.m1116.check models[3]! input18=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input19 : Chunk := ⟨16,
      wordBlock 18 60 0x458d9195b4a4612da5518d947495256d984066d71a1ad6a101aba4700cdc06e706b5c98272c2dcb4ba446e9440a71929daca83daaca5ab696c02bb00cec0f6b046ec4c9b14011860530d59046662829046ab2d5162e5202d482b520cd9868662a1c888722c2a518b3329906e68275a8986aa6690eea51a2c468b142127594a1812c35669b1a8a0 ++
      wordBlock 18 10 0xa768aa00d476a946f1a903516664b5729460b12c2c4f1⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h19 : BetaIrreducible4Modes.m1116.check models[3]! input19=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input20 : Chunk := ⟨17,
      wordBlock 18 60 0x66689182b4b035a08d68635a888a8696a5a5499d92d6451cc94749530b5902e641d9984066e91a076682b5a8406aa25aba472649cb4ba54029ceaa744ac033b1222c4c9b13a51c7464119ca2bab2d6c103b1142c510458b927614a1c1480b520ad4833662a19a5468695a8b0721c1c888a9386a4f1459599850a43bac1334b0d69450b33cacd32 ++
      wordBlock 18 8 0x498baa18d4764947516ae32a0eea9236a58d⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h20 : BetaIrreducible4Modes.m1116.check models[3]! input20=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input21 : Chunk := ⟨18,
      wordBlock 18 60 0x6a221267649d2528404a4612c2d51c29474952141902e66101ab596ae71c07672101c85072649c99a72a25cb4ba40ba9d2aa76b2a076a8676a500a9422c440498794d3264119ca2ba431aac74b040ec450b1441162e4a1c12c1d520ad487066951c870a5462a470a93c6a518b11c1161647151985068675a898b04cd9baca51429510b33cacd32 ++
      wordBlock 18 8 0x6ad312d4c4764946f168119c143666a9a08d⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h21 : BetaIrreducible4Modes.m1116.check models[3]! input21=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input22 : Chunk := ⟨19,
      wordBlock 18 60 0x51d4599a2b1345162653629906664655a18d6a221c833a439a9460b340acd1a51d254771641d9999266e91a0356a971aa896ad85c033705cdcb0b72d2e9cd2a9422c033b046ec500b3349265e4b5d14c35682169c74b040d2c1d520cd9b9472221c98aa435a9458a5462a470b11c11d544a1612c2566161a8986aa66905eb1421161e4a1812c35 ++
      wordBlock 18 3 0x117924764946c9⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h22 : BetaIrreducible4Modes.m1116.check models[3]! input22=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input23 : Chunk := ⟨20,
      wordBlock 18 60 0x4599ac11349d252c2d4b695474951e294813536a9902e66201a1ad6a101ab616ae71c06e72649c99a72d2e901ea734a9d2aa7652a19da9102a4c9ab296ada5b00aec11bb3349186049879904666181a085728adcaa9b14412c1d661a19b9468295c868a5462a460a9462ccca458591d54641b9a19d6aa86906ea71b2c4684587928606a2829510 ++
      wordBlock 18 8 0x72c4d46c951d45981b7206dc913ab6b6c4d1⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h23 : BetaIrreducible4Modes.m1116.check models[3]! input23=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input24 : Chunk := ⟨21,
      wordBlock 18 59 0x12dad51bc69daaab6b516664b57129184b695474952141a076686b5aba4706b5c85072a25cb4ba744aa508ab192ada5b046eccd2534c990466618198a0a431aac74b040ec450b1441166e4a1c1487066951c9aaa435aa4f1a9462c470b34291850471511c6c641b9989868275a8986aa86906eb04cec468b142127594a1819bac6a282ccf2⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h24 : BetaIrreducible4Modes.m1116.check models[3]! input24=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input25 : Chunk := ⟨22,
      wordBlock 18 60 0x458d916d64646119534656d1d64498d929184b591463651d2549535256d4c2d640b99880666499b5c66e91aa896ad65ab616ae91c03372649ca8972c2dcb4ba43da94a8a54029cd2a73aa9d94a83daa4c9a9422c02bb00cec0eeb046eccd268215ca2bab2d6c103458b9480b520cd98a868695a8b072221c8b0a435a9518a9462c50849d652c35 ++
      wordBlock 18 19 0x2a18d4764947516ae329ce266689c143b13452c0d4b5714d8a64655a18d6a22290e6a8696a5a5b12c2c4f1⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h25 : BetaIrreducible4Modes.m1116.check models[3]! input25=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input26 : Chunk := ⟨23,
      wordBlock 18 60 0x72cce90e6a8696a5a54b0b52d6451d254850640b99840681d9a1ad6a461ab616ae71aba4706b5c84072141c99a72d2e9500a74aa9daca8676a4c9a9402c4c9b1401261e4a58d4d3264119ca2ba411aac74b040ec510458b927614a1c12c1d520ad487066951a1a57262aa470a93c6a518b11c11616a7152c133b34a9161e66eb29450a5442ccf2 ++
      wordBlock 18 9 0x12d4ca8636ad8d4764946f151d45ab8c66689a18d⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h26 : BetaIrreducible4Modes.m1116.check models[3]! input26=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input27 : Chunk := ⟨24,
      wordBlock 18 58 0x7284ec0134599990666a2229066a5181474951dc54813640b999926ad85ab9c706b5c99272669ca8972d2e9d2aa76b2a076a9422ac64b00aec033b34491860499794c3568215ca2bb1441162e49d852c1d520ad9b94721c1c888a91c2a518b042ec470b34291616461612c2564179a19d6a262905eb14a2cd2a4a1812c3566eb29510⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h27 : BetaIrreducible4Modes.m1116.check models[3]! input27=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input28 : Chunk := ⟨25,
      wordBlock 18 56 0x51b254751ab6b6c4d145999a18d728ce90e6a518146ca51d25477166649aa5c700cdc1ad72d2e9cd2a8076a05eab296ada5b00cec06eb1102cdaa46181265e530d598a072aa69046459b92c1d521a1494b661a19b946a1c1c87072629c9aaa435aa458a91c2c470475512c2564179906e6aa85161e4a1812c3566eb1a8a0⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h28 : BetaIrreducible4Modes.m1116.check models[3]! input28=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input29 : Chunk := ⟨26,
      wordBlock 18 58 0x4599a9460b044ec4f1476512da55204d9ba4686b5ab9c701b9c1ad72101c98272649c99a72a269d2aa83daa19dab696c033b03dac11bb1222c4c9b34494c3564119986068615caa9ab2d6c5104b075480b520ad4833661a19b9468295a8b072222a460a9462ccca458591c6c641b9a19da43ba9468b34a9161e4a1812c356a2829510⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h29 : BetaIrreducible4Modes.m1116.check models[3]! input29=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

theorem span2574 : BetaIrreducible4Modes.m2574.Ranked models[3]! BetaPrefixes.p331 125 136 :=
  ((((ModeRow.Ranked.leaf (j:=125) (ids:=BetaPrefixes.p331) input0 (by decide +kernel) h0).append (ModeRow.Ranked.leaf (j:=126) (ids:=BetaPrefixes.p331) input1 (by decide +kernel) h1)).append ((ModeRow.Ranked.leaf (j:=127) (ids:=BetaPrefixes.p331) input2 (by decide +kernel) h2).append ((ModeRow.Ranked.leaf (j:=128) (ids:=BetaPrefixes.p331) input3 (by decide +kernel) h3).append (ModeRow.Ranked.leaf (j:=129) (ids:=BetaPrefixes.p331) input4 (by decide +kernel) h4)))).append (((ModeRow.Ranked.leaf (j:=130) (ids:=BetaPrefixes.p331) input5 (by decide +kernel) h5).append ((ModeRow.Ranked.leaf (j:=131) (ids:=BetaPrefixes.p331) input6 (by decide +kernel) h6).append (ModeRow.Ranked.leaf (j:=132) (ids:=BetaPrefixes.p331) input7 (by decide +kernel) h7))).append ((ModeRow.Ranked.leaf (j:=133) (ids:=BetaPrefixes.p331) input8 (by decide +kernel) h8).append ((ModeRow.Ranked.leaf (j:=134) (ids:=BetaPrefixes.p331) input9 (by decide +kernel) h9).append (ModeRow.Ranked.leaf (j:=135) (ids:=BetaPrefixes.p331) input10 (by decide +kernel) h10)))))

theorem span1116 : BetaIrreducible4Modes.m1116.Ranked models[3]! BetaPrefixes.p331 0 19 :=
  (((((ModeRow.Ranked.leaf (j:=0) (ids:=BetaPrefixes.p331) input11 (by decide +kernel) h11).append (ModeRow.Ranked.leaf (j:=1) (ids:=BetaPrefixes.p331) input12 (by decide +kernel) h12)).append ((ModeRow.Ranked.leaf (j:=2) (ids:=BetaPrefixes.p331) input13 (by decide +kernel) h13).append (ModeRow.Ranked.leaf (j:=3) (ids:=BetaPrefixes.p331) input14 (by decide +kernel) h14))).append (((ModeRow.Ranked.leaf (j:=4) (ids:=BetaPrefixes.p331) input15 (by decide +kernel) h15).append (ModeRow.Ranked.leaf (j:=5) (ids:=BetaPrefixes.p331) input16 (by decide +kernel) h16)).append ((ModeRow.Ranked.leaf (j:=6) (ids:=BetaPrefixes.p331) input17 (by decide +kernel) h17).append ((ModeRow.Ranked.leaf (j:=7) (ids:=BetaPrefixes.p331) input18 (by decide +kernel) h18).append (ModeRow.Ranked.leaf (j:=8) (ids:=BetaPrefixes.p331) input19 (by decide +kernel) h19))))).append ((((ModeRow.Ranked.leaf (j:=9) (ids:=BetaPrefixes.p331) input20 (by decide +kernel) h20).append (ModeRow.Ranked.leaf (j:=10) (ids:=BetaPrefixes.p331) input21 (by decide +kernel) h21)).append ((ModeRow.Ranked.leaf (j:=11) (ids:=BetaPrefixes.p331) input22 (by decide +kernel) h22).append ((ModeRow.Ranked.leaf (j:=12) (ids:=BetaPrefixes.p331) input23 (by decide +kernel) h23).append (ModeRow.Ranked.leaf (j:=13) (ids:=BetaPrefixes.p331) input24 (by decide +kernel) h24)))).append (((ModeRow.Ranked.leaf (j:=14) (ids:=BetaPrefixes.p331) input25 (by decide +kernel) h25).append (ModeRow.Ranked.leaf (j:=15) (ids:=BetaPrefixes.p331) input26 (by decide +kernel) h26)).append ((ModeRow.Ranked.leaf (j:=16) (ids:=BetaPrefixes.p331) input27 (by decide +kernel) h27).append ((ModeRow.Ranked.leaf (j:=17) (ids:=BetaPrefixes.p331) input28 (by decide +kernel) h28).append (ModeRow.Ranked.leaf (j:=18) (ids:=BetaPrefixes.p331) input29 (by decide +kernel) h29))))))


end Seven.GateBits.BetaIrreducible4Rows5
