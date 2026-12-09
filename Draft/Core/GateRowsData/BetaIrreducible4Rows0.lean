module

public import Draft.Core.GateRowsData.Suffix21212
public import Draft.Core.GateRowsData.Suffix32111
public import Draft.Core.GateRankedSpan
public import Draft.Core.GateRowsData.BetaIrreducible4Modes
public import Draft.Core.GateRowsData.BetaPrefixLists

@[expose] public section

/-! # Scalar-representative centre-word blocks -/

namespace Seven.GateBits.BetaIrreducible4Rows0

def input0 : Chunk := ⟨0,
      wordBlock 18 60 0x4a58d2ca586c6e233090b3a4c352546096d626d709b9429074a43529694ab592ad84c48831b28c6f2328cccb4b458b916d6464411d5c476511dac49bc546ca51bc9482b520cd48705252e121e848ba12a884b5a1dac889822af18ad662b618b0762da5936a89450259789a6c49a6528a04b2d6430892cae4d3225440ca2b4587928608b0d64288 ++
      wordBlock 18 55 0x96ee32dcd16ee4b6762d9d92dcc979a4b5d24ae929674aae131324c6c9466491d925202d497384bba1d5488d922b6425160966e2999928b04b2754c8d86c4e432892ccc97922ae90c52831e2926764a1612d6451d261cd290ac24ac9932b4a4f12abc547aa526aa135c84e521d5c256549656268acc46846261261e⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h0 : BetaIrreducible4Modes.m1602.check models[3]! input0=true := by
  apply ModeRow.check_shared (columns := Suffix21212.fits)
  all_goals decide +kernel

def input1 : Chunk := ⟨1,
      wordBlock 18 60 0x4b2954cad643b99a6c6ab85c0f672aa5cac9a51429d54a856eac74ab592c173b1526cd32458b916d6464411d94476b127614a1c129184b69546f25252d4daa6407998a866441991866d71a01d680d5a9186ad85c888726aa901ea435a9d94a76b2a035b00aec488b332926994b2d54888522a1aaf172329ca2bab0d6c14b4587927594a1829510 ++
      wordBlock 18 47 0x1a9306644daa746ad929d92a94c1cae949a8528b0532359a2b70339cb2ba5656cc3549dc52d64642b5985066649a09d682d5aa64702b5c1ada417a906ea446e9cd2a846ec076b04cec468b1326c508b14a1c14b7252ea1a5a9076a5a5459791898472b526b14a58d2c74⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h1 : BetaIrreducible4Modes.m1602.check models[3]! input1=true := by
  apply ModeRow.check_shared (columns := Suffix21212.fits)
  all_goals decide +kernel

def input2 : Chunk := ⟨3,
      wordBlock 18 60 0x108da1a2b86c6e23308b2d64aa9930d6915ba51429d54ab1d2ad64b152412d604d7013ac052a01910064602260093c42559096944488112a048ca123c8494b8487a12a884b5a1b5c876b222608ad862da5909c24b4b9332a902ea435a94a8a93c6ada5b1222cccab36aa430892cae4d320907424350a180428884c42ac35b052e2c35928ae9510 ++
      wordBlock 18 48 0xab676cd8a061401858089da2276a764aa066a8676c0adb1234121686c4e1d1aa858c19920a56c45ad88a8222b08a86e2a998ab862ca592b264c2d932b6905ea41ba911ba71b2a076a846ec0f6b04cec468b1326ccea10aa04470121c2135c84e52a1a5ab07415950a06c2963⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h2 : BetaIrreducible4Modes.m1602.check models[3]! input2=true := by
  apply ModeRow.check_shared (columns := Suffix21212.fits)
  all_goals decide +kernel

def input3 : Chunk := ⟨7,
      wordBlock 18 60 0x683d9aae172b26915bab592c173b1526cd32c5e4b219dc8e932699d06b5902e66441991866d719b9468075a918700cdc888722a1cb4ba407a902ea52a29d94a9182a470a9462ada5b00cec488b332b12a8c4c431318c5b5b201dc898326f1c9d874033d09c190d672329c8f2728aea559a9586ac35b052f1394c4eb3161ec86959bacb33cb2759 ++
      wordBlock 18 30 0x6ad929d92d1b259a2b7033acc35c4657261e66141a0b56aa65c0ada417a906ea71b2a0f6b04cec508c456f209dc8a83412bd04cf4732728ceac1dc4b5b162e643b99a6c⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h3 : BetaIrreducible4Modes.m1602.check models[3]! input3=true := by
  apply ModeRow.check_shared (columns := Suffix21212.fits)
  all_goals decide +kernel

def input4 : Chunk := ⟨8,
      wordBlock 18 60 0x4b58135c04e5014a8064401918089c024f10958425a50a46042701122044a81232848f21252c49aa8487a122e84aa212d6876b222608abc62b598b0762da5909c24b4b9332b101ec40bb12a8c4c431318c5b5b201dc89832318c9bc72761d052f42a890c224b2b934c8121e048b8241d090d42860120ae1318c4e5321a58b0d64288933cb2759 ++
      wordBlock 18 35 0x14508746a2c74c46561cad92b2710adc456f209dc82d740add04af4133d05cf42b0d1cc84470121c21b94c4358142d0a06e1a2b8744a2cb592aa64b0b930d711adc5c6b1792c86772699d06b7478a⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h4 : BetaIrreducible4Modes.m1602.check models[3]! input4=true := by
  apply ModeRow.check_shared (columns := Suffix21212.fits)
  all_goals decide +kernel

def input5 : Chunk := ⟨10,
      wordBlock 18 60 0x252a0951825b589b9429074a51829694a6f12ad64ab6131220c6ca31bc8ca3332d2d162e45b591910475711d9449bc52918520ad4833521c1494bc40bb1310c4d73201dc80d72260c89c32318c9d874033d052f4270d0aa346cad1bc89450259789a6c4a2812cb529180a470462a14cf2c4e5313acc587b21a5254409bac328ad161e4a1832759 ++
      wordBlock 18 34 0x251631195d0b38aba44b0952d64c456f209dc8d9340add05cf4330d1d24aaf15232b10d6256549656268ac9a5c29878a67632cad18984987926b14b2954689530d54cadc5e4b219dd06b7478a⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h5 : BetaIrreducible4Modes.m1602.check models[3]! input5=true := by
  apply ModeRow.check_shared (columns := Suffix21212.fits)
  all_goals decide +kernel

def input6 : Chunk := ⟨14,
      wordBlock 18 60 0x4e18138804f2b55d748eba6628898c026b1b2d2a4b62e2dc08b7a22dea8bb61368ccdb0336c4cdb9439074e48d3ad31362e4d91937614f68958335644d5c4459b29691a5b0756c445b572322e8c99a3a818f68a5274968ce5a8196bc65d949b0766c859b328b6462eaa4d4d136910ea444da0536a955a05671a5b2163d0296c0e5c7498d326d02 ++
      wordBlock 18 30 0x3ad6d56f68f6b4b5ad39400e58539634e78a3ae71575155dc559435654d5d545a56e32c68cb9a3ae18f3aa52f698a00da814dc0939aa94e526c4435100d510359d8e79a⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h6 : BetaIrreducible4Modes.m1602.check models[3]! input6=true := by
  apply ModeRow.check_shared (columns := Suffix21212.fits)
  all_goals decide +kernel

def input7 : Chunk := ⟨15,
      wordBlock 18 60 0xb5506dd54b840ee15bb952536664dd8556d15640d5913571115d9459b2969025a4696c1d5b1116d4c6c0b9b0666e6a9ba817640dd91376a05e01d78235e91a7a911eb4cac0bab481af68ad033b444edd94b9216eccabb469b0c66e38ad143b5546dd744da0536a94e68956815b2156c8d76b45e8caad586ed4c571d1baa9ac11ad103b5346dc74 ++
      wordBlock 18 37 0x1591276951e98aaf6b538a85a222e14b4f0b556365604d681b5a56db1ad7a669ea5c7aa25eb9cac1babd2ab43dad1334dea96cca760cee08db907556b159a2568806c3b9b8606eb85d0f678615e8c2b45ced510⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h7 : BetaIrreducible4Modes.m1602.check models[3]! input7=true := by
  apply ModeRow.check_shared (columns := Suffix21212.fits)
  all_goals decide +kernel

def input8 : Chunk := ⟨17,
      wordBlock 18 60 0x9744a628898c026b1bac31ad046b45ced510b7552e103b856c32660d2a435610e6a85244149d053941520454f11640c591318d70648d1a32869021a46a322e8c99a3a818f68a5274968ce5af19ad326b5c9b2166ccaac0bab066ad2a6bdaab40ced4f1b7652e01db9216ec44bb32aed1ab450ed551160cc641d96c4e5c74bb532ed5c0e68a3aa9 ++
      wordBlock 18 40 0x152c4649d9b2766d0aac216e14b0d30435410d6b453741654c65851a56c699a8eb863c2d94a0252f69a86e6a89ac1bad0f6b7152e11bb9102e50094e525b94bb07432260d0b438e21604c638c19034681b8cc023ae98f4aa5300⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h8 : BetaIrreducible4Modes.m1602.check models[3]! input8=true := by
  apply ModeRow.check_shared (columns := Suffix21212.fits)
  all_goals decide +kernel

def input9 : Chunk := ⟨21,
      wordBlock 18 60 0xd4e136103d86776288d8e11b02e6e6a9bb61740cdd91376a05db9478075e08d7a409e91a7ad32b066ad206b4a9af40abda2af6aad033b53c6dc44b9236ec44bb32aed02bb46b3246cc99b3681cdaa73702cdd875113d49d356d1d8d7366ca6e389bae9b5546dd74d9e69dad17a32ab561bb532ed5ccde8b53946eaa5e085ac11adc74d440f671a ++
      wordBlock 18 22 0xaf0b75310d58d9d833b9077322e6c215b0ee6e181b8c274119d0f67a30ab541b411ad173b5442d541b840ee15bcc21731ad⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h9 : BetaIrreducible4Modes.m1602.check models[3]! input9=true := by
  apply ModeRow.check_shared (columns := Suffix21212.fits)
  all_goals decide +kernel

def input10 : Chunk := ⟨22,
      wordBlock 18 60 0xd867432660d20434a90d58439aa149d05394153c459031644c624418d7064851a328691a8c8ba32468ea063b618f68a5244968ce5ad196bc65d949ad726c1d9b2166c8d9b32b302ecc91b36a9cdc0b3761d40cf5113d49135274d5a0756d1d5bc7601dd82376185d9e68583396c0e5b13971d26d029b46b3046cde8b37aad4e50634c8eaa75103 ++
      wordBlock 18 20 0x949c0595319614658d1a56c69821a66a3c2d9a86f609d98d7336660d0b438e219034681b8eba73085cc6b75143⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h10 : BetaIrreducible4Modes.m1602.check models[3]! input10=true := by
  apply ModeRow.check_shared (columns := Suffix21212.fits)
  all_goals decide +kernel

def input11 : Chunk := ⟨24,
      wordBlock 18 60 0xd86776288d8e10b4a92d8b8b7022dea8bb6135204da3336c0cdb1336e50e41d39234e6ca39c08eb4c4d8b936464d99937614f6893daa55b4556f1560cd59035644d5c445a4696c1d5b1116d4c5b573302ecda073702cdd875033d444f5274d8237635cd9b2b6185d8e30b6662eaa4d4d136910da744da0536a94e689671a5b2173046d4e50e71a ++
      wordBlock 18 24 0x2d18331a5cceb0b42d2d6b5695bcc2b75133d4dd3611bd856cd4f14e6a968ca5b32b30663a97138604e2013cad575d331add450f6103⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h11 : BetaIrreducible4Modes.m1602.check models[3]! input11=true := by
  apply ModeRow.check_shared (columns := Suffix21212.fits)
  all_goals decide +kernel

def input12 : Chunk := ⟨0,
      wordBlock 18 54 0x28035401384098c00b3202d10164485916668809624258b2364a13240b8a9182ae70c033440b9201d509c1460e852a21cea880762ac9900ae403391b28c510461822288258b89b9429094a43529460ca33458b92c1d5202d482b525ce12ee8abc64a3325859185888ac242b025440961e32cad28604b0d64288⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h12 : BetaIrreducible4Modes.m2574.check models[3]! input12=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input13 : Chunk := ⟨1,
      wordBlock 18 60 0x5094214a0913c49daa324cccb13449ba241d25400a5852a88caba444179106e480754173509c1477152101485084a8212c6852a21cad8734a201d880d6228088bda403390a024a1b314424aa929074a43529694c53031ea8cb33461a127614b07612d68b07642a8928cd1656461411c54471b128584b09622a08aa862ca525440961e26eb12860 ++
      wordBlock 18 2 0x913449026⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h13 : BetaIrreducible4Modes.m2574.check models[3]! input13=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input14 : Chunk := ⟨3,
      wordBlock 18 60 0x51d461ce289234a1a532c4d122e8b234902e29634aba4300acc133440b91676461011d6449d252d645183947495210212c684b9a14a8872b61cd2873aa20b588b9a26f18ab26402b900ce4488268acc510471d12963868ae2288258b89b94290d4a5a532ccd2761520ad48335252e12a8928ccc73231e2916564614222b090ac09510328ae2cb5 ++
      wordBlock 18 5 0x99a248d31200d2ae312364⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h14 : BetaIrreducible4Modes.m2574.check models[3]! input14=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input15 : Chunk := ⟨7,
      wordBlock 18 60 0x32c4d126e459992d5c892762c8d92bc4a5852a460aba4304cd106e4656d2260499d92840519d9474952141494384b1a1cd28827622f68b2b642809122244a892a264cad25c68c5104618222888aaa4951829460a53029694cb33459b918684a1c148705252e129884aa212d688a60c50831c28c73232c2d18504715222a08b294951026eb12759 ++
      wordBlock 18 8 0x2a4214250852809daa4ad7246f125ea8c933⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h15 : BetaIrreducible4Modes.m2574.check models[3]! input15=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input16 : Chunk := ⟨8,
      wordBlock 18 60 0x51d461ce250838a1a5320cd122e44d512c0d4b57210d6892762c8d240b8950029420a9182ae90c0334654d195b46d7120354b0b5463651d2549435254e1280852a216d68734a1cea88276402b900ce448893348971a268ad296388a209518258b8a43529460a5a5328cd162e520ce12a884b5a2c9d31420c78a88ac22ae190ac0ca2b8b2d64288 ++
      wordBlock 18 8 0x2668897a24803610e626648ab8c48d912b5c⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h16 : BetaIrreducible4Modes.m2574.check models[3]! input16=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

theorem span1602 : BetaIrreducible4Modes.m1602.Ranked models[3]! BetaPrefixes.p33 0 12 :=
  ((((ModeRow.Ranked.leaf (j:=0) (ids:=BetaPrefixes.p33) input0 (by decide +kernel) h0).append ((ModeRow.Ranked.leaf (j:=1) (ids:=BetaPrefixes.p33) input1 (by decide +kernel) h1).append (ModeRow.Ranked.leaf (j:=2) (ids:=BetaPrefixes.p33) input2 (by decide +kernel) h2))).append ((ModeRow.Ranked.leaf (j:=3) (ids:=BetaPrefixes.p33) input3 (by decide +kernel) h3).append ((ModeRow.Ranked.leaf (j:=4) (ids:=BetaPrefixes.p33) input4 (by decide +kernel) h4).append (ModeRow.Ranked.leaf (j:=5) (ids:=BetaPrefixes.p33) input5 (by decide +kernel) h5)))).append (((ModeRow.Ranked.leaf (j:=6) (ids:=BetaPrefixes.p33) input6 (by decide +kernel) h6).append ((ModeRow.Ranked.leaf (j:=7) (ids:=BetaPrefixes.p33) input7 (by decide +kernel) h7).append (ModeRow.Ranked.leaf (j:=8) (ids:=BetaPrefixes.p33) input8 (by decide +kernel) h8))).append ((ModeRow.Ranked.leaf (j:=9) (ids:=BetaPrefixes.p33) input9 (by decide +kernel) h9).append ((ModeRow.Ranked.leaf (j:=10) (ids:=BetaPrefixes.p33) input10 (by decide +kernel) h10).append (ModeRow.Ranked.leaf (j:=11) (ids:=BetaPrefixes.p33) input11 (by decide +kernel) h11)))))

theorem span2574 : BetaIrreducible4Modes.m2574.Ranked models[3]! BetaPrefixes.p331 0 5 :=
  (((ModeRow.Ranked.leaf (j:=0) (ids:=BetaPrefixes.p331) input12 (by decide +kernel) h12).append (ModeRow.Ranked.leaf (j:=1) (ids:=BetaPrefixes.p331) input13 (by decide +kernel) h13)).append ((ModeRow.Ranked.leaf (j:=2) (ids:=BetaPrefixes.p331) input14 (by decide +kernel) h14).append ((ModeRow.Ranked.leaf (j:=3) (ids:=BetaPrefixes.p331) input15 (by decide +kernel) h15).append (ModeRow.Ranked.leaf (j:=4) (ids:=BetaPrefixes.p331) input16 (by decide +kernel) h16))))


end Seven.GateBits.BetaIrreducible4Rows0
