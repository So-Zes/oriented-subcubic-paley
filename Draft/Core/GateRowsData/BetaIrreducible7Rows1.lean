module

public import Draft.Core.GateRowsData.Suffix211111
public import Draft.Core.GateRankedSpan
public import Draft.Core.GateRowsData.BetaIrreducible7Modes
public import Draft.Core.GateRowsData.BetaPrefixLists

@[expose] public section

/-! # Scalar-representative centre-word blocks -/

namespace Seven.GateBits.BetaIrreducible7Rows1

def input0 : Chunk := ⟨17,
      wordBlock 18 60 0xcbd833a20ce9035490d58435ad0e64839aa0ed8453941552456d115bc458d11656c5d9418e90654c196b466ca1a32869921ad306b5c8c0ba322e8ca0232f68d2a63a818f2a63cad8f34a503395b465a1b96a065ac99807662859921666ca9a86e6ac99ab2a6c859b236b066ac91ab500ae40ad074b446ed6d1b640edc44b744ee4c9b9b2ae902 ++
      wordBlock 18 49 0x2622b8c0d435a50dbc436f60dd8458d616d705b9416e90654b1ad2e30f68ca1634858db4636f18dbda3ace8f216501b94b5a56d295b5a56f2982b6668dac35ab4f1ad99ab6ceadb46b6f1ae44abc60af346d0d6b491ad446b51c2d674b5b5ae0cab940ee518b9c0ae900ba40ee918⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h0 : BetaIrreducible7Modes.m2541.check models[3]! input0=true := by
  apply ModeRow.check_shared (columns := Suffix211111.fits)
  all_goals decide +kernel

def input1 : Chunk := ⟨21,
      wordBlock 18 60 0x741d9d24476205d992769d1da8976e51dd9478235e48579235e8807a215e9927ae92b246ac99ab446ad326b500af44ad074b444ed11bb49d2d444b5326d503b644edc44b7346e11ab846ee244b9326e6caba40ae91abb192eccabb40aed1acc2b73300ccd933481cd2a73712cdd873902ced875113d4c035364d640f5913d82b76302d8d936485 ++
      wordBlock 18 51 0x1d446b8c0f38856c695b8856f695d24675111d8467a6a9edaa7b6b6b0ceac3cab4f1adb5ab6f1adbdad0d6b511ad6d6b5bdae503cca1732a8cd2175159d4c4f535cd6c4f5b4cd6d73614bd85336303d9a236903dad2f6b5b6c199b0766c6b5b2666d205b4a96e119b8816e649ba666ea05bdaa⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h1 : BetaIrreducible7Modes.m2541.check models[3]! input1=true := by
  apply ModeRow.check_shared (columns := Suffix211111.fits)
  all_goals decide +kernel

def input2 : Chunk := ⟨22,
      wordBlock 18 60 0x14e5053a4153c456f116344595b166485d9418e9065491953065ad1a32869921ad306b5c8c0ba322e8ca0232f68d2a63a818eb263ca98f2b63cd2940ce528095b465a1b968ce5ad197346628098a16648599b2a6a1b9ab2a6c8d9b2b73364cd20734a9cdaa73712cdd873902d456f5300d4c0f5481d5a075749d82b7611ad8c0b648dd9c0b674c ++
      wordBlock 18 57 0x2541ed5570555c8c0d650d69706c33a50dbd858d616d6c5b5c16e505ba41952c69aa1ad2c6da21b6aa30f68d2a236f18dbda3ace8ebc63c8594b5a548095b5a56f299b4a6a88cc5873285cd2173500d452f535cd540f5710d5d335b13d6d335b5cd852f6303d9a176900dad2c32f60ce8835490d58435ad0e6a83b610f68852f6⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h2 : BetaIrreducible7Modes.m2541.check models[3]! input2=true := by
  apply ModeRow.check_shared (columns := Suffix211111.fits)
  all_goals decide +kernel

def input3 : Chunk := ⟨24,
      wordBlock 18 60 0x2f688bdaa35e48d7943640cd913368ccdb1336c6cdba437650e41d396b4e7023a468eb1a3ae91302e4c99936464d9d938404e1193b614f5855033549115274559d95749560cd58405656d5c4458075674959d3168405ad316c1d5b0b56d4ccc2a73300ccc0b3364cd2073681cdd873b61d444f5481d5a07608dd82b76285d8c0b635cd9217668d ++
      wordBlock 18 59 0xb8353607938352c694b4353407930354e919682b5b52f3885ce2a75112d5530b0362c6a8b5a52f694d9923940ceb023ac0cedaa4e999515b549195646561195b4c57571602d5a52d69595ad256b4bcc5873285ce2073912cea075549d5c435b13d6d275b4cd6d73614bd8533654cd9a236903dad2cb02e2d400b6362dea8b9022ee88bba4⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h3 : BetaIrreducible7Modes.m2541.check models[3]! input3=true := by
  apply ModeRow.check_shared (columns := Suffix211111.fits)
  all_goals decide +kernel

def input4 : Chunk := ⟨0,
      wordBlock 18 60 0x2ae90c42b310b4c488312a0c500316b4c63631bc8c7aa328cccb4b45b59181b46079184046441195b470b51d64476512635499c127494a07528704a461295b4b0b52c604b1912da5519c1467651bc947495206d482b52101494b530ad4daa8487a122e84b5a12f68686e1b5c872a21cad8734a1dac888da22608ad662c1d8b696423392a264b4b ++
      wordBlock 18 54 0x2953148d184e8897aa25eb0a48831324c68931bc4cb13466491c60474411d12476a928354b5652d5c51b2546f15240949105244e126084d721d92876aa23648a9822a648aa222b5c8ad92422b908d64af192bca4c88936489518256b4962e25b58971226c609ba429074a43529400a5a5296b4a6352ac60ab1b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h4 : BetaIrreducible7Modes.m1083.check models[3]! input4=true := by
  apply ModeRow.check_shared (columns := Suffix211111.fits)
  all_goals decide +kernel

def input5 : Chunk := ⟨1,
      wordBlock 18 60 0x4a10128704a461295b4b0752c2d4b1812d614b591467051b2946f251d25481b520cd48405252d495b530ad4c2d64079902e641d990ad646b19840666499a6466e51a01d681d9a0ad68695a1ad6a1c1aa606a991aa896ad65aba4700adc033721c1c88072221c99272a25cb4ba446e9440a71929d10a744aa01da81daa11ba9462ac64ab696c033 ++
      wordBlock 18 51 0x117aaa81911712463491c6047649266051b2546f151e4949106419991aa664499a606aa21ab5c7052dca70a419a9460a56b29cada76aaa41da9206a485a9236a4a9a9696c0f1b044ec489b1236c4adb16b6ccadb340acd10458b916d646079184046441195b475711dac498d5263649bc52749⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h5 : BetaIrreducible7Modes.m1083.check models[3]! input5=true := by
  apply ModeRow.check_shared (columns := Suffix211111.fits)
  all_goals decide +kernel

def input6 : Chunk := ⟨3,
      wordBlock 18 60 0x8d9023a5095242561096b42918109c042f2112204549116b448ca1256c4992848ba123684a0212a884b5a1a1e86d721ca88734a1d94888d622608aa262ac98b0762da5908ce427090a024a1b928ce4a8992b264aca92d2e4c2b930b64cada40ba911ba51029d10a744a9daca8076a076a83c6a0f6a846ea460ab182ada5b00aec0f2b11c2cd12 ++
      wordBlock 18 60 0xb034413a210c424cd1a519accd1049801266092342880111c04903124404913849821ad68a9822a648aa222b5c8ad922ba48b2362d6492bc64af293222902da419a9c44a71829daaa8696a41da9216a488a9236ada4b03c6c113b1236c4a9b12b6c4ceb3442cd1304b5812f604e5013ac052a015ad06358191006460195b066482260089c022f6⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h6 : BetaIrreducible7Modes.m1083.check models[3]! input6=true := by
  apply ModeRow.check_shared (columns := Suffix211111.fits)
  all_goals decide +kernel

def input7 : Chunk := ⟨7,
      wordBlock 18 60 0x686b5a8406a1c1aa606aa25ab596ad85aba4700adc033701d9c1aa706b5c87072201c88872649ca8972d2e901ea40ba911ba51029518a734a9d10a744a9d94a76b2a01da80d6a076a83daa460a9326a518ab192ada5b00aec033b046ec470b1326cd12c446f115cc4aa31310c4d9316d6c5c4b201dc846f2364d00cf42a8d1a2346cad1c4b4749 ++
      wordBlock 18 44 0x669819a666aa21ab5c728cdcb49a71829daaab076ada4ab6b6c42bb30b6cd02b3442cd13b36b7122ec48db1244c499312f6c58bb16d2c5bdb2235c899322f6c98d72636c99db2688c9a374303d0c434676d1bc74710640b991ad662a1999266d71a01d⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h7 : BetaIrreducible7Modes.m1083.check models[3]! input7=true := by
  apply ModeRow.check_shared (columns := Suffix211111.fits)
  all_goals decide +kernel

theorem span2541 : BetaIrreducible7Modes.m2541.Ranked models[3]! BetaPrefixes.p33 8 12 :=
  (((ModeRow.Ranked.leaf (j:=8) (ids:=BetaPrefixes.p33) input0 (by decide +kernel) h0).append (ModeRow.Ranked.leaf (j:=9) (ids:=BetaPrefixes.p33) input1 (by decide +kernel) h1)).append ((ModeRow.Ranked.leaf (j:=10) (ids:=BetaPrefixes.p33) input2 (by decide +kernel) h2).append (ModeRow.Ranked.leaf (j:=11) (ids:=BetaPrefixes.p33) input3 (by decide +kernel) h3)))

theorem span1083 : BetaIrreducible7Modes.m1083.Ranked models[3]! BetaPrefixes.p33 0 4 :=
  (((ModeRow.Ranked.leaf (j:=0) (ids:=BetaPrefixes.p33) input4 (by decide +kernel) h4).append (ModeRow.Ranked.leaf (j:=1) (ids:=BetaPrefixes.p33) input5 (by decide +kernel) h5)).append ((ModeRow.Ranked.leaf (j:=2) (ids:=BetaPrefixes.p33) input6 (by decide +kernel) h6).append (ModeRow.Ranked.leaf (j:=3) (ids:=BetaPrefixes.p33) input7 (by decide +kernel) h7)))


end Seven.GateBits.BetaIrreducible7Rows1
