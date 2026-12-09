module

public import Draft.Core.GateRowsData.Suffix311111
public import Draft.Core.GateRankedSpan
public import Draft.Core.GateRowsData.BetaIrreducible18Modes
public import Draft.Core.GateRowsData.BetaPrefixLists

@[expose] public section

/-! # Scalar-representative centre-word blocks -/

namespace Seven.GateBits.BetaIrreducible18Rows6

def input0 : Chunk := ⟨24,
      wordBlock 18 60 0x468711c1c470a91c64475912360499d92b594ad852c1d4b1912d64518a9467651d25482b520cd4843640b9915e652a199186656199926664da01d68695a9586a991aa896ac65ab616ae8dada5700cdc8737264dca7372d2e901ea40ba94a8a54629d12a81cea11ba9416a519a9476ac64ab696c0abb12211c2c4a5614c2a701cdca8ba8476c073 ++
      wordBlock 18 43 0x195605290e9646b0c42c711459991843470691d12476491daa499992a1b4a98d2a64529cd926664aa1a5a5696b5c948a419a9115a50b69712a76aaa264a8c02a318a9076a488a96b6a676ab076c113b09dac300b1c49102e458b916764606d1910⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h0 : BetaIrreducible18Modes.m3268.check models[3]! input0=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input1 : Chunk := ⟨25,
      wordBlock 18 60 0x509c146ca51bc94749520ad48335210d494a5252d495a52d2d4d4a64079902e642b5915e656a19840662a199a8668719b5c66e91a1a5686b5a26068e81a8706a201ab596ae91c076702b5c4a8716a1c840721cdc99072649c9aa729cdcb4ba40ba9440a8196a270a9116a460a9326a4f1b1222c4a8b16a2c6ca470b12c65701cea075ab196c073 ++
      wordBlock 18 60 0x72e469646a599aa666ab072c99044d9916d245d991792473491d62476492a1b4a98d2a644b0712d5c51b2546f1529cd4cd2649999390676a9a5a56a221a95b6aa31ab5c728ce9066a42b69266a51829676a5b4a9daaa82b6a1a5a9222c0adb1236c676b1b26c6f1440b9162e459d91840468711b5c473511d944898126f149d2528404a56d2d64 ++
      wordBlock 18 1 0x12af1⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h1 : BetaIrreducible18Modes.m3268.check models[3]! input1=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input2 : Chunk := ⟨26,
      wordBlock 18 60 0x509c1462a518c5481a520ad4840656a19840662019993666a19a64676b1a01d68695a1ad68981a8406a991aba36ae91c033701d5c270716a1c840721c1c993726adca89a407a902ea42ba911ba510294a8a56a296d6a744a9daca846ea440a91c2a4cda93c6a505ab696c075b03d6c270b1222c4a8b132526314b1954632530a99990a8476ac65 ++
      wordBlock 18 40 0x52e4ec68945e491a1b4764926c94a8c52a6451b254a336498193a066911a44569695aa7470ea1c470716b5c91272e4e9115a5c4a9daaa9236c4adb1b26c712b244d162e45b59181b466411c2a470b51d944a06d28404b0754033⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h2 : BetaIrreducible18Modes.m3268.check models[3]! input2=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input3 : Chunk := ⟨27,
      wordBlock 18 60 0x4898126764a8652c1d4b1912d64509c14631518d9482b520cd484352d2d4c2d64079915e664419918668719a6466d71a01d680d5a0736a1c1aa636a991aa89700adc842721c9ca7372a25cb4ba40ba90aea435a9518a5c5a9918a70b29c64a734aa01da81cea11ea8bc2a440a9182a4cda93d6a918ab192c0f5b0bc2cd12642b9c073a447ac073 ++
      wordBlock 18 48 0x65182c68944d991c62473491d124a8c52a6451b2548d0524414a7353349906664ab994406656da4606ad71c15b71101c470712b5c95ba42b69c62a8c62a48da99daaccdb02b6c489b12a6c6c9b1c4ac910b3409162e45b59171646341191046461195b468711c1c47191201d⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h3 : BetaIrreducible18Modes.m3268.check models[3]! input3=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input4 : Chunk := ⟨42,
      wordBlock 18 60 0x4bd81366056b416d606648199306d70236408d9824c90933425a5096b4295b0b69442f61132444cd116b4494b1256c4993136aa102e842ba121e84a1a12ae85b5a223488bda2a1c8a8c62da5900ae4033918ca4a8992b264b4ba407a902ea42ba9c2ca71929d12a8076a073a9336a4f5a9416a51dab192ad1db00aec076b1326cc2aa8476c073 ++
      wordBlock 18 54 0x6e8c4b939052ea873b20c8191a0646c19ab076482ac90abc42b6411b2446f112408491b12b26136484d9a16ae875921d92882b6236488d9a2b5c8ad8e2b648b33640ae903da42ae912a646ce91bda4af19364a9066a43569266a70aa9c44a76aaa48db033ac429b12a6c4f5b18cac6c9b210ec873b244c12d6⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h4 : BetaIrreducible18Modes.m3268.check models[3]! input4=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input5 : Chunk := ⟨43,
      wordBlock 18 60 0x968025a50a3c029180a56c45ad1232848d21252c4990126a04b4b84a0212ac84b5a14a885b5a1b5c870721cd287652223688e822a1b8a8722da5900ce42a8912a246f2928ce4b4b932b6901ea40ba94a8a54629716a63429c64a72b29cd2a744aa065a847aa465b00aec270056a0199010bc044c8116a222f090bc2911ea81d6ac65b01cec4c8 ++
      wordBlock 18 37 0x240ce9052eac1c054001ba40ad702ba412408491a84d9a13a0883da236488d9a2a648ad722b638ad922ba48b2362d64902b64b5ba9236a8f0b11d6c8c8b2342c8f2b2440136604ea016d60765022f60932024f0⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h5 : BetaIrreducible18Modes.m3268.check models[3]! input5=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input6 : Chunk := ⟨44,
      wordBlock 18 60 0x89c024cd0952025a509bc429180b694427010bd843a81132444cd116b4495b126404b4b842ba121e84a1a12ae84b5a14a885b5a1d948807620358898222f688d8226318aa262b59902ae4ac9932b6901ea40ba90aea43da9518a5b5a9c64a72b29cd5a7652a01da8196a11ba9336c075b09c2c470056a0199008e8045a8872b24a8ba81d6ac65 ++
      wordBlock 18 35 0x150006e902ba411b2449001240c49131246c4ac984982136084e821b5b8aa32408b902ba40f5903da46f1928c64af1a9236a840ab0b6c08bb1b26c6f1b2102c870b244ecccd04e4013a005b581918⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h6 : BetaIrreducible18Modes.m3268.check models[3]! input6=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input7 : Chunk := ⟨45,
      wordBlock 18 60 0x956425a90a3c029180ae8442701133444f011524474a1232048f012528495a1264a10ae8487a122e84a1a12ae84b5212d686d721cd28765220f5888da22608ab262b598b0762cad92a264ac9932b6901ea40ba90aea51029518a5b5a9716a63429910a734a9d12a76b2a01da847aa460a91c2a918b03d6c270b11c2c4cd8735242f0a7352a0f5 ++
      wordBlock 18 49 0x2af488336a8c804ab8150006e902ba41140046c9124684ac912d26136485aba1d92882b62b5c8ad922ba48b3362da4902b640f591bc64a31a76aaa0cda9236a8f0ab336ada4b0c02c6c9b2102c8c8b2342c8f2b2442cc4204b5813a405b58199206d702260089c023640933424f5⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h7 : BetaIrreducible18Modes.m3268.check models[3]! input7=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

theorem span3268 : BetaIrreducible18Modes.m3268.Ranked models[3]! BetaPrefixes.p331 16 24 :=
  ((((ModeRow.Ranked.leaf (j:=16) (ids:=BetaPrefixes.p331) input0 (by decide +kernel) h0).append (ModeRow.Ranked.leaf (j:=17) (ids:=BetaPrefixes.p331) input1 (by decide +kernel) h1)).append ((ModeRow.Ranked.leaf (j:=18) (ids:=BetaPrefixes.p331) input2 (by decide +kernel) h2).append (ModeRow.Ranked.leaf (j:=19) (ids:=BetaPrefixes.p331) input3 (by decide +kernel) h3))).append (((ModeRow.Ranked.leaf (j:=20) (ids:=BetaPrefixes.p331) input4 (by decide +kernel) h4).append (ModeRow.Ranked.leaf (j:=21) (ids:=BetaPrefixes.p331) input5 (by decide +kernel) h5)).append ((ModeRow.Ranked.leaf (j:=22) (ids:=BetaPrefixes.p331) input6 (by decide +kernel) h6).append (ModeRow.Ranked.leaf (j:=23) (ids:=BetaPrefixes.p331) input7 (by decide +kernel) h7))))


end Seven.GateBits.BetaIrreducible18Rows6
