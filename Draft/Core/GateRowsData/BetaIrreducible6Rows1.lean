module

public import Draft.Core.GateRowsData.Suffix211111
public import Draft.Core.GateRankedSpan
public import Draft.Core.GateRowsData.BetaIrreducible6Modes
public import Draft.Core.GateRowsData.BetaPrefixLists

@[expose] public section

/-! # Scalar-representative centre-word blocks -/

namespace Seven.GateBits.BetaIrreducible6Rows1

def input0 : Chunk := ⟨1,
      wordBlock 18 60 0x498d927494a07528404a46129594b0b52c604b5852d64500cd4270518d9467051b2946f251d25484052d2d4c2b530b5902e641d994a8661019992669919b5c68075a07668981a8806a981aa646aa25ab596ae91c033706a9c27071221c84072d2e901ea40ba911ba510294a8a5b5a9c64a734a9d10a8076a11baa462ac64ab696c033b03cac488 ++
      wordBlock 18 60 0x474491daa4899126744a9812a6451b2546f1524414cd26498195ac6656d9995669819a6666d6da440696b5aa666aa21c440716b5c9037244dc95b72d269266a5b4a9710a9216a488a9226a48da99c2a676ab2b6c0adb03c6c276b1226c48db12a6c503b19c2c676b1c4ac910b32b6cd10b344d16d64606d181e4644119184656d1c64475912635 ++
      wordBlock 18 6 0x69532a68852b25c549470ad1cd2⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h0 : BetaIrreducible6Modes.m3243.check models[3]! input0=true := by
  apply ModeRow.check_shared (columns := Suffix211111.fits)
  all_goals decide +kernel

def input1 : Chunk := ⟨3,
      wordBlock 18 60 0x89c022f608d9023a408e9424c90952425ad0a4602da5109c042f61152445ad1256c499212d2e102e84a0212f685b5a1a1b86d721ca8876521dac888da226088a0226f18aa262da5908ce427090a024488912a24a8892a264aca92d2e4c2ba407a902ea446e94a8a64429918a71929cd2a744a9daca8076a035a9326a918ab182ac64b00cec076 ++
      wordBlock 18 58 0x6e8ac8d1903c4126605e4819950ab242ba41240049031244049131246c4ac912b2a20ad883da23648aa222b638ad922ba48b1922d64902b640f292b3a4b5ba499a96d2a70b69c60a744ea074a9216a488a9236a670aa102ac2dab692c0f1b1226c6f1b2102c8d2b244ecc2db3442cd1304e9014a8056b016d6064401992076502260⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h1 : BetaIrreducible6Modes.m3243.check models[3]! input1=true := by
  apply ModeRow.check_shared (columns := Suffix211111.fits)
  all_goals decide +kernel

def input2 : Chunk := ⟨7,
      wordBlock 18 60 0x66d719d94681d9a2606a101a8806a981aa646aa25ab616ae91ada5700adc033701d9c27071221c992736aa902ea446e9500a5b5a9910a71929cd2a74429d12a8076a11ba8982a270a9326a6f1aa462c033b03cac0f6b09c2c488b1326c6cab334b101ec42b7115bc4a031364c52a316d6c6d73201dc8567215bc8d934033d02b74688d1d274b4b ++
      wordBlock 18 60 0x669999daa68565a15b6a075aa886b181ada47244dc95b736b691aca46b6942ea56b69712a7182a489a9236a5ada9bdac5adb1bc6c903b2442c913b3442cd13c499b1636c644b195bc6c6f1b5bc899b2285c8bdb2488c98d72676c9a23268dc9bdb2b64d03cb42f6d0c0b4303d240f4913d246f4a88d2c6f4b49640b990ad646b191ad652a19992 ++
      wordBlock 18 10 0x67181a15ca46aac710caa2340f16498192666656d9a60⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h2 : BetaIrreducible6Modes.m3243.check models[3]! input2=true := by
  apply ModeRow.check_shared (columns := Suffix211111.fits)
  all_goals decide +kernel

def input3 : Chunk := ⟨8,
      wordBlock 18 60 0x93242549096b426f10a4602da5109c044c91152445ad11b2848d21256c4b4b840ba128084bda14a885b5a1a1b8687a1b5c870b6201d880d6223688982228088bda26f18a86e2da5900ce427090a02448891b2a4a8892a264ac992d2e4c2b932b7101ec40bb111bc4d9314a8c5b5b1712c6443201dc82b72300c8d932749ca4634033d12234689 ++
      wordBlock 18 57 0x4d101344e13a286e8813a2074401792076a81dad094002da410c0044ce114004d928499a1daa8aa222ba48b1922d64900d6423591a271260c499b1912c88d72488c92372500c98d72688c9a372959cac634233d08db4902d240f4910d244b4913d256c12f604e9014a806358191006460195b066481b5c0765022f608d9023a4⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h3 : BetaIrreducible6Modes.m3243.check models[3]! input3=true := by
  apply ModeRow.check_shared (columns := Suffix211111.fits)
  all_goals decide +kernel

def input4 : Chunk := ⟨10,
      wordBlock 18 60 0x26e909dac28074a035296b4a63629bc4a9182a86cab1b2ae90ada5300acc48831400c5ad318d8c71231e48cb4b440b916d646101195b470b5201d480d52260489c1267649bc527494a10129184a5652c644b6954033509c14636519c147495256f101ec40bb10adc446f1280c4d9314a8c5c431b5cc846f2260ca4634488d12a34689d1c4b4749 ++
      wordBlock 18 58 0x272a1274c276a8a68931224c68831a24c9103244cca8932b24cc2b336b5126045e491794463491992476a9226648d91423351bc547925264b1260c499b16d2c644b215cc92072488c9227248dc94032676c9a23268dd03cb40f6d0c0f44add19c34676d1a374710d240f4a88d2a24942e252a096d625c489792264409a1b268789b1b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h4 : BetaIrreducible6Modes.m3243.check models[3]! input4=true := by
  apply ModeRow.check_shared (columns := Suffix211111.fits)
  all_goals decide +kernel

def input5 : Chunk := ⟨14,
      wordBlock 18 60 0x2f6a8d03335204d500358d8d6d135e48d9133686cdb1b36e90e01d39234e500396b4e6ca39e48e9023ac68eba44c99936364dd2538404e4093b614f0b53d644f6895033549115274558d957495606d584057651624459b29674c5a409695b5b0b56d648c8da32668d2063c2d8f34a5033948da52449686e5ac99765262449a86e6b4c9b0b66cd2 ++
      wordBlock 18 60 0x2d214b6f12dbd8b9922ea24d01b35b58d81b36a24db5c396b0e81d3ab28eb4b4c0d930764c8d939124f695515b55d31584659c4969005a40d69185a5656daa8c3da32858dbc63a668f3463da59406e52409491a52709532656d696d725c64980b660ad98902642d99326668d9ad2e6c642d204b4a92d6b4b6362dc48b7922e408bb612ee88bda2 ++
      wordBlock 18 13 0xb88536079323558c0e5446990ace42b3a21553035607a32358d118b480⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h5 : BetaIrreducible6Modes.m3243.check models[3]! input5=true := by
  apply ModeRow.check_shared (columns := Suffix211111.fits)
  all_goals decide +kernel

def input6 : Chunk := ⟨15,
      wordBlock 18 60 0x4e4093c2d4f1913d614f6895033549d15674559d956d155d2558405644d5d945891166ca59d25681d5a409691a5ad316c2d5b591b02e6c999b8466e205b9926e999bb616ee89bba4740cdd48176101d99276a25dd9478075e0ad79216b02eac1dab0f6ad2a6b4c9ae40abda2b446ed244b5102d444b5206d6d1b644edd94b846ee48db9b2ae902 ++
      wordBlock 18 60 0x4db5936f14e9993cd2559c156d65686d5a6456d715cd25a86d6a645ad2d6cd25b6a9b4466d215b5ad6f695d44075111d81b76119da1b76d2ddb4c76d6ddb5c7856de5ad7a40de95b7a655eb497ad2deba27b695edaaac2b6b2f6ad216b676adbc6b712af696d246b511ad674b5b5ad712b82b6e302b9222e503b96b6e903bb0b6edad4c9193636⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h6 : BetaIrreducible6Modes.m3243.check models[3]! input6=true := by
  apply ModeRow.check_shared (columns := Suffix211111.fits)
  all_goals decide +kernel

theorem span3243 : BetaIrreducible6Modes.m3243.Ranked models[3]! BetaPrefixes.p33 1 8 :=
  (((ModeRow.Ranked.leaf (j:=1) (ids:=BetaPrefixes.p33) input0 (by decide +kernel) h0).append ((ModeRow.Ranked.leaf (j:=2) (ids:=BetaPrefixes.p33) input1 (by decide +kernel) h1).append (ModeRow.Ranked.leaf (j:=3) (ids:=BetaPrefixes.p33) input2 (by decide +kernel) h2))).append (((ModeRow.Ranked.leaf (j:=4) (ids:=BetaPrefixes.p33) input3 (by decide +kernel) h3).append (ModeRow.Ranked.leaf (j:=5) (ids:=BetaPrefixes.p33) input4 (by decide +kernel) h4)).append ((ModeRow.Ranked.leaf (j:=6) (ids:=BetaPrefixes.p33) input5 (by decide +kernel) h5).append (ModeRow.Ranked.leaf (j:=7) (ids:=BetaPrefixes.p33) input6 (by decide +kernel) h6))))


end Seven.GateBits.BetaIrreducible6Rows1
