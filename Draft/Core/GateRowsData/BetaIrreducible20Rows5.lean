module

public import Draft.Core.GateRowsData.Suffix311111
public import Draft.Core.GateRankedSpan
public import Draft.Core.GateRowsData.BetaIrreducible20Modes
public import Draft.Core.GateRowsData.BetaPrefixLists

@[expose] public section

/-! # Scalar-representative centre-word blocks -/

namespace Seven.GateBits.BetaIrreducible20Rows5

def input0 : Chunk := ⟨17,
      wordBlock 18 60 0x518c5463651b2946f251d25477252109902e641d9909e661019850666499b5c66e719ba467651a035681d9a2606a161a9186a865ab596ad85ab996ae91c27072101c84272649ca89a40ba905ea42ba912ea51a294e8a54029528a5b5a9daca8076a076a847aa270a9102a4cda9402a918b09c2c440b11a2cd12b34aacdaa51d29aba1a447ac4c8 ++
      wordBlock 18 54 0x4ab314791465491c6a475892ce551b2546f1524419266651a1ab646ae71ada472141c91072569c99a72d25cb89a718aa05ea9236a508b1226c4adb1bc6c70ab1c4ac8d0b240ac91045859167645b59171646441191846d711c2d473511d64476b120354898126f149d2528404a4612a194ad652c254b5914270⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h0 : BetaIrreducible20Modes.m3250.check models[3]! input0=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input1 : Chunk := ⟨18,
      wordBlock 18 60 0x509c1460a51d25481b531a94daa641799076646ad91ad6614198806656199926664da01d68475a19d6a101a8586a561aaa16ad65ab616b695c033709c1c8407264dcb4b72e2e905ea41ba90eea510294a8a53a29528a5c5aa01da81daa260a9322a505ab696c033b02aec0f6b09c2c2f0b1102c488b19c91958519c94c2a72a2e911ea8476c4c8 ++
      wordBlock 18 48 0x4a82d1c22470952a2369636c71145bd918124686d1c1549bd92a1b5264d4a0b64999946869221a5ad716b5c85072149c913a718aa05ea9222a4a9a9436c903b244d167645b5917164606d1910465411c2a470b5226048d8126764a10128584a4612b594b0952c2d4b6954033⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h1 : BetaIrreducible20Modes.m3250.check models[3]! input1=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input2 : Chunk := ⟨19,
      wordBlock 18 60 0x500cd463651b2946f25206d495b52d2d4daa64079902e642ad94a8662619958666499a1c669919ba4681cda8806a261a9186a561aa896ad85ab996ae91c033701d9c4a87210dc8807220dc99272d2e906ea446e94a8a54029528a64629ceca81cea076a846ea4c9aa462ac64b00cec06bb01dac0abb12a2c508b1b2accea470b1aba1701cec073 ++
      wordBlock 18 60 0x473a92ce451e46c711449991cd2476a92264489d126c94a86d2a1c4a98d46c951bc548135214d49535282d4a1b64999985369221ab9c6b691c8537244dc99a72e269266a520296d2a73aa9daaa9202a481a9222a508ab392c0b3b0cc2c913b3649161645959167645d59181b464411a1c476512360498d926764a06d29184ad652c644b591402b ++
      wordBlock 18 1 0x122e4⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h2 : BetaIrreducible20Modes.m3250.check models[3]! input2=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input3 : Chunk := ⟨20,
      wordBlock 18 60 0x656a198406614198986664d9a6466d719b9c66e91a01d68275a19d6a161a9986ad65ab616ae91ada5700adc033709c1c488712a1c5a87264dcb8ba446e94a8a56a29c54a72b29ceca744aa01da80d6a05da846ea135a89c2a440a9116a505b00cec075b046ec12bb04cec270b11a2c488b1326c5a8b34a92c65518c9474a530a99990681d6a11d ++
      wordBlock 18 53 0x12ce4a9036a58d460491a5c473491d6248d912a1b4ad7146c951bc549135282d4c6d6498193a0676a9aa8c72141c91372569cb49a498296d2a5c4a9ceaa9236a50db1416c6f1b244d1850470a91c64471b11cd4475911d94489c126f14a06d28584ad852c2d4b591403351b2946f251d25481b5210190ad⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h3 : BetaIrreducible20Modes.m3250.check models[3]! input3=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input4 : Chunk := ⟨21,
      wordBlock 18 60 0x66e91a0b568675a1ad6a101a9186a661aa646aa25aaa16ad65ab616ae91ada5701d5c0b3706b5c27071221c4a872109c88372641cb4ba417a906ea43ba9440a51a294a8a54029528a5b5a9716a64429d94a8176a0f6a847aa440a9322a500a9406a918ab696c075b01dac0abb03dac270b11a2c488b334919584b195467266641a075a447ac4c8 ++
      wordBlock 18 52 0x49b394711b1c45126645bd91a5c471891c6a49bd92c6d50bc147716499993a066d6daa8c72141c91372a6dcb5ba718aa48da9422c8d0b244d167645b591716464411950471511c64471b11d9448d8126764a4612b59509c146ca51bc948405256d4b4b641b994a8656a19850665619a6466a719b9c⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h4 : BetaIrreducible20Modes.m3250.check models[3]! input4=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input5 : Chunk := ⟨22,
      wordBlock 18 60 0x518c546ca51bc9477252d2d4c2d536a9901e652a19898664419958666499b5c66e919d9468075a03568275a9186a561aa196ac65ab616ae65aba4702cdc99272d2e901ea42ba90eea446e94a8a54029528a5b5a9918a734a9ceca7652a01da846ea4cda9406c0abb03dac11bb04aec133b1222c4a8b1326c4cdb14a2ccd2498c5aba172a2ea0f5 ++
      wordBlock 18 60 0x4ab319226473a9412b51e45a940b1306c631b1c4516f6475891daa4b39546c951bc549035244d495369235ab646ae71ada4705cdc91372609c99a72e269480a73aaa481a9216a48da9422ac25ab296ada4b0cc2c48db13a6c6f1b244d102e45859163645b591910464611950470b51cd4476b1203548d8126f14a4612a194ad652b614b0952d64⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h5 : BetaIrreducible20Modes.m3250.check models[3]! input5=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input6 : Chunk := ⟨23,
      wordBlock 18 60 0x4b5914033509c146ca51d25481b521014c6a6417990766610198506646199926664d9b5c68075a03568475a8586a461ab596ad85aba46b695c033709c1c8427264dcb8ba41ba9076a510294e8a54029528a5c5a9d12a76b2a01da81daa11ba89c2a440a9322a505b04aec133b06aec270b0bc2c440b1422c672518c94c2a6ae86911ea8476c4c8 ++
      wordBlock 18 48 0x4ab312a234b3911812465491a1b475891daa48d912a1b51b2546f15244d49935282d9266651a1ab9c716b5c8507244dc95a72c2dcb4972e6e9c62a817aa276a9436c8d0b240d167645b5917164606d191046d711c2a470b51cd4475912260499d926f149d2529184ad652c25⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h6 : BetaIrreducible20Modes.m3250.check models[3]! input6=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input7 : Chunk := ⟨24,
      wordBlock 18 60 0x4b0952c64500cd460a519d9474951d39481a5210d4daa64079902e6457994a866261995866649999368075a0736a261a9586a991ab596ad85aba36b695c0337210dc9927264dcb4b72e2e902ea417a906ea446e94a8a54029528a70b29c54a71929d12a8076a035a81cea135a9416ada5b01dac0abb046ec508470b14c2a701cdca8ba8476c073 ++
      wordBlock 18 51 0x12a0c4708a9792a9036a58db1c451266476a92a1b4a8712a635204d48535264d4a0b649999a9b66d91a2a069221a5ad6a871ab647214dc91372609cb9ba499a9c2aa764a9daaa9206a488a9436c330b1c49161645959167645d59181b464411a1c470a91c6c475912636499d9281b4a4612b59⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h7 : BetaIrreducible20Modes.m3250.check models[3]! input7=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

theorem span3250 : BetaIrreducible20Modes.m3250.Ranked models[3]! BetaPrefixes.p331 9 17 :=
  ((((ModeRow.Ranked.leaf (j:=9) (ids:=BetaPrefixes.p331) input0 (by decide +kernel) h0).append (ModeRow.Ranked.leaf (j:=10) (ids:=BetaPrefixes.p331) input1 (by decide +kernel) h1)).append ((ModeRow.Ranked.leaf (j:=11) (ids:=BetaPrefixes.p331) input2 (by decide +kernel) h2).append (ModeRow.Ranked.leaf (j:=12) (ids:=BetaPrefixes.p331) input3 (by decide +kernel) h3))).append (((ModeRow.Ranked.leaf (j:=13) (ids:=BetaPrefixes.p331) input4 (by decide +kernel) h4).append (ModeRow.Ranked.leaf (j:=14) (ids:=BetaPrefixes.p331) input5 (by decide +kernel) h5)).append ((ModeRow.Ranked.leaf (j:=15) (ids:=BetaPrefixes.p331) input6 (by decide +kernel) h6).append (ModeRow.Ranked.leaf (j:=16) (ids:=BetaPrefixes.p331) input7 (by decide +kernel) h7))))


end Seven.GateBits.BetaIrreducible20Rows5
