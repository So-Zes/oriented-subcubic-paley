module

public import Draft.Core.GateRowsData.Suffix311111
public import Draft.Core.GateRankedSpan
public import Draft.Core.GateRowsData.BetaIrreducible9Modes
public import Draft.Core.GateRowsData.BetaPrefixLists

@[expose] public section

/-! # Scalar-representative centre-word blocks -/

namespace Seven.GateBits.BetaIrreducible9Rows5

def input0 : Chunk := ⟨16,
      wordBlock 18 60 0x518d546365206d4b4b530b54c6864079902e652a195ac661419858669819a98672a19d9468675a3a56a101a8586aa21aa996ac61ab596ad85ada5702a5c27072d2e905ea43ba9446a51b294a8a53ba9500a54a296d6a64629c60a7652a01da80d6a076a9102a500ab696c076b03c6c270b1222c4a8b1326c4ceb140ec508b34412c606a981ca88 ++
      wordBlock 18 50 0x695319b6369636c8d1498352a1b51b2548135254d4c5053441944666a819b5b696b5c0b1710adc468716b5c8507244dcb5ba595aa05ea9226a48da9422c48db12b6ccad440b9167645b59191046461195b471411c60471911c6847441226049bc527494a4612b614b0952c2d4b6954270⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h0 : BetaIrreducible9Modes.m3252.check models[3]! input0=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input1 : Chunk := ⟨17,
      wordBlock 18 60 0x51b2946f251d254840536a9902e660799846661599858662019992669919b5c66e719ba468075a076682d5a19d68981a2706a101a8586a201a8986a461ab596ad85aba4702b5c27072101c99272a26905ea41ba90eea50ba9446a5b5a9710a64629c54a734aa01da80d6a076a99c2c0f1b09c2c2f2b1326c670b334accea498d526704b5854670 ++
      wordBlock 18 58 0x448991cea535451d92476a9260d4b38546c951c41477152441926666e89a48d696b5ab9c6b691c0b1716b5c85072441cb4972e6a9266a52b6a19da9216a489a9236a4ada96b6ada4b0c02c48db12a6c4adb1c22c710b1c4ac910b3346cce9440b9161645b591710464611b5c471511c6c48981281e4a4612b594b1912d64518d54636⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h1 : BetaIrreducible9Modes.m3252.check models[3]! input1=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input2 : Chunk := ⟨18,
      wordBlock 18 60 0x51b2946f25256d4b4b646a994a8661199856662019992666559a60680d5a19d686b5a2706a075a8406a161a8816a265a99d6aa21aaa06aa85ab186ad65ab616b695c033709c1c84072649cb4ba446e9440a52a29500a54a296d6a734a9d13a8076a11ba9402ada5b00cec11ab09c2c440b1222c4c9b14aec670b344d2670519c14c2b6a981ca88 ++
      wordBlock 18 43 0x11226466491a604764929005240949135282d4c1366d6dc8507244dc98272669cb5ba46aa9266a4bda9d95a9206a488a9226a508a99daa730b02b6c710b1c4916164595916d646359195b470b52260498d926764a4612a604b0952c2d4b6954033⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h2 : BetaIrreducible9Modes.m3252.check models[3]! input2=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input3 : Chunk := ⟨19,
      wordBlock 18 60 0x52101495b640b994a8661019850661619a1e669919a6666a619b5c66e719ba4681d9a8816a261a8996a961aa666aa21aa896ac61ab596ad85aba4700adc033701d9c4a872101cb4ba417a906ea43ba911ba46b29440a52a29500a54a29c54a734a9d12a7652a074a81daa0f6a846ea440a9326c033b04cec440b1222c4c9b140ec508b14a12959 ++
      wordBlock 18 60 0x46b991a26a86711a66473491d92476a922644a8792a664b38546c951bc547325254d4a0b66e899d926a879ab9c6b691c173711a1c8507244dcb5b72e6a9266a50ae96d2a8172a05ea9222a489a9422ada4b0ccec712b244eccd1440b91910468791b5c471511c64471b11d94499d126f14a10129184a9812d64500ad4033508cd46ca51bc94749 ++
      wordBlock 18 1 0x2a78c⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h3 : BetaIrreducible9Modes.m3252.check models[3]! input3=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input4 : Chunk := ⟨20,
      wordBlock 18 60 0x4b5914033509c146ca51bc947495256d4c68646a994a8656b19992669719b5c66e719ba4672a19d9468075a0b568675a2706a075a89d6a675aa646aa85ab616ae91ada5700adc033709c1c992732a2911aa446e9440a5112946ca52a29500a71529c60a734aa035a846ea440a9402ada5b00cec133b09c2c468b1222cceab344d281d4b1814c2b ++
      wordBlock 18 48 0xa9036a58d464491cd24764946c951c2949135304d4c505354d924064981944066e699ba269235a98571101c9137256dc98272d2691aaa595296d2a5c4aa330a9236a508b12b6c6c9b1c2ac7124595116744656d1c2b470b51c60471911d10488d526f14a06d2b594b0952c2d⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h4 : BetaIrreducible9Modes.m3252.check models[3]! input4=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input5 : Chunk := ⟨21,
      wordBlock 18 60 0x4b59146ca51bc9481b52d2d4c2d652a195ac660799846661419856662019992669819ca867651a27068e95a8406a161a8986aa21aa996aa81aaa16ac61ab596b695c27072649cb4b732a29444a51a2946ca52a29500a54a295aca5b5a9918a7182a440a99c2a918ab696c270b1222c4a8b1326c503b14a2c670b344126704b18146706a981ca88 ++
      wordBlock 18 54 0x69531122652b259b636963692e6a9036a58db2345179248e952a1b4ac6148135254d4d1066a819b5b696b5c8507244dc99a72d6e96f6a88d6a48da9422a676a9cc2c48db12b6c710b1c4ac903b36b5163645b5918d646441195b470b51c60471911c68474411d644898126364a07928404a4612b594b0952c2d⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h5 : BetaIrreducible9Modes.m3252.check models[3]! input5=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input6 : Chunk := ⟨22,
      wordBlock 18 60 0x4b5914635518d946ca51bc9484052d2d4daa640b994a8661019850661619a6066a619b5c66e719ba467651a01d681d9a0b568675a8996aa21aaa16ac61ab596ad85aba4702a5c0ad72d2e905ea41ba90eea50ba9440a52a29500a54a296d6a64629c54a734a9d12a8076a440a9402c076b03c6c488b12a2c4c9b142ec528b33a926356a981ca88 ++
      wordBlock 18 51 0x11a6047649260d4a86d2ce151b2546f151dc548135244d49535282d4a1b66e899d92696b5ab9c6b691c0b1710adc468716b5c8507244dcb5b7364a9656a817aa489a9236a508ab692c4adb1c4ac732b244eccd1440b91616459d916d6464411918471511c6c480d5267649d2528404a4612a60⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h6 : BetaIrreducible9Modes.m3252.check models[3]! input6=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input7 : Chunk := ⟨23,
      wordBlock 18 60 0x51b2946f251d254840642b591aa660799846661599880664619992669919b5c66e719ba468275a0b568675a260689c1a81d6a101a8586a201a8986a461a99d6aa25aaa16ad65ab616ae91ada5700cdc0ad72101c99272a26911aa446e96d6a5c4298d6a71929d12a8076a11ba89c2a670ab696c12bb09c2c2f2b19c2cd13499c1281d519c14c2b ++
      wordBlock 18 56 0xa9e311226473aaa688476491daa49d312ce151bc549135250d4c135354d926666e89c8507244dc95b72d25cb9aa42b690eaa44ae9266a595a9ceaa76aaa09da99daa730b02b6c302b1a22c6c9b1c2ac710b1c4accd145859163645b5917104656d1b5c470ad1c2d471912260498d926764b0952c2d4b1912d64500cd4636⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h7 : BetaIrreducible9Modes.m3252.check models[3]! input7=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

theorem span3252 : BetaIrreducible9Modes.m3252.Ranked models[3]! BetaPrefixes.p331 8 16 :=
  ((((ModeRow.Ranked.leaf (j:=8) (ids:=BetaPrefixes.p331) input0 (by decide +kernel) h0).append (ModeRow.Ranked.leaf (j:=9) (ids:=BetaPrefixes.p331) input1 (by decide +kernel) h1)).append ((ModeRow.Ranked.leaf (j:=10) (ids:=BetaPrefixes.p331) input2 (by decide +kernel) h2).append (ModeRow.Ranked.leaf (j:=11) (ids:=BetaPrefixes.p331) input3 (by decide +kernel) h3))).append (((ModeRow.Ranked.leaf (j:=12) (ids:=BetaPrefixes.p331) input4 (by decide +kernel) h4).append (ModeRow.Ranked.leaf (j:=13) (ids:=BetaPrefixes.p331) input5 (by decide +kernel) h5)).append ((ModeRow.Ranked.leaf (j:=14) (ids:=BetaPrefixes.p331) input6 (by decide +kernel) h6).append (ModeRow.Ranked.leaf (j:=15) (ids:=BetaPrefixes.p331) input7 (by decide +kernel) h7))))


end Seven.GateBits.BetaIrreducible9Rows5
