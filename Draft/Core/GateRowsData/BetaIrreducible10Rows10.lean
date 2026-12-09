module

public import Draft.Core.GateRowsData.Suffix311111
public import Draft.Core.GateRankedSpan
public import Draft.Core.GateRowsData.BetaIrreducible10Modes
public import Draft.Core.GateRowsData.BetaPrefixLists

@[expose] public section

/-! # Scalar-representative centre-word blocks -/

namespace Seven.GateBits.BetaIrreducible10Rows10

def input0 : Chunk := ⟨14,
      wordBlock 18 60 0x45959195b468791b5c470ad1c2d499d9274949d8527714b0752c254b0b52d63500cd4233518d5467651d25481b520ad494b5256d4b4b641799076642b591aa666499995669799a6666e51a074681d9a09968275a0ad68675a8856a275aa646b695c0ada41b2906ea41da90d6a446a9446a53ba96d6a734aa11ba9326c12bb04cec4c9b344d281d ++
      wordBlock 18 53 0x12b4c51d4591a26ae32c313b1b4512664899123644a9912b5c5183947715254d4a335302d926668235a3a469225a48d69695a88d6ae71c489712a5c9827262a9066a44aa9264a519a9ceaa74aea05ca817aa066a8992a274a9386a676b042ec2f6b0c0ec333b11bac4e9b1b26c6f1b244ecd0345859162e⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h0 : BetaIrreducible10Modes.m2550.check models[3]! input0=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input1 : Chunk := ⟨15,
      wordBlock 18 60 0x499d9281e4a10128584b0752c254b0b52d64500cd4233521014b4b530b5905e64651919c652a195ac6617998a8666499a5c669999b94689c1a3a56a161aa646a999ada5709c1c488712a1c840a417a906ca41ba9076a435a90eea51129518a5b5a9918a71a29d28a846ea260b03dac12bb04cec270b0bcac508b14a2c670b344126704b1814670 ++
      wordBlock 18 50 0x5054d260e4ad3193a26ae3290e6a4b9aad08b0c4d2b5c4ad8d2b645052d4a0b5286d92a868671a1a469235a5a56a221ab9c70aa1c2b0712b5c850722c1c98aa4b5a9460a9422a676b044ec303b1c22c710b2442cd08458b91656460b91846461591b5c471411c60475512235489812636⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h1 : BetaIrreducible10Modes.m2550.check models[3]! input1=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input2 : Chunk := ⟨16,
      wordBlock 18 60 0x518d5463651d25481b520ad48335252d4b4b530b5905e641b990ad652a195ac6620198a8669819a98672a19d94681d9a09d682b5a0b168675a1a5689c1a8406a161a8816a265aa586aa21aa986aa85c488712a1c840729c2905ea41ba9076a435a9444a511a94eea546296d6a74a2a460a9bc6ad18b03c6c0f6b11a2c503b14aecd106a981ca88 ++
      wordBlock 18 39 0x1475168635a58d7163690e6b0c42c6d14887523645214149535286da08d69235a5a56a221c47072141cab0a419a9466a9422a6c9b146ec533b1b26cd0845859162e4595918504656d1c504718122354a9812b614b0752d64⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h2 : BetaIrreducible10Modes.m2550.check models[3]! input2=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input3 : Chunk := ⟨17,
      wordBlock 18 60 0x471b11d5c475912260489c126604a07928404ad652b614b5652d64509c1463551d2548406417990ad646b5985e6626198a8666499a5c66e71a09d682d5a19d68695a2706a161a8986a991aa896aa65aaa1709c1c87072201c8a8726a9ca8972e29cdaaa41da90d6a511a946ea53ba96d6a5c429cd2a99c2ace1b03c6c0f6b1326c6ca460794670 ++
      wordBlock 18 52 0x4ad31475169675ab8ca91b9126649d312b5c4ad91466852d25926666e89a08d69235a5a5696b5a8886a971ab9c70aa1c2b071225c4ad716b5c850722c1cb9aa419a92d6a4c029318a519a9ceaa74aac0c9b13a6c708b1c42c712b2442ccd1b3409102e45859162e45d511816460b91b5c471511c64⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h3 : BetaIrreducible10Modes.m2550.check models[3]! input3=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input4 : Chunk := ⟨18,
      wordBlock 18 60 0x52d2d4d4b646a994a86610198566617998806626198a8666499a9868275a0ad682d5a19d68695a2606a101a8586a1c1a8856a675aa586a9c1aa886aa25aa986aa65aaa1702b5c488712a1c87072649c9aa729c2911ba51029468a54629528a5b5a9710a734aa11ba89c2a4f1a9462c11ab04aec4c9b1402c503b1b2acd134a07546706a981ca88 ++
      wordBlock 18 43 0x1280d4b03593a268636a708b0c4112664698149535354d926668235a4886a235c85072669cab0a499a92d6a51829503a73aaa276a8c62c533b1c42cd1b45859162e460b91856470ad1c2d489c126764a9812b594b0952c2d500cd4270520cd494b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h4 : BetaIrreducible10Modes.m2550.check models[3]! input4=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input5 : Chunk := ⟨19,
      wordBlock 18 60 0x4b591402b500cd423351d25482b52101494b52d2d905e641b99194652a19850662019898662a19a6466a619b9466e71a074681d9a8706a205aa586a999aa886aa65aba471221c4a8721c1ca7072e29cdaaa417a906ea41da90eea446e9440a54629528a64629cd2a744aa11ba9102a4c9a93c6a518a9bc6c0f6b04cec470b1326c5284b585ca88 ++
      wordBlock 18 52 0x4ad314751681ba92eeb0c4d126649d312b5c5254d4a1b64999948066e499ba2676a9a19c68691a48869225a8886ae71c47072141cab0a419a9266a4bda9460a5b4a9712a73aaa264a9422c113b0c0ec333b1b26ccd1b33a5175446141195b468791c54475711d644a16128704a9812b614b1912d59⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h5 : BetaIrreducible10Modes.m2550.check models[3]! input5=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input6 : Chunk := ⟨20,
      wordBlock 18 60 0x4b5914033509c14749520ad48335252d495b531a14d4b642b591aa652a195ac666499995669719a6466e519b9c66e91a0b568675a1a5686b5a3a56a215a89d6a675aa646aa25aa996aa85ada5702b5c27071221c4a872649c9aa72a25cb8aa446a9440a51129500a54a29c64a71b29cd2a89c2a6f1b04aec133b1b2acd13b34a9281d4b181c1aa ++
      wordBlock 18 56 0x4ad3147516ae32c310b1b452b5c4ad9147715254d4b49531414d5b66e89a08d69235a5a56a235aa7470ac1c47072e49cb9aa434a90eaa444a9260a51629460a5b4a9712a644a9ceaa8c62a508ab162c113b0c02c6c9b1bc6ccd145d511b5c471411c54471811c68475912235489812270499d127494a0d52b594ad852c2d⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h6 : BetaIrreducible10Modes.m2550.check models[3]! input6=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input7 : Chunk := ⟨21,
      wordBlock 18 60 0x4b0952c2d4b591482b520cd494b5256d4b4b531a194a8656b198406611998566617998a8666499a60672a19d9468e95a8706a201aa586aa21aa896aa61aa996b695c488712a1c88872649c9aa729c29440a51a2946ca54629528a5b5a9c64a74629d28a8982a270a93c6a518aa462ad18b09c2c4c9b140ec508b14aec670b344146706a981ca88 ++
      wordBlock 18 44 0x64e89a58da4b9aad08b0c411a1b46981221d48d9146685254d4a1b528cd92a869235a5a56a221aab0711c1c85072669cab0a4b5a96f6a8c62a508b1c42c712b34211616458b91816460b9195b471411c60471a11d54488d522704a9812b594ad852c1d⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h7 : BetaIrreducible10Modes.m2550.check models[3]! input7=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

theorem span2550 : BetaIrreducible10Modes.m2550.Ranked models[3]! BetaPrefixes.p331 6 14 :=
  ((((ModeRow.Ranked.leaf (j:=6) (ids:=BetaPrefixes.p331) input0 (by decide +kernel) h0).append (ModeRow.Ranked.leaf (j:=7) (ids:=BetaPrefixes.p331) input1 (by decide +kernel) h1)).append ((ModeRow.Ranked.leaf (j:=8) (ids:=BetaPrefixes.p331) input2 (by decide +kernel) h2).append (ModeRow.Ranked.leaf (j:=9) (ids:=BetaPrefixes.p331) input3 (by decide +kernel) h3))).append (((ModeRow.Ranked.leaf (j:=10) (ids:=BetaPrefixes.p331) input4 (by decide +kernel) h4).append (ModeRow.Ranked.leaf (j:=11) (ids:=BetaPrefixes.p331) input5 (by decide +kernel) h5)).append ((ModeRow.Ranked.leaf (j:=12) (ids:=BetaPrefixes.p331) input6 (by decide +kernel) h6).append (ModeRow.Ranked.leaf (j:=13) (ids:=BetaPrefixes.p331) input7 (by decide +kernel) h7))))


end Seven.GateBits.BetaIrreducible10Rows10
