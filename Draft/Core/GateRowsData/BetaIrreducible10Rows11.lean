module

public import Draft.Core.GateRowsData.Suffix311111
public import Draft.Core.GateRankedSpan
public import Draft.Core.GateRowsData.BetaIrreducible10Modes
public import Draft.Core.GateRowsData.BetaPrefixLists

@[expose] public section

/-! # Scalar-representative centre-word blocks -/

namespace Seven.GateBits.BetaIrreducible10Rows11

def input0 : Chunk := ⟨22,
      wordBlock 18 60 0x641b994a86614198586620198a8669719a6066e519dac68265a0ad682c5a19d6a161a8706a265aa586a9c1aa886aa25aa986aa85aba4706b5c488712a1c870722a1ca7072e29cdaaa417a906ea435a90eea43da9446a54629528a5b5a9918a734a9d12a81daa440a9326a518a9bc6a918b01dac0f1b11a2c4c9b1402c503b142ec52b498d5ca88 ++
      wordBlock 18 49 0x12b4c51d459466a738ac6d14ad712b6451dc5495353525948066e699ba2676a9a08d69695a888711c1c85072ac1cb9aa419a9466a73aaa508b1b26c913b33451616458b9165645d511b5c475711d644807528584a1c12a604ad852c644b591463551d25482b52101494b52d2d905e⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h0 : BetaIrreducible10Modes.m2550.check models[3]! input0=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input1 : Chunk := ⟨23,
      wordBlock 18 60 0x499d928354ad652b614b0b52d594b5914033509c1463651d25482b5252d4d4b642b591aa6611998566617998806626198a8666499a5c68275a0b568675a1a568981a8586a201a89d6a675aa646aa25aaa16ae91ada5709c1c840722a1c99272a25cb8aa446a911ba5b5a9710a71529cd2a99c2c12bb04cec270b332acceab344d181e4a0754670 ++
      wordBlock 18 53 0x12b4c51d45ab8ca9c22c31044999166e49d312b5c519a1495352d254c136499992a866e89a08d6a235aa7470ac1c850722c1cb9aa434a90eaa44ae9266a4b5a9318a5bda9d2aa8c62c113b0c0ac6c9b1bc6c708b1c4acd1b45859162e458d9165646119195b46d711c2d471911c6c475512260489c12660⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h1 : BetaIrreducible10Modes.m2550.check models[3]! input1=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input2 : Chunk := ⟨24,
      wordBlock 18 60 0x5352d905e646a994a8661419898666499a5c669999ba4681d1a07668275a0ad682d5a19d6a101a8706a205a8996a675aa586a999aa706aa21aa986ae91ada5702b5c488712a1c870726a9ca70a417a906ca41da90d6a43ba911aa446e9440a54629cd2a744ea076a9182a4c9a93c6a518b04aec133b1102c470b1326c503b344d2959646b1ca88 ++
      wordBlock 18 44 0x469592b4c6468a90e6b0c4d122e449991a6648d912b5c5254d4d53649999a5668235a3a469221a88d711c1c85072ac2912aa499a92d6a51829ceaa9422c113b0ccd1850468791c2d4807528354a9812b614b0952c2d4b58d4033508cd48405252d4b4b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h2 : BetaIrreducible10Modes.m2550.check models[3]! input2=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input3 : Chunk := ⟨25,
      wordBlock 18 60 0x499d1274949dc52b594ad852c1d4b0b5402b500cd4233509c1474952d2d4c2d531a1905e641b99194652a195ac669719a6666e719ba4676b1a074681d9a3a56a991aa666aa25aa996b695c27071221c4a872a25cb8aa417a9076a435a90eea43da9518a54a29cd2a74629d28a846ea260a9102ad18b03dac468b11c2c6cab334acceab34412c60 ++
      wordBlock 18 53 0x12b4c51d4592566ae32c313b1b45274c4ad712b645052d4a0b5286d4a335314192a8652019ba268671a1a469235a5a570aa1c470a419a92d6a4bda9310a4c629460a595296d2a5c4a9ceaa817aa2f6a8c62a458a9422c113b0c0ec6c9b1bc6ccd1b3409101e440b91754468791c50471811d5c488d52260⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h3 : BetaIrreducible10Modes.m2550.check models[3]! input3=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input4 : Chunk := ⟨26,
      wordBlock 18 60 0x49d252c1d4b0952d63500cd4635518d94749520ad48335252d495b5352d905e642b591aa646b594a866649999568275a0ad689c1a3a56a215a89d6a675ada5702b5c27071221c4a87264a905ea41ba9076a435a90eea511294eea54029518a54a296d6a71829c68a734aa076a846ea260a89c2a6f1b04cec270b11a2c4c9b344d26354a076ac60 ++
      wordBlock 18 42 0x4a0352d4c51d4591a268635a58db1b45221d48d91260d4989547715254d4c1353141a08d69235a5a570ac1c98272629c99aa419a9466a8c62a508ab162c10bb1b26c6f1b340ecd0b458591656470ad1c50471511c60471911d54489812676⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h4 : BetaIrreducible10Modes.m2550.check models[3]! input4=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input5 : Chunk := ⟨27,
      wordBlock 18 60 0x440b91616458b9182e461411a1e4898127494a0792840500cd4233509c14635518d9474952d2d905e641b9919466101985e662619992669919a6666e51a07668275a0ad682d5a19d68695a2606a161a8706a201a8986a991aa66706b5c27072101c8707264a906ca41da90eea5b5aa260a89c2a4c9aa462c0f1b046ec12bb1326c4ce460794670 ++
      wordBlock 18 57 0x12b4c51d4593a268635ab8ca439a92e6a5ca2a708b0346c313448b912664699923644ad712b64508ad46505282d90566499992a866959a08d69235a5a56a119a8886a971ab9c70aa1c2b071225c4a9712b69066a44ae92d6a4c029466a8386a2f6a8c62a660a99daa6c9b0326c303b11bac6c9b1c22c70ab1c4ac8f2b2441101e⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h5 : BetaIrreducible10Modes.m2550.check models[3]! input5=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input6 : Chunk := ⟨42,
      wordBlock 18 60 0x6d70236308d9023a40952425610969425ad09bc4295b0a6742da510dcc44c9116b448ca1234848f21256c49aa12d2e101e840ba121e848da12d6850ba16d6870ae1c2d8734a201d880d620f1888da26358a87a2c258b2964033903ca422b908da42f69286e4a3392b3a905ca41b2906ea43ba911ba511aa074a81dac076b03c6c12bb344e4233 ++
      wordBlock 18 54 0xa6342b4c8823646d1b0c4c12e608d70258d09e942b5c0ad902ba41254e122684b9a1a168689a209d89236268d8b27640ad912b646c991bc69054a419a912aa499a9466a646e9ceaa8172a4c1a9b26c0e9b042ec113b13c6c6c9b1bc6c8cab240ec913b246ecd0b04d70139404eb014ee056b416d6063481992⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h6 : BetaIrreducible10Modes.m2550.check models[3]! input6=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input7 : Chunk := ⟨43,
      wordBlock 18 60 0x96b4437311b2846f2123284b4b8407a102e848ba12f6852a216d686b5a221d88896228088a962a1e8b0762c2d8b296402b900ce42a891222468891bca4a0b9286e4a33a417a906ea43ba9440a54629528a5b5a9910a64629c60a71929c68a74629d28a81d2a076a846ea440a9402a518aa462c12bb04cec470b31a2cd100635a2235908ceac60 ++
      wordBlock 18 40 0x9004c43539084ea0eea9c22c31308e74254c096342b5c0ae9212e68689a1ca088a7626888b2362c9da419a9266a5182a064a9162a660b042ec113b1c22c710b2402c910b342012f604e5016d6066481b5c08bd8236308d9025a5⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h7 : BetaIrreducible10Modes.m2550.check models[3]! input7=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

theorem span2550 : BetaIrreducible10Modes.m2550.Ranked models[3]! BetaPrefixes.p331 14 22 :=
  ((((ModeRow.Ranked.leaf (j:=14) (ids:=BetaPrefixes.p331) input0 (by decide +kernel) h0).append (ModeRow.Ranked.leaf (j:=15) (ids:=BetaPrefixes.p331) input1 (by decide +kernel) h1)).append ((ModeRow.Ranked.leaf (j:=16) (ids:=BetaPrefixes.p331) input2 (by decide +kernel) h2).append (ModeRow.Ranked.leaf (j:=17) (ids:=BetaPrefixes.p331) input3 (by decide +kernel) h3))).append (((ModeRow.Ranked.leaf (j:=18) (ids:=BetaPrefixes.p331) input4 (by decide +kernel) h4).append (ModeRow.Ranked.leaf (j:=19) (ids:=BetaPrefixes.p331) input5 (by decide +kernel) h5)).append ((ModeRow.Ranked.leaf (j:=20) (ids:=BetaPrefixes.p331) input6 (by decide +kernel) h6).append (ModeRow.Ranked.leaf (j:=21) (ids:=BetaPrefixes.p331) input7 (by decide +kernel) h7))))


end Seven.GateBits.BetaIrreducible10Rows11
