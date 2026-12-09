module

public import Draft.Core.GateRowsData.Suffix211111
public import Draft.Core.GateRankedSpan
public import Draft.Core.GateRowsData.BetaIrreducible20Modes
public import Draft.Core.GateRowsData.BetaPrefixLists

@[expose] public section

/-! # Scalar-representative centre-word blocks -/

namespace Seven.GateBits.BetaIrreducible20Rows1

def input0 : Chunk := ⟨1,
      wordBlock 18 60 0x4b0952c2d4b1912c654b5914033518c94636519d9474951d29481b5256d4b4b530b5905e642b590ae652a19840661619898666419992669719b9c66e91a19d68981a8586a201aa646aa25aa996aa85aba16ae91ada5702adc0ad709c1c4a872649ca89a41ba90eea43da9468a5b5a9c54a734aa11da9326a918ab196c073b04aec468b1322c4c9 ++
      wordBlock 18 44 0x465411c2a48d912b5c518c547715254d4a0b64999a48869235c9907264dcb8ba49829266a5b4a9712a8bc2a4c8a9336a508ab396c330b1336c4e9b1bc6c910b244d1616458d916564606d185046161195b470b11c2d475912260498d9267649d252958⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h0 : BetaIrreducible20Modes.m2521.check models[3]! input0=true := by
  apply ModeRow.check_shared (columns := Suffix211111.fits)
  all_goals decide +kernel

def input1 : Chunk := ⟨3,
      wordBlock 18 60 0x116b446f2126484b4b136aa102e848da1280852a216d68686e1c2c870b61cd488076223688a8222f088bda26f18a86e2a898aa862ac98b0b62ca5900ae4033908da42f0912a24a0b9286e4a8992a2e4ac9930b6905ea41ba9076a43ba9440a54029910a71529c64a734a9d12a81d6a076a83d6a11daa462c073b03dac11bb04aec133b09c2c4c8 ++
      wordBlock 18 41 0x22a0cab3902b5c0ad902ba411bc449901264e122684a821cea8827622e0892362a1c91bc69266a5c4aa05da9322a508ab396c330b244015a8065601990066481b5c08d80236408e9024c90a560295b0ad842da51132044c91152445a8⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h1 : BetaIrreducible20Modes.m2521.check models[3]! input1=true := by
  apply ModeRow.check_shared (columns := Suffix211111.fits)
  all_goals decide +kernel

def input2 : Chunk := ⟨7,
      wordBlock 18 60 0x706adc27071221c88072649ca8972a2e905ea41da90eea446e911ea51029528a5b5a9918a71529c6ca734a9cd4a744aa075a81daa11ba8476a270ab192ac65b01cec076b03dac12bb09c2c468b1322c4c9b1422c6cab33ab10adc42bb111ec5c4b1716c6d73215bc8a832360c8d9326b1ca46340add046f4133d0ac34689d1c2b4732d1d274b4b ++
      wordBlock 18 48 0x69235ada47264dcb8ba49829266a5b4aa274a9336ace5b244f12a0c4d831366c5d5b191bc9223248dcad734771d24434913d246f495bd2d25906e646b594a8661419990666499b9c681d9a09d682b5a19d689c1a8586a201a8986a991aa896aa85aba16ae91ada5702adc0ad⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h2 : BetaIrreducible20Modes.m2521.check models[3]! input2=true := by
  apply ModeRow.check_shared (columns := Suffix211111.fits)
  all_goals decide +kernel

def input3 : Chunk := ⟨8,
      wordBlock 18 60 0x116a045ad11b2846f21256c4b4b136aa102e848da1280852a216d68686e1a1c870b21cad8734a1cd488076223688a0222f088bda2a998aa862ac98b0962ca58b2b6423690bc2448891b2a4a0b9286e4a8992a2e4ac9c42bb111bc456f1364c5c4b1910c6463209dc847722b0c8d832364c9a272918d02b7412bd04cf4173d0a0342b0d1c2b4b4b ++
      wordBlock 18 51 0x312a6c5d4814e80933429980ad702ba410dc04990843ba122684b9a161686a721c2a873aa2488892362a1c8b396463291bc712a0c54a3191bc92232500d1dc74772d24434913d246c12f6056a016d606348199206d701dac08bd8236008e9024c9096b426f10a56c2b6110bd844c8113244549⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h3 : BetaIrreducible20Modes.m2521.check models[3]! input3=true := by
  apply ModeRow.check_shared (columns := Suffix211111.fits)
  all_goals decide +kernel

def input4 : Chunk := ⟨10,
      wordBlock 18 60 0x300ccc500316a0c5ad318d8c7123282cca1b32c6d101e440b916164595916764606d184046141185846561195b471511c64471b1201d480d52631499d9281b4a5612b594b5914270518c9467251d25474a5206d484052d2d4c2dc42b710aec446f115ec4a031364c52a3209dc84772360c8d932689c9ac72749ca463412bd05cf42b0d1a274749 ++
      wordBlock 18 50 0xcaa30c711c5d489990266489daa29634aa1c32440cb8b441b912604499917564654122644ad71463151dc54813521414953c4a831360c4d9b1756c8d9b2485c9223248dca2634910d244f4a89d2d24971225c589792264609ba428074a035290b4a500298d8a9182a864aba12ae90ada5⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h4 : BetaIrreducible20Modes.m2521.check models[3]! input4=true := by
  apply ModeRow.check_shared (columns := Suffix211111.fits)
  all_goals decide +kernel

def input5 : Chunk := ⟨14,
      wordBlock 18 60 0x39400e50539634e5ad39c28e78a3a408e91a3a86cea1c3ae71302e4c91932664d8d936764dd253c624f1913d6254911527455d4557715606d58405654d595b571915d5458911674a5a06968425a5696b4c5b19232368ca0232e68cbda34818d2a63a898ea863ac98f34a3cea94a1252f4952065a8997352601d98a12648599b2a6a1c9aa326c2d ++
      wordBlock 18 44 0x2d414b5853446cd71636e70e9823a82ceb0b3b6a8edad4c1d937714f095534455859565656d7168435a50e34858d30636f18dbda3c2594a1a52c695b5a60ad9a82e6cea2d404b5ad2e408bba12ee90d71135c48d7913640cd9133686cdb1b39034e42d⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h5 : BetaIrreducible20Modes.m2521.check models[3]! input5=true := by
  apply ModeRow.check_shared (columns := Suffix211111.fits)
  all_goals decide +kernel

def input6 : Chunk := ⟨15,
      wordBlock 18 60 0x5604d581b5654d595b57551624459d29681a5a109695a5a56d6b4c5b0b56c645b591b0ad6c919b4816d2a5b8406e109b8806e649bba16ee91d244749d1d48176101d9927664dda6476a25dd9478275e0ad78675e1ad79215e9827a669ea897aa32b076ac3bab0f6ac99ab4e9ad402b501af34abceab446ed133b5102d501b7352e445b9336e6ca ++
      wordBlock 18 39 0x1b445782aeb07554d11561656d6d5b5c5a10d69435ad2d6b5b74919d2847660dda5c76e71ea8bacb9ab445ad416b6f1af196d246b5b5ae4c5b9c2ae903bb3aaed2a4c99936364ed853c2d4f1893c64558c5563655d455771⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h6 : BetaIrreducible20Modes.m2521.check models[3]! input6=true := by
  apply ModeRow.check_shared (columns := Suffix211111.fits)
  all_goals decide +kernel

def input7 : Chunk := ⟨17,
      wordBlock 18 60 0x18d10636418e1064cd19524658d196b468c21a56c69821a6686b4c8c0ba32268ca0232868cb9a32f68ea263aa18f0aa3cd28f38a3cea948d2528494bd2548195b465a1b96a265cd498076648d9a86e6a899aa326ac99b0b66cadac1bab076ac3bab0f6ad326b500af34ad073b43dad11bb4912d4c9b5402d903b7352e11bb9116e6caba40aec64 ++
      wordBlock 18 44 0x980aed11eb5c5ae8430d6143ba116d7069431b6aa36f18f0963ca594a1a56d69aa2eb445ad416b6f1af196d246b5b5ad6f2b5c4ad843b9c2ae903bb3a832e60cd9835410d6b439820e6483b6114d10537414e1056f11634859531656c59921664c5d94⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h7 : BetaIrreducible20Modes.m2521.check models[3]! input7=true := by
  apply ModeRow.check_shared (columns := Suffix211111.fits)
  all_goals decide +kernel

theorem span2521 : BetaIrreducible20Modes.m2521.Ranked models[3]! BetaPrefixes.p33 1 9 :=
  ((((ModeRow.Ranked.leaf (j:=1) (ids:=BetaPrefixes.p33) input0 (by decide +kernel) h0).append (ModeRow.Ranked.leaf (j:=2) (ids:=BetaPrefixes.p33) input1 (by decide +kernel) h1)).append ((ModeRow.Ranked.leaf (j:=3) (ids:=BetaPrefixes.p33) input2 (by decide +kernel) h2).append (ModeRow.Ranked.leaf (j:=4) (ids:=BetaPrefixes.p33) input3 (by decide +kernel) h3))).append (((ModeRow.Ranked.leaf (j:=5) (ids:=BetaPrefixes.p33) input4 (by decide +kernel) h4).append (ModeRow.Ranked.leaf (j:=6) (ids:=BetaPrefixes.p33) input5 (by decide +kernel) h5)).append ((ModeRow.Ranked.leaf (j:=7) (ids:=BetaPrefixes.p33) input6 (by decide +kernel) h6).append (ModeRow.Ranked.leaf (j:=8) (ids:=BetaPrefixes.p33) input7 (by decide +kernel) h7))))


end Seven.GateBits.BetaIrreducible20Rows1
