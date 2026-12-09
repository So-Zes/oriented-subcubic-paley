module

public import Draft.Core.GateRowsData.Suffix311111
public import Draft.Core.GateRankedSpan
public import Draft.Core.GateRowsData.BetaIrreducible24Modes
public import Draft.Core.GateRowsData.BetaPrefixLists

@[expose] public section

/-! # Scalar-representative centre-word blocks -/

namespace Seven.GateBits.BetaIrreducible24Rows5

def input0 : Chunk := ⟨15,
      wordBlock 18 60 0x46441195b468712260498d926704a10129184b591402b509c1481b52109484352d2d4c2b64079902e652a195a8668719b5c66e919d9468e81a8806a981aba4700cdc27071221c84072109c99072d2e9440a52a295a8a5c5a9c64a734a9d10a81daa11ea8982a4c8aa462ada5b09c2c2f0b12211c2c4b195467266641c073a81d6ac65b01cec4c8 ++
      wordBlock 18 47 0x1a54ca9a214ac8533414d90473491da8489912a634a9912b64508cd46c85286d93a0656b198426656d9a6666d799da869115a48d696b5a8456a56daa1b6a999c5ad72449c95b7286dcb5ba5c42a488a9236c273b12b6c5adb19c2c6f0b2442ccad440b916d645c59181b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h0 : BetaIrreducible24Modes.m3244.check models[3]! input0=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input1 : Chunk := ⟨16,
      wordBlock 18 60 0x45b59181e464411c6449d2528194a07528404a8652c2d4b1812d60509c14636519c14b4b530b595a8664419ba468981a8806a461aa196a991ab616ae81aba4701d5c0ae706b5c27071221c99072d2e902ea42ba911ba52a29500a56a296d6a64429c64a8076a0f6a9336ac64b01d6c0abb03dac488b132526314a56190ae66641ca8ba81d6ac65 ++
      wordBlock 18 48 0x52b3aa688469814ac953355a54869525cd90468791c60475812264499d12a604a991467551b25491364e8194ae6656d9b5b676a1a5ad6a115c548716b5c95b72d6e9260a5c42a074a9222a48dab2b6c2f6b1226c48db12b6c4ceb140ec670b2442ccabb3442cd1344079102e⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h1 : BetaIrreducible24Modes.m3244.check models[3]! input1=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input2 : Chunk := ⟨17,
      wordBlock 18 60 0x4a065281d4a10129184a8652c2d4b1814631518d9467051b294c2d536a9901e646b19840666499b5c66e919d94676b1a01d680d5a9186a865aa606ad65aba4701c9c0ae709c1c84072109c99272a26902ea42ba90f6a51029716a7342a01da81daa0f6a847aa270a8bc2a440a9322a4cdaa462c072b03dac2f0b1326c4cdb19caccd2642b9aba1 ++
      wordBlock 18 60 0x72d6aa689b1a251a1e473491daa4a9812b64524414b496498195ac664499a6066999a44069235aa666b691c1a9716a5c95a72d25cb4aa5b4a9710a5c4aa2f4a9236a4ada99c2acadb03c6c276b1226c48db12b6c670b2342c910b30b6ccadb3441101e45b5917164607918d0464411918465691b5c470b51cd4489c12635498d92670499d92749 ++
      wordBlock 18 8 0x6953126c849b35403152b254d10700c5c549⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h2 : BetaIrreducible24Modes.m3244.check models[3]! input2=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input3 : Chunk := ⟨18,
      wordBlock 18 60 0x4b5812d614b6954033509c146ca51d21474952101484252d2d4c2d642ad911e646b594a86644199186656199926664da01d680d5a07668475a2606a101a8806a461a9586a981ab196ad65ada5700cdc07272109ca8972d2e90f6a446e911da52a29716a73429d10a8076a076a9322a505aa462ada5b00cec0abb1222c672b3349ca8ba8476c4c8 ++
      wordBlock 18 54 0x49b212a6652b214cd0695211a1b470ad1daa4a86d2a6051b2149105286d4cd2649819846666559a60669999b5b696b5a91d6a56daa8871521c95b72d25cb5ba499a92f6a5b4aa488b09cac489b16aec670b2442ccabb344d167645b5917164606d18d0464411c2a470b5227048d8126354a06d281d4b0b52c60⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h3 : BetaIrreducible24Modes.m3244.check models[3]! input3=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input4 : Chunk := ⟨19,
      wordBlock 18 60 0x440b916764606d181e46d71263649d25281b4ad652c644b5812d61500ad463651bc947495210d4b4b530ad901e640b9915e652a1991866561999266871a8806a461aa646ac65ab59700cdc488712a1c8437220dc99272a25cb4ba40ba94a8a54029910a81cea0f1a8466a11baa462ac64b02aec0f2b1326c500b1bc91c2c4a561c073702aec073 ++
      wordBlock 18 60 0x4686d1a1e470ad1cd2475811d624899126c94a98d2a644ad9146f15244149135334991aa656b1995b66999a3a469221a95b6a999aa886ad81c54872569cb4972d29cb5ba40ae90aba46b29246a499a942ca50ba9446a56b296d2a5b529710a744ea074a8992a274a8c02a488a99daa919ab692c276b1226c48bb12aec676b2442ccabb3442cd13 ++
      wordBlock 18 12 0xa9a22a6cc52b259b6068071a15c69522a01ca8e92a67444d8116d2⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h4 : BetaIrreducible24Modes.m3244.check models[3]! input4=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input5 : Chunk := ⟨20,
      wordBlock 18 60 0x480752635499d526f149d25281d4a1012b594b0b52c604b5914033519c146ca51d254c2d652a195a866649999366d719ba468475a2606a201ab596ae81aba36ae91c033701d5c1ad709c1c5a872101c99072649c993736aa911ba447694a8a56a29caca744a9daca8076a0f1a846ea270a9116a4c9ab192c075b1222c4a8b16a12c6551d2aa11d ++
      wordBlock 18 60 0x695314ac9b1a2116d2463491912469911c2b471811daa4899126744a9914233519d546c95244d4b495334991aa64e81991266e81a845716a5c5ad72569cb4972d2a90aca446a9260a5b4a9712a66429c60a9222a48da99c2acadb02b6c0f1b12b6c503b19c2c6f1b1c4ac913b32a2ccadb344ecd154606d1840465691b5c470a91cd4475911dac⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h5 : BetaIrreducible24Modes.m3244.check models[3]! input5=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input6 : Chunk := ⟨21,
      wordBlock 18 60 0x4a1012b594b1812d6151b29474952109495b52d2d90ad646b194a8656a1995866991a076686b5a26068e81a8806a561aa646ad85aba4702b5c270712a1c84272641cb4ba43da911ba510294a8a56a296d6a5c5a9d12a81daa11ba847aa260a89c2a445a9322a918ab696c075b02aec0f2b0bc2c5a84b195467266641c0ab72a2e911eab196c4c8 ++
      wordBlock 18 53 0x2a68852b214cd069521cd90b1c451674469911cd24744922644a9812a6451b2149135334993a0656b19995669999da8696b5a8456a999c54872d6dcdada499a95ada9222a48db1226c4adb19c2c6f0b240ec910b244eccabb344ecdad459d916d645c5918d04656d1c6448981227048d812670499d52749⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h6 : BetaIrreducible24Modes.m3244.check models[3]! input6=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

theorem span3244 : BetaIrreducible24Modes.m3244.Ranked models[3]! BetaPrefixes.p331 7 14 :=
  (((ModeRow.Ranked.leaf (j:=7) (ids:=BetaPrefixes.p331) input0 (by decide +kernel) h0).append ((ModeRow.Ranked.leaf (j:=8) (ids:=BetaPrefixes.p331) input1 (by decide +kernel) h1).append (ModeRow.Ranked.leaf (j:=9) (ids:=BetaPrefixes.p331) input2 (by decide +kernel) h2))).append (((ModeRow.Ranked.leaf (j:=10) (ids:=BetaPrefixes.p331) input3 (by decide +kernel) h3).append (ModeRow.Ranked.leaf (j:=11) (ids:=BetaPrefixes.p331) input4 (by decide +kernel) h4)).append ((ModeRow.Ranked.leaf (j:=12) (ids:=BetaPrefixes.p331) input5 (by decide +kernel) h5).append (ModeRow.Ranked.leaf (j:=13) (ids:=BetaPrefixes.p331) input6 (by decide +kernel) h6))))


end Seven.GateBits.BetaIrreducible24Rows5
