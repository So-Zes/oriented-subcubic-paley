module

public import Draft.Core.GateRowsData.Suffix311111
public import Draft.Core.GateRankedSpan
public import Draft.Core.GateRowsData.BetaIrreducible20Modes
public import Draft.Core.GateRowsData.BetaPrefixLists

@[expose] public section

/-! # Scalar-representative centre-word blocks -/

namespace Seven.GateBits.BetaIrreducible20Rows16

def input0 : Chunk := ⟨247,
      wordBlock 18 60 0x1932065051963465ad19b28674a1a10868c21a46869421ad7232c68cb9a32f68eb263ae18ed863ba18f08a3cd28f3aa503394b1252f096b265d9498b1266ca9a86e6b4c9ad726c2dac1bab076ac3bab0f6ac4bab4e9ad416b842ae40abc2aaf34ad033b446ed440b5326d913b8076e440b9b2ae842ba40aec62bb34835a9973526accaf18adcd4 ++
      wordBlock 18 59 0x2b612986b6658d9ae2ebc250d4145b5c8c3ba36f68f096524694b02538496d265b4c96d665b5c96d866b9c9b3aa6d629b6566dadad0b6bda5b406ed246b4c1ad672b5b5ad716b6342dce4b94b6e840bb0b6ec6abb4b432e60cbd834c10d3a435410d60439420e64852c414d1053741550455491560458d01640c59131660c5992176506344⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h0 : BetaIrreducible20Modes.m3250.check models[3]! input0=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input1 : Chunk := ⟨248,
      wordBlock 18 60 0x1540458831640c59131654c595b18d9065851963465ad1a408691a1a560695b1a60a302e8c8da32468ca0233668ea863b618f0b63da294912527494a025481968725a8b97052624498a026a0c9aa266a8b9ad326b5cac0bab06eac1dab266ad206b4a9ad402bc2ab40ced11bb4912d481b610ed913b7152dc64b8076ec641664e5234ad406e505 ++
      wordBlock 18 54 0x982ae658dac4d6bc250d61459121922068431a20c69181a50c6d958cd1a3b498f0965374952265a9b96d325b5c971526b4b9b6966dadac0dabc22af456bda5b416ed489b664ee40db90b6e52dba10ee900bb0b6ec6cbb4b6eda50c91833460d20434a90d40435410d6b439020e60839920ed843daa149105344⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h1 : BetaIrreducible20Modes.m3250.check models[3]! input1=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input2 : Chunk := ⟨249,
      wordBlock 18 60 0x18b1064451932465851963465ad19b28674a1a30868d21a6686acc8c0ba32368c91a32808cd9a3ac98ed863ba18f38a3da294912528094b1256f1968725a8c96b265d9498b12648d99b2a6a1b9b2b6b02eac1bab076ac99ab445ad326b5a9af192bc65af34ad033b610edc54b7652e48db9b2aec64bb34835a994a125cd498a126a8cb7352e445 ++
      wordBlock 18 48 0x8c2d45b9cb595ae02b0dbc45acc16e906b9c8cd1a363696a725b5c982b66b4b9ad6e6dadac0dab6f1adbcabda5b416ee01bb8676e5adbb1b6ece4bb6b432660cd1834c10d32434e90d50438c20e34839820e6483ba114a1052c414e1054c11532456f11656c5990166485d94⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h2 : BetaIrreducible20Modes.m3250.check models[3]! input2=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input3 : Chunk := ⟨250,
      wordBlock 18 60 0x18a1063a419214648d1963465ad1a408691a1a64a30ae8c8da32c68cb9a32f68e8863aa18eb863c2d94912528094bda563195b465a1b96a265a8c96b265d94980766ac99b0b66cadac3dab481ad2a6b4c1af0aabc65af44ad033b446ed244b5206dc54b7192e01db9236e902bb192ec65bb356ed121664c64cd8ca1a528498a126a8cb9116e4cd ++
      wordBlock 18 45 0x26b8bac2d835050d614678a1ae9236f68f69652c695b5a56f696a7260adac1d6bc22b406ed6d6b6102e42dbb0b6ec6cbb1b6ece5bb3b432860cb1832f60ce8034810d3a435a80d6b439020e608399214910528414bd854c115b4459131660c5992176506244⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h3 : BetaIrreducible20Modes.m3250.check models[3]! input3=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input4 : Chunk := ⟨251,
      wordBlock 18 60 0x19b2868421a408691a1a56c6b4c8c2ba32368cd9a34818e8863aa18eb863c2d8f34a524494a1a52f0968725a899923666ca9a8326a1b9aa266b4c9ad726c2d9b34ab02eac1bab076ac3dab12eac99ab481ae10abcd2af38ad033b43dad244b49d2d440b5206d843b734ae01db9216e4c5ba10ae902bb356ed120cd9864cd8ca1a6a1caf18ae4cd ++
      wordBlock 18 52 0x15c5839120eb8456d61644068d01a40069181ad2e36f694b1a56d696d325b5c982b662c09ad2e6b5baf356bce5b416ed11eb4c1ad6d6b6442dc14b90b6e918bb0b6ed2a0c99833060cd1834810d30434c90d3a438420e408524414bd853441530454c915bc458431634058d21650c595b18d906485⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h4 : BetaIrreducible20Modes.m3250.check models[3]! input4=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input5 : Chunk := ⟨294,
      wordBlock 18 60 0x76649da6476a25e0ad786b5e24479235e81a7a10de9827a669eb4cac1bab076ac3bab0f6ac99ab4a9ad306b4e9ad416b902af0aabda2b446ed133b4912d274b5206d4c9b5b46e485b9236e4c9b9436e902ba46b302ecca9b3364cd207511bd456f5173d49d35286d4d135374d644f60add856f6364d9415d0737610dd993b933730aeccd9b611d ++
      wordBlock 18 40 0x6d615e943ad616d2c6d4b1b69436f191bda576d71db9b77151ec647b696b2f6adb5ab712af696d6d6b5c4ae585b9c2ae712bb6b732c6cdbdb3aa1d654f595bd6a275b4cd982b6a89dad2db0766c6b5b2466c999b4816e649bda2⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h5 : BetaIrreducible20Modes.m3250.check models[3]! input5=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input6 : Chunk := ⟨295,
      wordBlock 18 60 0x6ee91bc62740cdd85376201d99076991da8c77651e0ad78675e1ad79215e8407a169e8807a46ab02eac1bab076ac3bab0f6acc1ab445ad402b902af196bcd2b40ced244b49d2d500b734add94b9236e4c8b9b2b30adcca033364cdc4b515bd48d35274d4a035306d827760add89136364d921766cada40b6a8c7610de8427aa32bc62ccd9b5284 ++
      wordBlock 18 49 0x1e943ad61752c66d215b9906f691bda57650ddb9c7b691eda5acbdab712adc5abda5b406ed11eb4c1ad4c8b5b4ad6d6b5bcad712b5c5ae508b9616e58db9b4ae70ab9c4aeceabb6b732c6ccbdb3485cdb4b36f6d447b52f0d5b4b595bd6d33695bdad2db0766c2b5b1ad6c919b266⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h6 : BetaIrreducible20Modes.m3250.check models[3]! input6=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input7 : Chunk := ⟨297,
      wordBlock 18 60 0x76a25dba477651e01d782b5e48d7a101e91a7a569e9827a649eb4cac1bab076ac3dab12eac99ab306ad0a6b4a9ad306b500ad6a6bcd2b41dad0f6b5206d4c1b5326d500b5b46dd94b8076e48db9316e500ba40b3481cdd273b61d4a1b52f4d4c1b5344d4d935631d5c4b5716d8077609dd82b76485d9b2b6902da469b8427a10ae4cdcc2bb3286 ++
      wordBlock 18 52 0x7417ad05ed427b52c06e509d24676141db5c76e71dda4780b5e8587a509ed947b691edaa7b6b2b581af396d11eb491ad306b5b5ad716b5e46e70aba402ed2accb1b32e6cddc73aa1d447b52c4d6d335b59d6d735b61d80b762c4dab31b0766c999b4816d6a5b9926ea25bb616f189bda2741d9d840⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h7 : BetaIrreducible20Modes.m3250.check models[3]! input7=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

theorem span3250 : BetaIrreducible20Modes.m3250.Ranked models[3]! BetaPrefixes.p331 97 105 :=
  ((((ModeRow.Ranked.leaf (j:=97) (ids:=BetaPrefixes.p331) input0 (by decide +kernel) h0).append (ModeRow.Ranked.leaf (j:=98) (ids:=BetaPrefixes.p331) input1 (by decide +kernel) h1)).append ((ModeRow.Ranked.leaf (j:=99) (ids:=BetaPrefixes.p331) input2 (by decide +kernel) h2).append (ModeRow.Ranked.leaf (j:=100) (ids:=BetaPrefixes.p331) input3 (by decide +kernel) h3))).append (((ModeRow.Ranked.leaf (j:=101) (ids:=BetaPrefixes.p331) input4 (by decide +kernel) h4).append (ModeRow.Ranked.leaf (j:=102) (ids:=BetaPrefixes.p331) input5 (by decide +kernel) h5)).append ((ModeRow.Ranked.leaf (j:=103) (ids:=BetaPrefixes.p331) input6 (by decide +kernel) h6).append (ModeRow.Ranked.leaf (j:=104) (ids:=BetaPrefixes.p331) input7 (by decide +kernel) h7))))


end Seven.GateBits.BetaIrreducible20Rows16
