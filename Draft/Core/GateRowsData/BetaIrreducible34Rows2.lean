module

public import Draft.Core.GateRowsData.Suffix22121
public import Draft.Core.GateRankedSpan
public import Draft.Core.GateRowsData.BetaIrreducible34Modes
public import Draft.Core.GateRowsData.BetaPrefixLists

@[expose] public section

/-! # Scalar-representative centre-word blocks -/

namespace Seven.GateBits.BetaIrreducible34Rows2

def input0 : Chunk := ⟨8,
      wordBlock 18 60 0x56a015ad06348195806640199208bc022f608d9023a00a56c42f61132044c9115204549116a045ad8686e1a1c870b21c2d872b21cad8734a1cd4888da2a198a86e423692a264a8b930aa4c2d932b710aec446f111ec456f115ec5c4b211bc84772360c8d9340add1d2a2ca2c9acb4334056a418d308e98295a90bd24a8cc5c464acbc8577468a ++
      wordBlock 18 31 0x227610cd22c258b6964a0b92d2f4033d04cc199311337111dc847b474e052a414e90a468299a86a661b598a9862ce28b68a4dacc5b471751c88c32671c9ccb4230d09d34374⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h0 : BetaIrreducible34Modes.m902.check models[3]! input0=true := by
  apply ModeRow.check_shared (columns := Suffix22121.fits)
  all_goals decide +kernel

def input1 : Chunk := ⟨10,
      wordBlock 18 60 0x25c5897922686c9a1c26c6ca6362a864aa1b2ac64aba12ae90c42d316a0c5ad318c8c63646561195b470b52631498d9281b4a56d2c654b5914632519c9467651d25474a530ab10aec446f111ec456f115ec846f2360c8d9340abd02b74689d1d28cb0c459474334250a49a194a5692c62530b3171125e589b1c310a11818499c52d65c8577468a ++
      wordBlock 18 25 0xa6f625b591850c827722b0d0ac34330d1c2b111d32b2ccb8c45b45179649bc94c6cc5b472671c9bcb2732d03cf4274d0dd095a8256b49712⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h1 : BetaIrreducible34Modes.m902.check models[3]! input1=true := by
  apply ModeRow.check_shared (columns := Suffix22121.fits)
  all_goals decide +kernel

def input2 : Chunk := ⟨14,
      wordBlock 18 60 0x570555d1457655660e59b3a33a68e88e3a618ed8e5c1597656624698b18b4292d400b5012d6a4b5ad2ee90d500358c4d71235e48e5053a8713c624f1913d64558c5584359d25674a5a069681b5a10168425a56e32808ca1a3c2a948d2528094a1252f494bda5cd29aa266ac939e395d558eb8cb42835e593d6559d3a5cd59ab2ceb1c559c63caa ++
      wordBlock 18 36 0x35315398398d18e68e574563a6335205390255dc559138c99a3ce29765262449ad70b5a835c58ea193ac653c2c4f19556725a5623cac94bc26a199aa2cba2335214d58539838e68a39b3939034e50d58d3⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h2 : BetaIrreducible34Modes.m902.check models[3]! input2=true := by
  apply ModeRow.check_shared (columns := Suffix22121.fits)
  all_goals decide +kernel

def input3 : Chunk := ⟨15,
      wordBlock 18 60 0x4f0a93c2d4f1893d62558c5563659d25674a5a06968425a56db0ad6c2b9b8406e109b8806e991bba16ee91d0737610dd88076649e8807aa25ea8cad102b500af18ad073b41dad0f6b5102d500b5406dcd4b744ae11bb9116e4cdb94155d557867ab0eb59d3968186c2adb1ab6e10dd0757620ad505b7356dd15b847ae4416c6b9b882b5106dd14 ++
      wordBlock 18 29 0x16918ad0a166ca6e609eb5c7ae32bda2b5206dd944f19556327610ae4c8b940539035634d5d1457655660e59b39bb6378079e05e78576b12bac6bad035b5216e05e⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h3 : BetaIrreducible34Modes.m902.check models[3]! input3=true := by
  apply ModeRow.check_shared (columns := Suffix22121.fits)
  all_goals decide +kernel

def input4 : Chunk := ⟨17,
      wordBlock 18 60 0x8ce9a3a238e9863b6398b1ab02bac4aeb1aeb40d6e01eb817833660ce9035a90d6b459921664c64cd1a56a32808ca1a3c2a8f0b63cad948d2523694a0252f698a026a1b9a8726a899aa326accad102b500ad406bc62af192d073b43dad500b7352dd12b9102e445b932438c3155146386ac3ae5230b7356dd15b847ae44119536b441b43ced441 ++
      wordBlock 18 30 0x149da5d920c99853748ed8662449ad32b481ad2a6bd2aaf68ad481b765033600ce8035a81664064c81952069588f2b252f09aa2ee4c80e2083943151045485189186304⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h4 : BetaIrreducible34Modes.m902.check models[3]! input4=true := by
  apply ModeRow.check_shared (columns := Suffix22121.fits)
  all_goals decide +kernel

def input5 : Chunk := ⟨21,
      wordBlock 18 60 0x7a109e8807aa32b440ad402b501af18abc64b41ced0f6b5102d500b734adcd4b744ae440b9326e4cdb9402e505cc2b73286ccc033306ccd933366d4a035284d4c035711d856f6280d8c036689d9d29e19eac3af51756c2adb1ab6e10dd075b41d6d0f5b5416dcd5b847ae441d857b6306d9a3b674e6c6b9b8826e986d441b7453615dd8c13668a ++
      wordBlock 18 20 0x7ad72e01dd5bc7312bd42d750f3d8919b0ae6c6b5b8806ee85bba4741cdd0767610dd8807620dd9927664de840⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h5 : BetaIrreducible34Modes.m902.check models[3]! input5=true := by
  apply ModeRow.check_shared (columns := Suffix22121.fits)
  all_goals decide +kernel

def input6 : Chunk := ⟨22,
      wordBlock 18 60 0xd807b62460ce9035a90d6b452f414bd858d21664859931932464cd19524695a1a56e32808ca1a3c2a8f0b63cad948da528094a1252f494bda62809a86e6a1c9aa266a8c9ab2730adccc033306ccd933366d4a035300d5c47611bd84776280d8a136300d9d2838c3155146386d45d6523097357615ed9a3b674e0ce98654d8f2ab615dd8c13668a ++
      wordBlock 18 23 0x366ca1664064c88f0b038820e40c39431510455851891863048ce9a3a238e9863b63970565d959891b302bcc4af5035d42d75671⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h6 : BetaIrreducible34Modes.m902.check models[3]! input6=true := by
  apply ModeRow.check_shared (columns := Suffix22121.fits)
  all_goals decide +kernel

def input7 : Chunk := ⟨24,
      wordBlock 18 60 0xd43cf5671d8078b4292d0b4b5012d6b4bba12ee90d50035404d631358d8d71135e44d7923a86cea1c4e10138424f0a93c2d4f1893c644f5893d64559d9584059d25674a5a06968425a56f3280ccc033306ccd935284d5c47615bd8a136300d9a24e78ed45d4b4282ee8cd5054e10d3d655a06330abd847b615ed8a1b668e3ac715671d4c13668a ++
      wordBlock 18 17 0x156f13a864eb195a560ba2335214d58539838e68a39b3939435634d5c1557657312bd40d750b5⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h7 : BetaIrreducible34Modes.m902.check models[3]! input7=true := by
  apply ModeRow.check_shared (columns := Suffix22121.fits)
  all_goals decide +kernel

theorem span902 : BetaIrreducible34Modes.m902.Ranked models[3]! BetaPrefixes.p33 4 12 :=
  ((((ModeRow.Ranked.leaf (j:=4) (ids:=BetaPrefixes.p33) input0 (by decide +kernel) h0).append (ModeRow.Ranked.leaf (j:=5) (ids:=BetaPrefixes.p33) input1 (by decide +kernel) h1)).append ((ModeRow.Ranked.leaf (j:=6) (ids:=BetaPrefixes.p33) input2 (by decide +kernel) h2).append (ModeRow.Ranked.leaf (j:=7) (ids:=BetaPrefixes.p33) input3 (by decide +kernel) h3))).append (((ModeRow.Ranked.leaf (j:=8) (ids:=BetaPrefixes.p33) input4 (by decide +kernel) h4).append (ModeRow.Ranked.leaf (j:=9) (ids:=BetaPrefixes.p33) input5 (by decide +kernel) h5)).append ((ModeRow.Ranked.leaf (j:=10) (ids:=BetaPrefixes.p33) input6 (by decide +kernel) h6).append (ModeRow.Ranked.leaf (j:=11) (ids:=BetaPrefixes.p33) input7 (by decide +kernel) h7))))


end Seven.GateBits.BetaIrreducible34Rows2
