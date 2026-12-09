module

public import Draft.Core.GateRowsData.Suffix311111
public import Draft.Core.GateRankedSpan
public import Draft.Core.GateRowsData.BetaIrreducible24Modes
public import Draft.Core.GateRowsData.BetaPrefixLists

@[expose] public section

/-! # Scalar-representative centre-word blocks -/

namespace Seven.GateBits.BetaIrreducible24Rows4

def input0 : Chunk := ⟨0,
      wordBlock 18 60 0x25e489a1b28074a11d29414a5ad298d4a6f12a870ab1b2ae8cada5300ccc42d316acc5ad318c4c63631e48cb4b440b9115e45b59181e4656d1c2a470b51d64480d528194a0752c644b5912da5501cd4631518d9474e5256d4b4b530ae10ae84bda16d686d721c2a87356201d880d62235888da2a1b8a8724232908ce4ac992d2c9a1c498c61c2c ++
      wordBlock 18 60 0x26e89236349d3244ce9334499922664c9a1a29204a48d29334a81d2a474aa1e31224c9923264cca8932b25136645c491912466491daa48d912366498d14233509cd49025244949135264949935364a12448491a126684d9a142e852ba1d6488992226688d9224cd8ad922c6490a1a44899132644cd92b3a4c29932a4901e250b0942e25b589712 ++
      wordBlock 18 1 0x9995⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h0 : BetaIrreducible24Modes.m3244.check models[3]! input0=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input1 : Chunk := ⟨1,
      wordBlock 18 60 0x25e5099902686c9b1e26e90a5ad298d8a9182a86cab182ae80aba42b694c02b300ccc42b31220c4c8318d8c6ca31bc8cb4b44579163645b5917164656d1990476b120754898126754a06d29184b191407352109484352d2d4c2b8687a1ca88734a226088bda23a08a86e2a1c8b1964033908ce4236913224ac892d2e4c2b9334895a8870b242f0 ++
      wordBlock 18 56 0x2a078c88048571230050c014d108b58c942b26078a48529234a4c831234c7903206cc99044d91136645c491c6247449236448d99263449d39295e508cd427351c49490052441491a526414d12849821366850ba1c2b888ce226688a162364893222b648b1922d6490902442b912b646c893340942c250b89500256b09790⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h1 : BetaIrreducible24Modes.m3244.check models[3]! input1=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input2 : Chunk := ⟨3,
      wordBlock 18 60 0x26c789ba428074a42d29400a5a9298d4a6362a460ab182ae90c42d31320c500318d8c6ca31bc8c79244079102e459d916d645c59184046341191046461195a46d712260499d927494a10129184a5652c604b5914270518c5467051b294842530b610ae848da128686d721cad873421cd28735620f5888da226089bc64cd22a86526318735242f0 ++
      wordBlock 18 60 0x26078999229214a48d2a074c48931234c4c931b20c79132648ca8944d911712460751992471811d62476a9223548d912a60508d948d052401490252441491252d254d125364a1260876aa242d8923624c88932624cd8a87a2ac88ab322d64903d64235910b644899132644cd91b2246c9930a64d92240b8911e250b895ac25e489794268789b18 ++
      wordBlock 18 4 0x2a2149ba232a3a40f1⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h2 : BetaIrreducible24Modes.m3244.check models[3]! input2=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input3 : Chunk := ⟨7,
      wordBlock 18 60 0x256b095ad25e50999026c789ba4276b0a50029404a5ad2a460ab182ac6caba02ae90ada531220c5ad31bc8ca8b32d2d167645c5919104656d1990476b1226048d81267549d2529594a56d2b594b585427051d25495b84a02128484bda14a885b5a1cd28898222f688d822c658b2b642f29132246f292b224cab256a097164a5612c6590bc24a8b ++
      wordBlock 18 57 0xc99550c0e24ce91114c88344c1a244529214a48929234a5482aa24c4ab31c44c9123244cc99032a24cb49336a1126644d811c62474492dad51c494902524414912524694990533494dad8491a12608499213a0869921c648899a227488a1224898923624c889bc22a648aa322b60903ca424091226448d92d6e4cd0244789500⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h3 : BetaIrreducible24Modes.m3244.check models[3]! input3=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input4 : Chunk := ⟨8,
      wordBlock 18 60 0x25c40979225e509a1e26c6c9ba428074a42d29404a635298d8a6f12a460ab182ae90c42d31220c500316a4c6f232a2ccb1b4407916d646441195a4656d1b5c48075203548d81263549d25281d4b581463651bc9474851d25495b52d2e102e848da128085b5a1cd2873562235888da22f489bc62c2d908da448892b264ca893349295851d2a1cd4 ++
      wordBlock 18 50 0x29b314991903c64cd126078999229200a48d29334a81d2a878c71031e44c9103244cc99232a24cac944d811364466491cd2475811d62476a922354ad8142365240d49135364a1360850ba1daa8932624cd8a87a2acc8ad822ba48b59240f590bd644c9913364c29240b894a8256b096d6⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h4 : BetaIrreducible24Modes.m3244.check models[3]! input4=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input5 : Chunk := ⟨10,
      wordBlock 18 60 0x29404a505296b4a6362a460aa1c2ac60ab612ae8cada5300ccc1ab31220c500316acc79232a2ccb1b4407916764607919104656d1c2a47591201d480d52360498d5267649d25281d4ad652c644b5812da5519d9474951d39481b52d2e102e8686e1c2a870b61ca8880762235888da2a1c8ad664033908ca423392a249a1c4a5614632870b24c2a ++
      wordBlock 18 60 0x2664c9a1a27440a48029220a81d2aa24c42e31c40c71132440c99332a24cb4944d99171245e491912466491d60476a92366498d14233509cd49025244d49938491a126684d821366850ba1d6488992226688d9223668ad922c648b5924235910ae442d91226468993648901e250b0942e252a09500256b4971025e489910264609a1e28474a500 ++
      wordBlock 18 6 0x8911a14463220e2c63910b89992⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h5 : BetaIrreducible24Modes.m3244.check models[3]! input5=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input6 : Chunk := ⟨14,
      wordBlock 18 60 0x440b9167645b59195b470a91c2d47591201d499d928194a075295b4a8652c644b5912da5518c546765210d4b4b530ad4daa64079915e666499993668719a6468075a11d6a865aa646ae8dada5700cdc1ad7210dc9927264dcb4ba40ba90aea446e96d6a70b29d15a8076a073a81daa11ba9416ac64ab696c4c9498c54632642b9c073a8476c073 ++
      wordBlock 18 60 0x500c54ac966e89a8466a579c03145c491912466491a1e476a922644a98d2a644b18d4233530a59266652b9995e666559b5e68999a3a5696b5a8856a475a95b6a871aa66716b5c95ba42b69444a54169712a644a9c2aa81d2a489a9236a4adab2b6adadb02b6c0aeb03c6c273b09dac42bb1226c48db12b6c503b16aec6f1b240ac913b246ecdad ++
      wordBlock 18 3 0x1a54c69119c54e⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h6 : BetaIrreducible24Modes.m3244.check models[3]! input6=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

theorem span3244 : BetaIrreducible24Modes.m3244.Ranked models[3]! BetaPrefixes.p331 0 7 :=
  (((ModeRow.Ranked.leaf (j:=0) (ids:=BetaPrefixes.p331) input0 (by decide +kernel) h0).append ((ModeRow.Ranked.leaf (j:=1) (ids:=BetaPrefixes.p331) input1 (by decide +kernel) h1).append (ModeRow.Ranked.leaf (j:=2) (ids:=BetaPrefixes.p331) input2 (by decide +kernel) h2))).append (((ModeRow.Ranked.leaf (j:=3) (ids:=BetaPrefixes.p331) input3 (by decide +kernel) h3).append (ModeRow.Ranked.leaf (j:=4) (ids:=BetaPrefixes.p331) input4 (by decide +kernel) h4)).append ((ModeRow.Ranked.leaf (j:=5) (ids:=BetaPrefixes.p331) input5 (by decide +kernel) h5).append (ModeRow.Ranked.leaf (j:=6) (ids:=BetaPrefixes.p331) input6 (by decide +kernel) h6))))


end Seven.GateBits.BetaIrreducible24Rows4
