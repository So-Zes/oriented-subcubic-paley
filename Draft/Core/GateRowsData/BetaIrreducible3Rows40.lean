module

public import Draft.Core.GateRowsData.Suffix32111
public import Draft.Core.GateRankedSpan
public import Draft.Core.GateRowsData.BetaIrreducible3Modes
public import Draft.Core.GateRowsData.BetaPrefixLists

@[expose] public section

/-! # Scalar-representative centre-word blocks -/

namespace Seven.GateBits.BetaIrreducible3Rows40

def input0 : Chunk := ⟨319,
      wordBlock 18 54 0xda52f5636da56f36260d6b43da20f6a85d948c91a523694e125d949807664859a86e6b5c9ae333226d49d35953d80776485971d2608598e333aa90e6a859738ea065a3396a066c1d9b2166ccacda0736a90cb98537414e10595318e1065851963469828c89a3ae1d45cf5374d5d4757710e38854d18eaa7634c⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h0 : BetaIrreducible3Modes.m3060.check models[3]! input0=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input1 : Chunk := ⟨320,
      wordBlock 18 60 0x1b6165394cc8bb362ece4ab53100f6883daa17650648d193246b9c8c0ba32a08f29652b094bda538497652601d989126485cc3bb3280cca8334a9cea875033d4a0352b0d5c4b5913d807766ca0eba4679a982166288d8a2032ee0e3a854f118e70659d1a32a3a819684e5a3396a065ab19b2166c8dcda0736a1cdca853841961439a28eba7671a ++
      wordBlock 18 5 0x35833d48db5636d644b6918⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h1 : BetaIrreducible3Modes.m3060.check models[3]! input1=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input2 : Chunk := ⟨321,
      wordBlock 18 60 0xf3a8524414b1852f61644c648d1a56c6b5c8c0ba34a98f096503394ac2601d992366a0b9a86e6a89cc89b3300d49d35300d4cc35903d644f6300d92376689da40b6b5c0eba45d74953465d7498a233046cc31b6103d9d6459731a32a3cc2968ce5ac196b465af19b0366cc2cdc0b5113d9c0832c60d30434e91530632268f3ab5133d4dd23aa9 ++
      wordBlock 18 9 0x531014cc06500173c852d61b3086ccacc8bb362e⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h2 : BetaIrreducible3Modes.m3060.check models[3]! input2=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input3 : Chunk := ⟨336,
      wordBlock 18 60 0xd6c4cb5282d6b4bdaa340ccd6b137650e19d39b28e99a3ad7132664ed85517354dd15616559d9601d5a161699acc0bb30adcc3bb3226cc99b3364cd2a73b61d49d352b0d846f615bd92376689da468baa92eba4d5104e181679aceaa762882d898b7aa3684cda3336e5136264d8b959735b037372acdd8751133903557715604ce79a575d3671a ++
      wordBlock 18 10 0x4f6b55270cd4a355103b034ed9d58d733066cd5873666⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h3 : BetaIrreducible3Modes.m3060.check models[3]! input3=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input4 : Chunk := ⟨337,
      wordBlock 18 59 0x355103b074ed85cd998bdaa39400e9023a86ceb5c4f09556565614159035807568405a16169025a6096b5ccd2a75300d640f615bd8c036485dad70b9a22eaa4bbac35344e1854e1816759cc2176103d9d64b6262dc08b7822dea8da3336c4cdb8439074e70239e08eb844d91936664d9b93761565cf36a155dc55c54d44cf5374d5dc75103⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h4 : BetaIrreducible3Modes.m3060.check models[3]! input4=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input5 : Chunk := ⟨338,
      wordBlock 18 57 0xec0d3b614baa12f6a8d63635ac4ea0b3ad7153445a56d6982cc0bb34a9cd50752b0d55075943d9217648dd9b28b9a22eaa4bae94e181514358d316759cc2173aa9d850f63082d8b8b782368ccdb8439e08eb844d91936664d9b95741560cd5c44575116c0d5b5316d5ccda8736a9cdd04e40d39c295943d8277670ad440f671a⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h5 : BetaIrreducible3Modes.m3060.check models[3]! input5=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input6 : Chunk := ⟨339,
      wordBlock 18 60 0x2f69765003b634b4e92f688d6b135e48dd943a408ea0b4c9195656559d9584058911678a5a10169025ad33302ecd2a752b0d644f6300d923766cada408b9a22eaa4d5104c11939a258d333046cc31b3aa9d554761032d8b8b7022de88da3336c0cdb1336e51362e4dd8558335b53336a9cdc0b5113d454f670239034e78a3ae315953d44cf56b1⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h6 : BetaIrreducible3Modes.m3060.check models[3]! input6=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input7 : Chunk := ⟨340,
      wordBlock 18 60 0x35a04da8158d70b5ad2f6a8d61637650e99a3ac2ceb5c4c0b93246549d1534455959567655b455850cc0bb3481d49135274d4a0356f1d640f6485d923769023534530465450d634c59e6b3085d850cb62e2dc08b7aa3684cdb0336c4cdb3339075362e4d91937415b0756c445b5116d4ccdcab3741d444f608d39c28eb9c5604f5133d8d33671a ++
      wordBlock 18 4 0x3b2173528d59d8b681⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h7 : BetaIrreducible3Modes.m3060.check models[3]! input7=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input8 : Chunk := ⟨341,
      wordBlock 18 59 0x350762ea04d6813b074ed8dcc19b36662f688d6363a468ea1b4f095534454dd1567658075678a5a1616a5cccc033481d55076300d9217691a2e688d1034e38939a258d333085d554761432d898b702368ccdb0336e50e41d4d9995833575116d445b5333702cdd075153d4d535681d8234e58d39e28eb8c55d455943575535751d9c2b671a⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h8 : BetaIrreducible3Modes.m3060.check models[3]! input8=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input9 : Chunk := ⟨342,
      wordBlock 18 59 0xed8d3b675392acd2873561cd99b63182d0b4b5282ed84ea1b3ad31561658075678a5a46969825a66b302ecc1bb34a9ced875280d8077611bd9214b9a22eaa530464e38939a258d31679acc2173aa9d5544b62e2de08b7a23684d36464d999366e5b0756d4ccdd875113d4d50e58539634e78a3ae7157515604d595357550e79ad8217671a⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h9 : BetaIrreducible3Modes.m3060.check models[3]! input9=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input10 : Chunk := ⟨343,
      wordBlock 18 60 0x3b274b6a935a04ed85564ccbaa12f688eb4c4c1b95656559d956f156141695bcd2a75330d550756d1d5bc75913d650f615bd9217648dda40b691a2e688baa935344e1854c11939a258d316759cc2173aa9d850f63082de08b7a236c0cdb1336cccdb843ae1136464d999366e4dd055d445b51336a1d444f5681d82355943d44cce71ad440f634c ++
      wordBlock 18 1 0xec8d⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h10 : BetaIrreducible3Modes.m3060.check models[3]! input10=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input11 : Chunk := ⟨344,
      wordBlock 18 59 0xbda52da04d6813b63537a22f688dd943a82d3c2d54d1156f158d11678a5a56f34a9d4ac35541d9217648dda468b9a22eaa4bae93534538e24e689514358d333085ceaa75551d850f63082d8b8b7022de88da3336c0d362e4dd0558335b5116d5ccdaa73702cdd073761d4d53635c39034e78a3ae3157515650d5953d8277670a39c6b5103⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h11 : BetaIrreducible3Modes.m3060.check models[3]! input11=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input12 : Chunk := ⟨345,
      wordBlock 18 60 0xd940355103b634ed9dcd918b5ad2f688bdaa3a668ea1b549d1565656101624459e2968c25ad33302eccb9b5274d4cc356f1d640f5953d846f6300d9b2b6b4c2e688d1033554530464e38939a258d31679acc11b30c6d840cb62e2dc08b7a23684cdb0336c4cdb3339c09362e4dd855c445b0756d4cd454ce78a3ae31595357553513339e6b671a ++
      wordBlock 18 2 0xcd4a35656⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h12 : BetaIrreducible3Modes.m3060.check models[3]! input12=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input13 : Chunk := ⟨346,
      wordBlock 18 60 0x2da04da813b6773066cd998b5ad2f6a8e99a3ac2ceb5c4c0b93c2d54d115374559d95d945807568585a66b302ecd2075300d55076300d9217648dda468bbac35441386058d31679acc2176143d8c20b6262d8b8b7022dea8da13368ccdb0339075362e4d9993741560cd5d445b5116d5ccdcab3741d444f568155dc55813d8277670a571d3634c ++
      wordBlock 18 2 0x3b2175510⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h13 : BetaIrreducible3Modes.m3060.check models[3]! input13=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input14 : Chunk := ⟨347,
      wordBlock 18 60 0xd41db567636d50ed853b6373026cd2873561cd99b366ed55c4ea1b3ad31563658075681b5a56d6982cc1bb3226cd2a73b61d49d35280d52075953d856f6485dad30baa935344e1854e38939a258d333085d9d64b6262de08b7aa368ccdb8436e50e41d3ae1136464d999366e5b5333681cda87515339635575155dc55953575535374575d36085⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h14 : BetaIrreducible3Modes.m3060.check models[3]! input14=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input15 : Chunk := ⟨348,
      wordBlock 18 60 0xccca334a1cd99b392ad8034b5282f6a8d6b13644ce91a3a82d302e4f4a93da25491156365807562445a101691a5a609699acc0bb34a9cea875033d491352b0d5c4b6244d9217648dd9b28b9a22eaa4bae935440e1854e181679acc2173aa92d8b8b7822de88da3336e11362e4d9193666560cd5c445b03736a9d8234e40d5604ce71ad8217671a ++
      wordBlock 18 5 0xed853b675326e59e0b322e⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h15 : BetaIrreducible3Modes.m3060.check models[3]! input15=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input16 : Chunk := ⟨349,
      wordBlock 18 60 0x3b034ec1dcd998d63635ac4ea0b3a86ceb5c4c919537455959567656101585059b2968405a16169025a56f302ecd2a75300d644f615bd92376b5c2eaa4bae93534530464e1816759cc11b30c6ceaa76103d8a2367592d898b702368ccdb0336c4cdb3339074e7024d8b936464dd8558335b0356c1dcdaa73702d444f670255dc75133d4dd356b1 ++
      wordBlock 18 4 0x2f094e6893aa24b6a9⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h16 : BetaIrreducible3Modes.m3060.check models[3]! input16=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

theorem span3060 : BetaIrreducible3Modes.m3060.Ranked models[3]! BetaPrefixes.p331 119 136 :=
  (((((ModeRow.Ranked.leaf (j:=119) (ids:=BetaPrefixes.p331) input0 (by decide +kernel) h0).append (ModeRow.Ranked.leaf (j:=120) (ids:=BetaPrefixes.p331) input1 (by decide +kernel) h1)).append ((ModeRow.Ranked.leaf (j:=121) (ids:=BetaPrefixes.p331) input2 (by decide +kernel) h2).append (ModeRow.Ranked.leaf (j:=122) (ids:=BetaPrefixes.p331) input3 (by decide +kernel) h3))).append (((ModeRow.Ranked.leaf (j:=123) (ids:=BetaPrefixes.p331) input4 (by decide +kernel) h4).append (ModeRow.Ranked.leaf (j:=124) (ids:=BetaPrefixes.p331) input5 (by decide +kernel) h5)).append ((ModeRow.Ranked.leaf (j:=125) (ids:=BetaPrefixes.p331) input6 (by decide +kernel) h6).append (ModeRow.Ranked.leaf (j:=126) (ids:=BetaPrefixes.p331) input7 (by decide +kernel) h7)))).append ((((ModeRow.Ranked.leaf (j:=127) (ids:=BetaPrefixes.p331) input8 (by decide +kernel) h8).append (ModeRow.Ranked.leaf (j:=128) (ids:=BetaPrefixes.p331) input9 (by decide +kernel) h9)).append ((ModeRow.Ranked.leaf (j:=129) (ids:=BetaPrefixes.p331) input10 (by decide +kernel) h10).append (ModeRow.Ranked.leaf (j:=130) (ids:=BetaPrefixes.p331) input11 (by decide +kernel) h11))).append (((ModeRow.Ranked.leaf (j:=131) (ids:=BetaPrefixes.p331) input12 (by decide +kernel) h12).append (ModeRow.Ranked.leaf (j:=132) (ids:=BetaPrefixes.p331) input13 (by decide +kernel) h13)).append ((ModeRow.Ranked.leaf (j:=133) (ids:=BetaPrefixes.p331) input14 (by decide +kernel) h14).append ((ModeRow.Ranked.leaf (j:=134) (ids:=BetaPrefixes.p331) input15 (by decide +kernel) h15).append (ModeRow.Ranked.leaf (j:=135) (ids:=BetaPrefixes.p331) input16 (by decide +kernel) h16))))))


end Seven.GateBits.BetaIrreducible3Rows40
