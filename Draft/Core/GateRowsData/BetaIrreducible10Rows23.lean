module

public import Draft.Core.GateRowsData.Suffix311111
public import Draft.Core.GateRankedSpan
public import Draft.Core.GateRowsData.BetaIrreducible10Modes
public import Draft.Core.GateRowsData.BetaPrefixLists

@[expose] public section

/-! # Scalar-representative centre-word blocks -/

namespace Seven.GateBits.BetaIrreducible10Rows23

def input0 : Chunk := ⟨310,
      wordBlock 18 60 0x1552c55841630459431654c595b17650636418e9464c91952c655c196106585196b4695b8c0ba32808ca16342e8d20634a98ea063aa18eb263c2d8f2a250f195b465a1b968ce5a8996b46648d9a86e6a899b0766c2dcca173364cd2073689cdd8750b1d45675344d52075689d5ac75903d644f608dd8c036485d95336685d9a24654c98a17668d ++
      wordBlock 18 55 0x3692b17572501e9435834f60dbd8535c1531854f61557056d616d6c5b631a52e32358d8da36f68eb063af1943da56d695bda5a0b9684e6a0bcd2a33561ce20338a9d45475354d4d73554cd6c0f5b13d6d8f62add940f654bd957366adda4036903dad2c33a50d31834ce0d58435ad0e3043b6114dd0538414e5054c1⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h0 : BetaIrreducible10Modes.m2550.check models[3]! input0=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input1 : Chunk := ⟨311,
      wordBlock 18 60 0x155245794163585d9418e8865491963465ad19b2868d21a608699a1ab286b5c8c0ba32268c8ba32368cb1a32e28cb9a342e8d2063a818ea863ae18eb8a3ce194a0256f196a06601d98b0a648599a3666ca9aa273161cca033681cda273761ce40b5159d4c035481d5c435749d5d535774d82376280d8c6b6485d92376685da40a3ca9973476302 ++
      wordBlock 18 53 0x2541e16e705d4417572501e9435a52161531858c616d705b6416e50639a1b5706d648ebc650f694b1a52d695b5a56f6980b6641d9b3ab30b1cda8736b1cddc75151d5d135764d6d7364add9ab76918dac0832c60cbd833aa0d31834ce0d58435ad0e60839aa0ed843ba20f5843da20f6a852f61530454c9⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h1 : BetaIrreducible10Modes.m2550.check models[3]! input1=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input2 : Chunk := ⟨312,
      wordBlock 18 60 0x1530455431552458f11650c595316648638218e8864c919524654b19b2868c21a328695b1a61632268c8ba32368ca0232c68ea063aa18f2b63cd2940ce52f29686e5a8196a265ad19704e5cd29807662c299b2a6a899b2166c8d9b2b730adcc4ab3481cdc0b3712ce2073b61d444f511bd456f5503d640f5913d82b76280d9a2033a2d846b6302 ++
      wordBlock 18 52 0x1756f551bd8cab6b030d3c436f61556c56d615bd85b5b16d8c5d5318e68655b1a6b636368ebc63c258f29652c694b5a56d69708e66889a82e6a809b0566ca5cd5875489d646f5b13d92036503d9527654bdac636b4bdad6432c60cb9832f60d30434e90d50435610e31839820e6a83b610f68852f6⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h2 : BetaIrreducible10Modes.m2550.check models[3]! input2=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input3 : Chunk := ⟨313,
      wordBlock 18 60 0x1530454f11552c57941650c595317650634418d90638418e9064c91952c66ca1ab286b4c8c0ba32268c8ba32368cb1a32e68e89a3a818ea863c818f3463cd28f3863cea9686e5a8196b265ad196bc666ca9a86e6a889b32b3364cd2a73681cdc4b5113d45735174d4d135481d540f5774d62075903d644f611bd85336303d9c0b6b1a8f2a66aca ++
      wordBlock 18 46 0xd8caf652b19e0867aa980ae66c20db283ace14d70555b1950c6daa8c3da3af694b1a52d69684e5ad69ab0a6ceacd20336a1cdac7372ad92236500d940f654bd9d936900da40f691b0cb1832f60d3a435410d58438c10e3443b610ee883da214bd8534314e105394⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h3 : BetaIrreducible10Modes.m2550.check models[3]! input3=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input4 : Chunk := ⟨314,
      wordBlock 18 60 0x18d7063a51963465ad19b2868c21a56c69851ad7232808ca163aa18eb2a3ae18eb8a3c2d8f2a23cd18f38a503395b465a899704e601d988766485992366c1d9b0b66c8d9b2b730adcc4ab3280cca173364cdaa73712d444f511bd456f5173d4d135374d5a2756b1d5d535903d644f608dd8c036364d92176689d9c0b6712dac68654c98a166aca ++
      wordBlock 18 53 0x3ac10ebc4559c0d694535c155705b948c89632358db2a36d28dbc63ac18eb0a3af18ebca3c258f3065c1b9708e6cc2cd21736b1cdccb3771ce2175500d6d335b5cd852f64adda2376b0a0ce9435ad0e34839920e6a83b610ee883d6114d90537414e10539414e90558415e5059431654c595b176506344⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h4 : BetaIrreducible10Modes.m2550.check models[3]! input4=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input5 : Chunk := ⟨315,
      wordBlock 18 60 0x166485d9418d10636418e1063a51952c655c19614658d196b065ad19b2868c21a32869591a56e32268c8da32808ca1632c28cb1a32e68ea063c2d8f2a2523694bda5a1b96b265ad196bc662c29a86e6a899b0b66c8d9b2b73280cd20734a9cdc4b3881ced875344d4d935374d52075503d5c435903d644f631ad8d936485d92376688d9c0a6285 ++
      wordBlock 18 44 0x1a3ab5b5314d70555c15b585b638d8da3af18f09652c6950ce5a0b9684e6a0b9b05736a8cdcab535cd5ac35b03d6d8f62a5d92b7654b0cb1832f60ce9434c10d32434e90d58435ad0e31839820e64839aa0ed84538414e5054f11561058d61650c595b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h5 : BetaIrreducible10Modes.m2550.check models[3]! input5=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input6 : Chunk := ⟨316,
      wordBlock 18 60 0x1532455431552c56d11630459431654c595b1765064c919614658d196b466ca1a564695b1ab286b5c8c0ba34a98ea063aa18eb8a3c818f34a50f195b4656f19686e5a3396a065ac998076648d99a366a889b32b3481cda073689cdc4b3761ce2075159d540f5681d5a2756b1d5d535774d640f5913d827760add9a176689d9c4a3ca9973466aca ++
      wordBlock 18 60 0x17612501e9435b551b0d3d836f60e3c454c616d7069431b5706d648d8da36818eb063af1943da56d695bda5a0b9684e5a2396a66641d99a166a989b30a6ceacc28730b1cd2033561cda873771ce2035151d5d135764d6c4f5b5cd92b76503d952f66adda4036903da4636b640d31834ce0d50435610d6b438c10e3443b610ee883d610f6883daa ++
      wordBlock 18 2 0x16e705d5c⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h6 : BetaIrreducible10Modes.m2550.check models[3]! input6=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input7 : Chunk := ⟨317,
      wordBlock 18 60 0x1a60869951ab286b4c1ad7232268c8ba32368cb1a32e68ea063aa18f2063cd18f3865033948da528094bca56d196a065a8996b465c1398076628098b0a66ca9b0766c2d9b2166c8d9b2b66ccacc4ab3280cda0736a9cdc4b3761d444f511bd44cf515bd5a0756b1d5c435749d5d335754d5dd360add9a236689d9c0a5cd19ab2b3302d8c0b674c ++
      wordBlock 18 54 0x16e705d44175705d849485a5616cc2d7632a163185b5c16e50639218e6869ad8da263af194b1a568995b5a56f69730666889ab0a6c259b27736a1cdac73771d5d13591bd6d73614bd9c43688ddac2832c60cb9832f60e31839820e6a83b610f5843da20f6a852f61635859431656c59921765063a219b28695b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h7 : BetaIrreducible10Modes.m2550.check models[3]! input7=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

theorem span2550 : BetaIrreducible10Modes.m2550.Ranked models[3]! BetaPrefixes.p331 110 118 :=
  ((((ModeRow.Ranked.leaf (j:=110) (ids:=BetaPrefixes.p331) input0 (by decide +kernel) h0).append (ModeRow.Ranked.leaf (j:=111) (ids:=BetaPrefixes.p331) input1 (by decide +kernel) h1)).append ((ModeRow.Ranked.leaf (j:=112) (ids:=BetaPrefixes.p331) input2 (by decide +kernel) h2).append (ModeRow.Ranked.leaf (j:=113) (ids:=BetaPrefixes.p331) input3 (by decide +kernel) h3))).append (((ModeRow.Ranked.leaf (j:=114) (ids:=BetaPrefixes.p331) input4 (by decide +kernel) h4).append (ModeRow.Ranked.leaf (j:=115) (ids:=BetaPrefixes.p331) input5 (by decide +kernel) h5)).append ((ModeRow.Ranked.leaf (j:=116) (ids:=BetaPrefixes.p331) input6 (by decide +kernel) h6).append (ModeRow.Ranked.leaf (j:=117) (ids:=BetaPrefixes.p331) input7 (by decide +kernel) h7))))


end Seven.GateBits.BetaIrreducible10Rows23
