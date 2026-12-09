module

public import Draft.Core.GateRowsData.Suffix21211
public import Draft.Core.GateRowsData.Suffix31211
public import Draft.Core.GateRankedSpan
public import Draft.Core.GateRowsData.AlphaIrreducible2Modes
public import Draft.Core.GateRowsData.AlphaPrefixLists

@[expose] public section

/-! # Scalar-representative centre-word blocks -/

namespace Seven.GateBits.AlphaIrreducible2Rows8

def input0 : Chunk := ⟨60,
      wordBlock 15 42 0x1cc9ba8bce659d2b3b938a372c4e58ee195c35ba658b23167661ecd3ce2228675d1ac22b858f354e7626356e20ddd1d0f5a9915416e6add15c1578a1b34730867344eeae881d4d1c20b8a2338d675a⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h0 : AlphaIrreducible2Modes.m389.check models[1]! input0=true := by
  apply ModeRow.check_shared (columns := Suffix21211.fits)
  all_goals decide +kernel

def input1 : Chunk := ⟨61,
      wordBlock 15 43 0x14359cc9bb1977195406e6a5d14bb598a8319a6366c6e99acb3a8e772630ce589cb1d0c3ba65851a8675cccba35858f15666a9cec4e20dd463ba3a991857b3a730837756eeb2a68d511b9e98a231466719⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h1 : AlphaIrreducible2Modes.m389.check models[1]! input1=true := by
  apply ModeRow.check_shared (columns := Suffix21211.fits)
  all_goals decide +kernel

def input2 : Chunk := ⟨62,
      wordBlock 15 39 0x15215c51b962b86570d58cab888aa33746b0b1e2acc6219aa73b131ab7106ea31dd1d0f5aa0b7357055e3606106c215cd13aac77575446e795cf5c107840f082e288c5198d2338d6759⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h2 : AlphaIrreducible2Modes.m389.check models[1]! input2=true := by
  apply ModeRow.check_shared (columns := Suffix21211.fits)
  all_goals decide +kernel

def input3 : Chunk := ⟨70,
      wordBlock 15 47 0xc2d5cc9ba6176b2ee32a14d469ba5976b311a6334c6cd9a2b35967727144e589cb1ba69b86974d31865d1ac22b858f3b130756356e20ddd1d075a88b5416e8ae11ec2bd8c19841b0857556eeae822d515c1078d3b38f675e⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h3 : AlphaIrreducible2Modes.m389.check models[1]! input3=true := by
  apply ModeRow.check_shared (columns := Suffix21211.fits)
  all_goals decide +kernel

def input4 : Chunk := ⟨71,
      wordBlock 15 38 0x2ed15dacc5098ad33993186ab2170d730f388874e9746b08ae2acc620c1d58d5b9907518ee8e83ad11ea88b5416e8ae11ec6c0c215c3039a37558eeb28835510b8e9841b1466348⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h4 : AlphaIrreducible2Modes.m389.check models[1]! input4=true := by
  apply ModeRow.check_shared (columns := Suffix21211.fits)
  all_goals decide +kernel

def input5 : Chunk := ⟨72,
      wordBlock 15 36 0xaa1176b315a396374575642acadc35ba6b98658cab888c2c78ab318830757086e641d31ba8ca88b5416e8ae360ce9cc119842b8607340eab2822dc74c5118d333ace75e⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h5 : AlphaIrreducible2Modes.m389.check models[1]! input5=true := by
  apply ModeRow.check_shared (columns := Suffix21211.fits)
  all_goals decide +kernel

def input6 : Chunk := ⟨73,
      wordBlock 15 39 0x15422e965da2c6cd8dd335938a272c4e8a6ac85c32ba6585171875519ba358c43354b0757320ea3288f5445c23d857b1836711ce9cc119cd03aaca08b5442a88dc75c5198d3338d675a⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h6 : AlphaIrreducible2Modes.m389.check models[1]! input6=true := by
  apply ModeRow.check_shared (columns := Suffix21211.fits)
  all_goals decide +kernel

def input7 : Chunk := ⟨74,
      wordBlock 15 42 0x185ad441aa1185d739967727452e8add34ba6ba8a15642e195d32ba6b8c3aa305d1ac22b8c433b130ab7086e20dcc83a63a23d5416e8ae0abc23d8c19842b86070c6e681cd13aaba08754571a46759⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h7 : AlphaIrreducible2Modes.m389.check models[1]! input7=true := by
  apply ModeRow.check_shared (columns := Suffix21211.fits)
  all_goals decide +kernel

def input8 : Chunk := ⟨75,
      wordBlock 15 42 0x2e86307372b4e64ddc65441aa037452ed66284cee4c619cb15450b86974cb0a1e30ea8c1746b0b1e2accd539d898d5b8437518ee8e88f6306ce22c10dc31baa97559410e881d511c5198d2338f675a⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h8 : AlphaIrreducible2Modes.m389.check models[1]! input8=true := by
  apply ModeRow.check_shared (columns := Suffix21211.fits)
  all_goals decide +kernel

def input9 : Chunk := ⟨76,
      wordBlock 15 38 0x2a845595b86b74d5c443a74aa33746b18866a9cec4c1d5855b8837320ea3283ad445aa0b7457055e360ce22c215c3039a07558eeb2a88dc74c107840f082e288c5198d3338d6759⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h9 : AlphaIrreducible2Modes.m389.check models[1]! input9=true := by
  apply ModeRow.check_shared (columns := Suffix21211.fits)
  all_goals decide +kernel

def input10 : Chunk := ⟨0,
      wordBlock 15 40 0x2b0a5b38b7aa91a5286b4556cac274858d298e5b1cdab29a2a68a1a62c43950c50a4a8296352e2a6e8d31aa74e5034b0ae11a4a8e99aa5654b0c9bab4c329d794b1ac32851d0b3a515ccf5⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h10 : AlphaIrreducible2Modes.m391.check models[1]! input10=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input11 : Chunk := ⟨1,
      wordBlock 15 46 0x21d59585528cb1b213a42c594c72d79411296653445e88d81a6465a9908ae16acc852a0a58c8d0f1ba34c649d3940d284652bcb0b214342f5951d30b0a8a95952c345878b8d1a2b34586ead30f2c3458e90a3a1674c34⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h11 : AlphaIrreducible2Modes.m391.check models[1]! input11=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input12 : Chunk := ⟨3,
      wordBlock 15 41 0x435e2d1c5bd54a34b4c9b44534541129a299e25e894a72d4c2a0a58d4d0c9b1a374498d533a274c4e9ca1194af2c2c846528666164ca999a25654b0f171a345298693af2c32851d28a6554cc34⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h12 : AlphaIrreducible2Modes.m391.check models[1]! input12=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input13 : Chunk := ⟨7,
      wordBlock 15 42 0xbd12646529cb53216acad1990a540ca8295ab2c646864dd1a6324e9ca10d423295e58590a1614342f5943330b266a95152b2a5868b8d1a2937569d79431a963586ab1d214742ce94532aa661a4cf5⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h13 : AlphaIrreducible2Modes.m391.check models[1]! input13=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input14 : Chunk := ⟨8,
      wordBlock 15 44 0x2d1cb68a5064a9996993688ac9ccf12b465e88d81a6465a992b44a8195052b5658d0b1a9a1934346c68dd126344ce89d313a728435859286a614ccd12a2a5654b0f1a2c375698693af28635864b0d2515cc32⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h14 : AlphaIrreducible2Modes.m391.check models[1]! input14=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input15 : Chunk := ⟨10,
      wordBlock 15 56 0x96b929b25789b5e520aa45548d29435a2ab6556d5c24684e90b1a54ccb5e96c730566d1cdab28225344ac9a8225344b1ce106434c283268d0d81a8295064a0d610f422c950d2b4660d4c852852540cad59a193746a10d631ca8e959d3354dd5a963851d0b3a515caa9⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h15 : AlphaIrreducible2Modes.m391.check models[1]! input15=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input16 : Chunk := ⟨14,
      wordBlock 15 49 0x168d5a650d78a42954e2b0a6870da6260e5234a50e14242c686c728725af4ce2586708321a6434e2e0c68d13234c852a0c5e54d0f26754e9ca10d615ac625ac708d250f4a8c98565654b0f171e345668b0dd6275e50c6b1d65164cf2⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h16 : AlphaIrreducible2Modes.m391.check models[1]! input16=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input17 : Chunk := ⟨15,
      wordBlock 15 43 0x133c0a1a15a02f4068d0d832646529cb53216815ac2e205e40d0f26724e9ca079423295e5858b18211a428585e5287a5464c2c99a05440ac815952c3c5c68d159bac4ebca18961a2c7485190b22515caac⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h17 : AlphaIrreducible2Modes.m391.check models[1]! input17=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input18 : Chunk := ⟨16,
      wordBlock 15 43 0x5538ac2971635906d8d48829435a210914dd4420c996a50d1323282b5a9908b215642d095a05418ad61795374099d53a7284358c10a165644c2c99593340ac815952c3c9d79431a9635868b1d2144428c⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h18 : AlphaIrreducible2Modes.m391.check models[1]! input18=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input19 : Chunk := ⟨17,
      wordBlock 15 47 0x13650a4295852d105bc8d061b8c4c1ca4414a342c687413388a8b2966283c5e80bd62645529cb53210f42d02a0c5c40bc81b1a4ce89d313a7281e508ca5796162c62951930b0aca971a50c4b0d214442c894592ab261a4cf2⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h19 : AlphaIrreducible2Modes.m391.check models[1]! input19=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input20 : Chunk := ⟨18,
      wordBlock 15 50 0x264e94332d105c58b99178835906c20db1a60e4de4a4194882d95858d288e6caa65a52ccb0ce1a715a02e0c5e8132342d095a13214a15971037409d39423295e58c4b18d6b1c2f2959130acac8161e2e345c78d15a61e50c6b1ca1444cf2⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h20 : AlphaIrreducible2Modes.m391.check models[1]! input20=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input21 : Chunk := ⟨19,
      wordBlock 15 47 0x5e11419c2d62d185cc9306291052870b1a1b1cb5e96c73388dd4265a4eb90d30ad017ac360ca0ad6a6421e84572b425791634343c6e81339274c5086b0b16314a88985932b0a8815902e3468b0dd6286052c72ab261a4cf2⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h21 : AlphaIrreducible2Modes.m391.check models[1]! input21=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input22 : Chunk := ⟨20,
      wordBlock 15 52 0x2f086b88a6415852de46830da6260c5234a50d6884245856b0e8250e4a6295c5328132d2c3384190d30ad01a344c592bc8a1615ac2c6899c933a274c585708d2142cc2b985932b266815102b205654b8d1a2c3758a1894b1ac74851128b25564c34⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h22 : AlphaIrreducible2Modes.m391.check models[1]! input22=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input23 : Chunk := ⟨21,
      wordBlock 15 44 0x2b0a6b20db19b88528d32d4b8317a04c8ca5396a6421e85590b425684c85285656b0b881ba04ce4a0796162c6084690bca5444ac899593340a8815902b2a5878b8d171e4c3c9d7943129635868b1d21464a2b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h23 : AlphaIrreducible2Modes.m391.check models[1]! input23=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input24 : Chunk := ⟨22,
      wordBlock 15 46 0x252195852d186d31488294396992d8e67115162c389d7255415a05056b5325684af2991850aca83163436346e8131a26754e989d396162c6295112b2265615102b205654b0f1a2c375898793af286052c6b1d261a4cf2⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h24 : AlphaIrreducible2Modes.m391.check models[1]! input24=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input25 : Chunk := ⟨23,
      wordBlock 15 44 0x2f505a214a1a9468741338a6b1961c58665c18bd01a344c8ca0ad4a72d4c843d0b426429790363499c940f2845508ca5796162c6285e52a32615ccac2c3c68b0dd6261e4ebca58d61a2c7485910b3a61a4cf2⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h25 : AlphaIrreducible2Modes.m391.check models[1]! input25=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input26 : Chunk := ⟨24,
      wordBlock 15 53 0x153086e8b4ca53642d629105320a841588359c6e31488291a5286b1556cac27485090b1a50e4a6095412d7a6ca9ba858670d30ad01a34360d0ab25684c8528566878dd02843508ab0ad631ad638469287a56415102b2068b0dd62862859d28ae5164cf2⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h26 : AlphaIrreducible2Modes.m391.check models[1]! input26=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input27 : Chunk := ⟨25,
      wordBlock 15 50 0xa6415852b505bc8da71b634c18b442111c2c6874128725314ca099c499693ae4cb52b406c193162662588ab53210f4af2990b3320ad61634343c6c6933926744e98b0b16304234850b2b3a66815102b205654dd62c3458e928ae5564cf2⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h27 : AlphaIrreducible2Modes.m391.check models[1]! input27=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input28 : Chunk := ⟨26,
      wordBlock 15 48 0x29905614ac617164c1ca4694a1a9955a2109821d0151658670830a0f14342b405c19323282b5a9908b215642d0991850b0ad617954cea9d39421ac2c58c508d2142cc2b99593340ac8161e2e3c9d794b1ac3458e90a221644cf2⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h28 : AlphaIrreducible2Modes.m391.check models[1]! input28=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input29 : Chunk := ⟨27,
      wordBlock 15 50 0xaa715852d905bc8bc41b4c36c698394832910528d088e14242c6874128725a74b5e96c6a680d1a1b064cc4a1ca11642d094685418b8817902f2a6c79339274e503ca1194af423485e45878b8d1a2c37589d79431428c859128ae5164aac⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h29 : AlphaIrreducible2Modes.m391.check models[1]! input29=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

theorem span389 : AlphaIrreducible2Modes.m389.Ranked models[1]! AlphaPrefixes.p32 24 34 :=
  ((((ModeRow.Ranked.leaf (j:=24) (ids:=AlphaPrefixes.p32) input0 (by decide +kernel) h0).append (ModeRow.Ranked.leaf (j:=25) (ids:=AlphaPrefixes.p32) input1 (by decide +kernel) h1)).append ((ModeRow.Ranked.leaf (j:=26) (ids:=AlphaPrefixes.p32) input2 (by decide +kernel) h2).append ((ModeRow.Ranked.leaf (j:=27) (ids:=AlphaPrefixes.p32) input3 (by decide +kernel) h3).append (ModeRow.Ranked.leaf (j:=28) (ids:=AlphaPrefixes.p32) input4 (by decide +kernel) h4)))).append (((ModeRow.Ranked.leaf (j:=29) (ids:=AlphaPrefixes.p32) input5 (by decide +kernel) h5).append (ModeRow.Ranked.leaf (j:=30) (ids:=AlphaPrefixes.p32) input6 (by decide +kernel) h6)).append ((ModeRow.Ranked.leaf (j:=31) (ids:=AlphaPrefixes.p32) input7 (by decide +kernel) h7).append ((ModeRow.Ranked.leaf (j:=32) (ids:=AlphaPrefixes.p32) input8 (by decide +kernel) h8).append (ModeRow.Ranked.leaf (j:=33) (ids:=AlphaPrefixes.p32) input9 (by decide +kernel) h9)))))

theorem span391 : AlphaIrreducible2Modes.m391.Ranked models[1]! AlphaPrefixes.p311 0 20 :=
  (((((ModeRow.Ranked.leaf (j:=0) (ids:=AlphaPrefixes.p311) input10 (by decide +kernel) h10).append (ModeRow.Ranked.leaf (j:=1) (ids:=AlphaPrefixes.p311) input11 (by decide +kernel) h11)).append ((ModeRow.Ranked.leaf (j:=2) (ids:=AlphaPrefixes.p311) input12 (by decide +kernel) h12).append ((ModeRow.Ranked.leaf (j:=3) (ids:=AlphaPrefixes.p311) input13 (by decide +kernel) h13).append (ModeRow.Ranked.leaf (j:=4) (ids:=AlphaPrefixes.p311) input14 (by decide +kernel) h14)))).append (((ModeRow.Ranked.leaf (j:=5) (ids:=AlphaPrefixes.p311) input15 (by decide +kernel) h15).append (ModeRow.Ranked.leaf (j:=6) (ids:=AlphaPrefixes.p311) input16 (by decide +kernel) h16)).append ((ModeRow.Ranked.leaf (j:=7) (ids:=AlphaPrefixes.p311) input17 (by decide +kernel) h17).append ((ModeRow.Ranked.leaf (j:=8) (ids:=AlphaPrefixes.p311) input18 (by decide +kernel) h18).append (ModeRow.Ranked.leaf (j:=9) (ids:=AlphaPrefixes.p311) input19 (by decide +kernel) h19))))).append ((((ModeRow.Ranked.leaf (j:=10) (ids:=AlphaPrefixes.p311) input20 (by decide +kernel) h20).append (ModeRow.Ranked.leaf (j:=11) (ids:=AlphaPrefixes.p311) input21 (by decide +kernel) h21)).append ((ModeRow.Ranked.leaf (j:=12) (ids:=AlphaPrefixes.p311) input22 (by decide +kernel) h22).append ((ModeRow.Ranked.leaf (j:=13) (ids:=AlphaPrefixes.p311) input23 (by decide +kernel) h23).append (ModeRow.Ranked.leaf (j:=14) (ids:=AlphaPrefixes.p311) input24 (by decide +kernel) h24)))).append (((ModeRow.Ranked.leaf (j:=15) (ids:=AlphaPrefixes.p311) input25 (by decide +kernel) h25).append (ModeRow.Ranked.leaf (j:=16) (ids:=AlphaPrefixes.p311) input26 (by decide +kernel) h26)).append ((ModeRow.Ranked.leaf (j:=17) (ids:=AlphaPrefixes.p311) input27 (by decide +kernel) h27).append ((ModeRow.Ranked.leaf (j:=18) (ids:=AlphaPrefixes.p311) input28 (by decide +kernel) h28).append (ModeRow.Ranked.leaf (j:=19) (ids:=AlphaPrefixes.p311) input29 (by decide +kernel) h29))))))


end Seven.GateBits.AlphaIrreducible2Rows8
