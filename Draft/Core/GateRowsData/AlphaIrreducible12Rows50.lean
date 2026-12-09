module

public import Draft.Core.GateRowsData.Suffix32111
public import Draft.Core.GateRankedSpan
public import Draft.Core.GateRowsData.AlphaIrreducible12Modes
public import Draft.Core.GateRowsData.AlphaPrefixLists

@[expose] public section

/-! # Scalar-representative centre-word blocks -/

namespace Seven.GateBits.AlphaIrreducible12Rows50

def input0 : Chunk := ⟨345,
      wordBlock 15 50 0x35aa6156c6aced32c8d5da2c48d89d358ceb636b2af1d2b8d6550d2c1aca5cd5ba4374e954d708ae14ec2c78c431a831ab7086e669dd1d135aa0b745709ae360ce659d3b3a8b043608ce689cd1d043a08d440e882d511aa2b71d31a6634e⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h0 : AlphaIrreducible12Modes.m1117.check models[1]! input0=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input1 : Chunk := ⟨346,
      wordBlock 15 46 0x2b88eb59d6c6c50d8a3382372c0f1d2a0ad719ae3570d728ae963d652c655c4439ab74e9418d82f31ab7106e669d31ba99a0bd44aea845529ba2b84af0af6346c6e99c473a73863a2075446e3a6105c287851b184634e⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h1 : AlphaIrreducible12Modes.m1117.check models[1]! input1=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input2 : Chunk := ⟨347,
      wordBlock 15 51 0x15eaabd1558da32b468eac2dd95bb4589d3254b59578e9460e8c2d595b0c770d72a86551ccbda283451e963d553aaad8cab1a374e8ee0f1af305e6356e20dcc1baa3a0bd41aee36615ec5418d833a76751608ce281cd139a3755371d3041e34c⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h2 : AlphaIrreducible12Modes.m1117.check models[1]! input2=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input3 : Chunk := ⟨348,
      wordBlock 15 44 0xd562f655ed15711d107aa8d9443595a3074616a0ad719ae35618f106620ed147aaa7555b9aba0c7746b08ae310cd539ca58d5b99a774754a6e365d15c1578a8182331837140e68dd365043aa2b820f144671a⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h3 : AlphaIrreducible12Modes.m1117.check models[1]! input3=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input4 : Chunk := ⟨349,
      wordBlock 15 55 0xe5c1e22553160e6e14e93a5711ae6570b30b9e488c953ad675b1b2887046e581e3a5c35c41d94574b1eaa9d556c18dc4438ab74e9418ea9ae310cd52c179c21ba63a0bd44d6a82dd15c15784d70af6360ce22c119c31baaba08d440e882d511aa2b74cb144675e⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h4 : AlphaIrreducible12Modes.m1117.check models[1]! input4=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input5 : Chunk := ⟨0,
      wordBlock 15 46 0xd671b9c42e89dc54cd2d95816b03ca1ba44e996c733aa6b197592f3a608d1072cf25ae710565774bac50570878a07160e2c2a5e54d0f2635502ab08e111cace984730aca0a9b2b375899793aca82352c70b3a61accb5⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h5 : AlphaIrreducible12Modes.m1119.check models[1]! input5=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input6 : Chunk := ⟨1,
      wordBlock 15 60 0x46e660d4dc2221e4c4cb40e20f44358d5330748d614a92da2640cd131da240d885d11b1a3744ee2a075481aa5e806b02a6113427486e9131a368ca2696c7358c88194d12eb2608ccd120465344b3c969940c689a329b0a1ac21e2b0a58d4d0f1a234c6b088e5119bac4c3c99793acccf2 ++
      wordBlock 15 4 0x53550952212a303⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h6 : AlphaIrreducible12Modes.m1119.check models[1]! input6=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input7 : Chunk := ⟨3,
      wordBlock 15 54 0xc05982b306a88ad49914a929d26655015a07444e88d8d5b1c0f284e90b9a254c4e996c733aa6ca91032aa26688e992046441c8d314d12cf2818d0d32268caee286a6c0d415cac6281c5838d071b8c4c1c98d53a8ac2b5ac70b1a615cce22b2a68ad4b1cc35⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h7 : AlphaIrreducible12Modes.m1119.check models[1]! input7=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input8 : Chunk := ⟨7,
      wordBlock 15 60 0x5a27099a346ca6623445694b549b1336666e110a626664cdc9d054a5ad1a81a30b5a53a4c8d993b330a6a1911a29525b44c8199853698768903a224646869b4548d29855b4502a613a43438953131a5a614d12d326689023234c53450d3226897855a872b18ac2a943858c6eb13acccf2 ++
      wordBlock 15 17 0x188d46271198c4ea33388dc5284cd5235c5214b42a12a44f18d432950a46a913⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h8 : AlphaIrreducible12Modes.m1119.check models[1]! input8=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input9 : Chunk := ⟨8,
      wordBlock 15 49 0x180b305660d616b19953b4480ad0aca363523503ca119c2e686871216274cb6399d4440cb4c99a2428688391a629a259e50d32268caee286aa0ad6a1c22b281c5e54d071b8c4c1c98d56b1ca0e98565654d15a75952c7083a515cc35⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h9 : AlphaIrreducible12Modes.m1119.check models[1]! input9=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input10 : Chunk := ⟨10,
      wordBlock 15 53 0x442e883c50b8dce207442b28dd13b8aa5e582700ae13a436386e912165a64b639ac6440cb4c979d30468d32042c415283c50d5415c21e990a58d4bca9a1e3446985531aa8155286b055611c22394473056611cc2b282a6cacdd6261e4cbc9d654b1cc35⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h10 : AlphaIrreducible12Modes.m1119.check models[1]! input10=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input11 : Chunk := ⟨14,
      wordBlock 15 53 0x446098b13170a129a33886a6078ccd1b9c42e88d8d1ba26f24e20a0594882c255b591bca5b1cdac441c9c693cd420d882b2bba63a4d74286aa038ad61a0e343c983942f2c1558c10bca511cace2a205654b0f171a34566cad30f265e841d0a22515cc35⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h11 : AlphaIrreducible12Modes.m1119.check models[1]! input11=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input12 : Chunk := ⟨15,
      wordBlock 15 57 0x19aa46066280dc2221e526509b25ba1584303c76b111aa36346e899c138827325220b4421614363890b1bca6284c6098d932966d611033344a09a0634a6c975935d0a1aa6464cc1087a64295852b585c40d0f1a2350a0a1796282c60844708d61634a1e2c3c6eb130f4c35⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h12 : AlphaIrreducible12Modes.m1119.check models[1]! input12=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input13 : Chunk := ⟨16,
      wordBlock 15 60 0x301c68cd115a9085ab8b616523102b29105bc8c8d1dac405688d51a1a6f24e10a4695a6424684c112223794b4c98c131b2654110333448119107234c4e34a68a106ca6c975850d4bd126464cc0b532642cc882a105614ad61708341c983a142c2a085e53280b8d1a2b586b083a1444c35 ++
      wordBlock 15 7 0x66a8cc12902881b31a0c5014a0⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h13 : AlphaIrreducible12Modes.m1119.check models[1]! input13=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input14 : Chunk := ⟨17,
      wordBlock 15 60 0x29505b58ed2a7305b4a5b18c071b94401c858d115a82e52650e5621a902b29106d8cecaa074446a8d8d38827325220ad8d6cac3a289112d8e5c64c509950668910729a2818d31d0a1aa80e5a9908ae5634c882b185838b991a0e4c1c994142842c685c52838a8815953456b1d21444c35 ++
      wordBlock 15 4 0x315062c22224474⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h14 : AlphaIrreducible12Modes.m1119.check models[1]! input14=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input15 : Chunk := ⟨18,
      wordBlock 15 60 0x888860ba20ec474302d1140d09a21e52653530a429488303c6668dce202b46869bc93842732502ca4415a642c2890b1bca5a64c502206850d1a6279a86992eb263a26465a99085610f422b958d3214a8415ac2e20687940f2850582ab142142c2f2943d3054a88179a34566eb130f4288⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h15 : AlphaIrreducible12Modes.m1119.check models[1]! input15=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input16 : Chunk := ⟨19,
      wordBlock 15 60 0x8b18408cdba28ce5ab9033a16b443596872dd260ecd8c290a5b38c0f1d9542e88d0d1b1a3744ce09b39384291a569909d21a1c48589111b3a5b1cc2598c1365488199a242868d3138d438c98e935d0a1a97a24cc0b53210f158c343c688cdc6285e58c10b8a51195954c3cb1d16ba4c35 ++
      wordBlock 15 6 0x222e18884e05118262e2902⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h16 : AlphaIrreducible12Modes.m1119.check models[1]! input16=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input17 : Chunk := ⟨20,
      wordBlock 15 58 0x1195272a883b11b26342215443ca0ba10991ac333476b1015a06c46c69c4140b29105234a6695b1ac688057091a242cb63971931826364ca5995066893cd28e254d90d3220a97a24c8cb53264295852b1856b0b881a1e3718b056142c2e2943d2b3a60a971a2f3468ad30f42ce⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h17 : AlphaIrreducible12Modes.m1119.check models[1]! input17=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input18 : Chunk := ⟨21,
      wordBlock 15 60 0x98d0628222814a036666e110a629325686b57213614882b085a20c881dac44e88d0d38427325220a4695a62c685a21098213a42c2890b12223794b4c98a131826364ca5995136b0cd1204646989c694d140c6869929b263a17a24c8cb5325634c852b0a56b0b84265085413280a881bac ++
      wordBlock 15 9 0x4444293a6220cd514a846649cc1481446c⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h18 : AlphaIrreducible12Modes.m1119.check models[1]! input18=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input19 : Chunk := ⟨22,
      wordBlock 15 60 0x5b4b1036254180e372888ad41729085ab90b5a21acad6993a5214a4416f232346d8cecaa02b446a8d0d1b1a6f24e10a4695a62b635b2b00ae242c6f296992d8e6541103334488391a6271a534508365772d4c84573214ac6160e341c983a17142f2941c5654b8d1a2b586b083a515cc35 ++
      wordBlock 15 5 0x18a83160857146b2902⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h19 : AlphaIrreducible12Modes.m1119.check models[1]! input19=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input20 : Chunk := ⟨23,
      wordBlock 15 51 0x1111223a44502b4a8879499199a36c66e71015a3634e64a0594882dac80570b0a1b1c6ce8de52d8e6284dac220666891a6279a53450d325d64c744c8cb53210f422b958c5630ad61710343c6e314282c1585c50bca5674c15282a5878d15a61e⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h20 : AlphaIrreducible12Modes.m1119.check models[1]! input20=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input21 : Chunk := ⟨24,
      wordBlock 15 56 0x88c111d0d19a82e886a5214a44181e333485d11b1a6704e109c4140b29105234ad32015c374890b2d325b1cdac2206850d1a6271a4f34a09a1a6441598e935d0d81a660842b087a115cc8599105420ad61708343c688d42f2c1558c1088e5119a2b3758b0d6515cc35⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h21 : AlphaIrreducible12Modes.m1119.check models[1]! input21=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input22 : Chunk := ⟨25,
      wordBlock 15 54 0xcd5417498d110d65ba4c1d23585530ac216ce3b5885d111aa36346e899c16342d54848d0dd2242c6ce969931b26d619a24698a09a1a64a6c98e935d0a1aa6464cc13214ac2958c2b586878d119b8c503ca11942f42238541288cb0f1bac4c3cb0d61674c35⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h22 : AlphaIrreducible12Modes.m1119.check models[1]! input22=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input23 : Chunk := ⟨26,
      wordBlock 15 52 0x98d088acccd1b9c405688d538829105234b4416cacc6098d932a0cd12046441c9c693cd29a2841b10565364aee2f44991a64295852b585838b881a0e343c983960aac60850b0a8215ac2f2943d2b3a60a94152c3c68acd95a61e586b083a61accb5⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h23 : AlphaIrreducible12Modes.m1119.check models[1]! input23=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input24 : Chunk := ⟨27,
      wordBlock 15 60 0x316060b8c44446098b852a1081941d284a5b18c071a33583b10d660e9488303c6b390ba236346e89cc942b2910584ab44211346f296c730966304ca822068839413420d9ae850d4d81cac699105838b881a0e343c9941423285e58a1088e15ac2c6941d288cd15a61e4cbcb1d21444c35⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h24 : AlphaIrreducible12Modes.m1119.check models[1]! input24=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input25 : Chunk := ⟨42,
      wordBlock 15 57 0x182e52546058a12980e3728887a10b103529d26078ccd2159502ca44148d2b595ac2b6b201ac0b584c1133a5654dac35526ba51072cf2882b2eb26ba141e286a99816acc21e95e45038b0716352e205e5530aa6354ee8a17a1794ce9282a5c68dd6261e4cbca182574ccf2⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h25 : AlphaIrreducible12Modes.m1119.check models[1]! input25=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input26 : Chunk := ⟨43,
      wordBlock 15 59 0x66a8d50a2264664a408c501426370888794994250206a52a4a63181e32206d650aca7105220b5856d140358153098216144a9898d1b466364da22eb26688d54a8265344b4ca06344d1975931d0a0f14352f0a5eb13234ad195e458d4dd126354ca09dd142842a085e498796ba4cf2⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h26 : AlphaIrreducible12Modes.m1119.check models[1]! input26=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input27 : Chunk := ⟨44,
      wordBlock 15 60 0x5205103627718a046109d054842d41886a52a4a74991a35326d64ed11dac406aa4695acada281d3091a13042b0899d13a65654c6c230a5d64cd11aa935d28119107271a5344b3ca042c69994d92eb0a1a97852f5899816a64c99281c5838b8426354e98a11a1794a9999526eb21074cf2 ++
      wordBlock 15 1 0x231a⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h27 : AlphaIrreducible12Modes.m1119.check models[1]! input27=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input28 : Chunk := ⟨45,
      wordBlock 15 56 0x31608cc0c171ab1445c8cc8c07282e526452a4a631da2406a9cc93aa29105ac302a616144ce96992e88cd11aa935d2811910729a25a65134663a4cb1286a5e88d992646501d2b44a07160e2c6a5e30bca9b8c4c6a99d13a62751508ca14216342e285e52b8a6749595⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h28 : AlphaIrreducible12Modes.m1119.check models[1]! input28=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input29 : Chunk := ⟨46,
      wordBlock 15 60 0x311042151841685443ca0b94992d1a84a1107a661101e285c5214a63199a353280790aca2464e209cc94882b4c56b30b0a2634688969936b0a68a0464f34b3c96994085818d1056268cc74283cb5316acc21e2e105cc8dcd26504ce89d3140f285085e53344a0a961e3758987963a4288 ++
      wordBlock 15 1 0x182e⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h29 : AlphaIrreducible12Modes.m1119.check models[1]! input29=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

theorem span1117 : AlphaIrreducible12Modes.m1117.Ranked models[1]! AlphaPrefixes.p311 131 136 :=
  (((ModeRow.Ranked.leaf (j:=131) (ids:=AlphaPrefixes.p311) input0 (by decide +kernel) h0).append (ModeRow.Ranked.leaf (j:=132) (ids:=AlphaPrefixes.p311) input1 (by decide +kernel) h1)).append ((ModeRow.Ranked.leaf (j:=133) (ids:=AlphaPrefixes.p311) input2 (by decide +kernel) h2).append ((ModeRow.Ranked.leaf (j:=134) (ids:=AlphaPrefixes.p311) input3 (by decide +kernel) h3).append (ModeRow.Ranked.leaf (j:=135) (ids:=AlphaPrefixes.p311) input4 (by decide +kernel) h4))))

theorem span1119 : AlphaIrreducible12Modes.m1119.Ranked models[1]! AlphaPrefixes.p311 0 25 :=
  (((((ModeRow.Ranked.leaf (j:=0) (ids:=AlphaPrefixes.p311) input5 (by decide +kernel) h5).append ((ModeRow.Ranked.leaf (j:=1) (ids:=AlphaPrefixes.p311) input6 (by decide +kernel) h6).append (ModeRow.Ranked.leaf (j:=2) (ids:=AlphaPrefixes.p311) input7 (by decide +kernel) h7))).append ((ModeRow.Ranked.leaf (j:=3) (ids:=AlphaPrefixes.p311) input8 (by decide +kernel) h8).append ((ModeRow.Ranked.leaf (j:=4) (ids:=AlphaPrefixes.p311) input9 (by decide +kernel) h9).append (ModeRow.Ranked.leaf (j:=5) (ids:=AlphaPrefixes.p311) input10 (by decide +kernel) h10)))).append (((ModeRow.Ranked.leaf (j:=6) (ids:=AlphaPrefixes.p311) input11 (by decide +kernel) h11).append ((ModeRow.Ranked.leaf (j:=7) (ids:=AlphaPrefixes.p311) input12 (by decide +kernel) h12).append (ModeRow.Ranked.leaf (j:=8) (ids:=AlphaPrefixes.p311) input13 (by decide +kernel) h13))).append ((ModeRow.Ranked.leaf (j:=9) (ids:=AlphaPrefixes.p311) input14 (by decide +kernel) h14).append ((ModeRow.Ranked.leaf (j:=10) (ids:=AlphaPrefixes.p311) input15 (by decide +kernel) h15).append (ModeRow.Ranked.leaf (j:=11) (ids:=AlphaPrefixes.p311) input16 (by decide +kernel) h16))))).append ((((ModeRow.Ranked.leaf (j:=12) (ids:=AlphaPrefixes.p311) input17 (by decide +kernel) h17).append ((ModeRow.Ranked.leaf (j:=13) (ids:=AlphaPrefixes.p311) input18 (by decide +kernel) h18).append (ModeRow.Ranked.leaf (j:=14) (ids:=AlphaPrefixes.p311) input19 (by decide +kernel) h19))).append ((ModeRow.Ranked.leaf (j:=15) (ids:=AlphaPrefixes.p311) input20 (by decide +kernel) h20).append ((ModeRow.Ranked.leaf (j:=16) (ids:=AlphaPrefixes.p311) input21 (by decide +kernel) h21).append (ModeRow.Ranked.leaf (j:=17) (ids:=AlphaPrefixes.p311) input22 (by decide +kernel) h22)))).append (((ModeRow.Ranked.leaf (j:=18) (ids:=AlphaPrefixes.p311) input23 (by decide +kernel) h23).append ((ModeRow.Ranked.leaf (j:=19) (ids:=AlphaPrefixes.p311) input24 (by decide +kernel) h24).append (ModeRow.Ranked.leaf (j:=20) (ids:=AlphaPrefixes.p311) input25 (by decide +kernel) h25))).append (((ModeRow.Ranked.leaf (j:=21) (ids:=AlphaPrefixes.p311) input26 (by decide +kernel) h26).append (ModeRow.Ranked.leaf (j:=22) (ids:=AlphaPrefixes.p311) input27 (by decide +kernel) h27)).append ((ModeRow.Ranked.leaf (j:=23) (ids:=AlphaPrefixes.p311) input28 (by decide +kernel) h28).append (ModeRow.Ranked.leaf (j:=24) (ids:=AlphaPrefixes.p311) input29 (by decide +kernel) h29))))))


end Seven.GateBits.AlphaIrreducible12Rows50
