module

public import Draft.Core.GateRowsData.Suffix21212
public import Draft.Core.GateRankedSpan
public import Draft.Core.GateRowsData.BetaIrreducible2Modes
public import Draft.Core.GateRowsData.BetaPrefixLists

@[expose] public section

/-! # Scalar-representative centre-word blocks -/

namespace Seven.GateBits.BetaIrreducible2Rows7

def input0 : Chunk := ⟨3,
      wordBlock 18 60 0x862021a998a2622ce29206e48d2a53a69a5ca6992aac9aab86cb0bb2c6ecc6c056b416d60656c1b5c076b0295b0ad642da510bd8454911bc84b4b852a216d6870b61cd2888da26f18a86e423691b2a4c2da5b5a9910a744aa6f1ab192c076b1326c6f2046b416d1083d826f20b68840f6106b44b4c85b4626f28a06e96d1a6c6ea91aaa992c274 ++
      wordBlock 18 60 0xa93a6a508b31501b9c09dc4458d133aa248889a269266a817aa858b01bac910a6b841b6109b284d948604e26caa9b2ac24404d9013a409524499288a822aa18ab262ca590ac29528a9326c508b14a01792076542b6384076102b8807a402e900d644899123644a9912b6468991b3aa266a89d2a676b1b3ac6f1043b814e908674299a105cc4374 ++
      wordBlock 18 4 0x93056a06ea9c2a12a0⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h0 : BetaIrreducible2Modes.m4788.check models[3]! input0=true := by
  apply ModeRow.check_shared (columns := Suffix21212.fits)
  all_goals decide +kernel

def input1 : Chunk := ⟨7,
      wordBlock 18 60 0xd12a5965669a25a6b16a669cb8ca53a69a5ca6992ace2b2c2ecb1bb31b31751c9ccb2ca5cb2b74374d344b4d2a652a19992676b1a0766a991ada5702b5c27072a25cdaaa446e96d6a744aa6f1aa462ac64b09c2c4c9b1b2ac6f2c42b714a8c5c4b1b5cc8d932918cad8740add1a274b4b699d9ada2709d1c67671a2696d1aa46aaa64c744b4b4c ++
      wordBlock 18 60 0xc54a32488c92372549d02d74903d2443491369e2a9ae1d3551cd94a9b2aa902c52071b61661419ba46aa65aaa17264a90eea71529c6ca9326ccd2c4d93209dc8a832749d05cf42b0d1c2995ad676559dad68999a27471235c4a9712b5c5ada644e991aa89d2a276a8bdac2f6b1b3ac6f1b1bdb191ac646f195bc6c6f295bcad6f2b5ccad8f448d ++
      wordBlock 18 25 0x1cc54a9c2b1aa171636a2e6c654d9aa16a60a94c1b3153270ad0d1192606499993a469215a488a491a9260a817aa858b2442c912b244f112b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h1 : BetaIrreducible2Modes.m4788.check models[3]! input1=true := by
  apply ModeRow.check_shared (columns := Suffix21212.fits)
  all_goals decide +kernel

def input2 : Chunk := ⟨8,
      wordBlock 18 60 0x10dd2189886a6628988b38a481b9234b1751c75932732cb2974d12d34a815ad05b58195b066481b5c076b0295b0ad642b610b69442f6116b446f212d2c4daa8407a14a885b5a1a1b872b61cd2888da26f18a86e402b908da46cac42b71712c6d73211bc856f2b61d12234b4b0456c20f60856c2da2103d84b4c85b4714a9ca46b2d64d2d334cad ++
      wordBlock 18 60 0x6e701ba409b24277111636161689223109dc44af1528c84cf2485c92232549d02d74771d24434d5406d8426ca8604e26cac6d8413a40932622a08aa864a0bc4d93209dc8a832689d04af43300ad8c2b640b59046ce840ae201e883da4035903da44899123644a9912b6468991b3a46f6c644f191acad7344a9d152410ee053a4219d0a6684173 ++
      wordBlock 18 9 0x24c15c6a8712a0c4dd01ceac654f270a0654c1b64⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h2 : BetaIrreducible2Modes.m4788.check models[3]! input2=true := by
  apply ModeRow.check_shared (columns := Suffix21212.fits)
  all_goals decide +kernel

def input3 : Chunk := ⟨10,
      wordBlock 18 60 0xd12a74549d2a24930024e90a33029cc8c330451a11751495271751c75532ca5d0dd34d1224078902e250b4a01d298d8a9182a86caba4310b4c63644079102e4606d1c2d480752035498d92b594ad852d64500ad4b4b530b710adc52a31712c8d932b59cad8740add1a274b4b28e90ada2308d8cdac46d65454952d3314a9c6d671d12ca46b4b4c ++
      wordBlock 18 60 0x449811953c54a32488c95274903d24434d5428898cd94c6d84952826e90c528459591c54471b11d644a1012858521031364c827722a0c9a27473224074902b2446c91ad26448991326468991b276549dad28078a81b300b8c035440ad201e480cd20764856d2274489d923644ad6d4035500d94236c644f191ac646f1b1bca56f2b5bcad8f448d ++
      wordBlock 18 12 0x4983b4953c6a84a50829614a78a49034c91032448c91332648cd12⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h3 : BetaIrreducible2Modes.m4788.check models[3]! input3=true := by
  apply ModeRow.check_shared (columns := Suffix21212.fits)
  all_goals decide +kernel

def input4 : Chunk := ⟨14,
      wordBlock 18 60 0x39839394355505554957055640d590b5660e8e30a38d28e88e58139606e5c159a308d03335400d63635c48dd9438074e9023a469302e4e1013b614f0b53c645491152745807567495a1016b4c8c0ba32808d206503394a0256d198a0266ca9aa24b02b2ce90b90334c00dd9538078e3004c0ad34404ed8d50355510162468e202548599b3a6880 ++
      wordBlock 18 59 0xb133581ba509d2d614b9823b6b15b5958d1169438dbca3ca594b1a54c12c0ccd01d34cc130334d1a1501d580ba501d980ba68982d8d8b79236c6ce58d396b4e70a3ae31367655d4559535656d5c545b0b56d648cb9a32f68ea863ce29686e5ac99b2b4b1ad36440e9034c98152465856e3485943da64882c898b2362e88cd58538e10e3a4⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h4 : BetaIrreducible2Modes.m4788.check models[3]! input4=true := by
  apply ModeRow.check_shared (columns := Suffix21212.fits)
  all_goals decide +kernel

def input5 : Chunk := ⟨15,
      wordBlock 18 60 0x4d505394355505554957055640d59839b6766da25b792742d5d68975ac5e05e79e29e792ac4aebae1b6992ea5c4e1013b614f1913d64549d1584059d2568405ad31b0ad6c999b4816e201bba46f689d88076649dd9478911e48d7a201ea89ac91ab902b5102d6d1b640ed913b744ae244b910134404ed8d503555101601e58919e689ae992e6ce ++
      wordBlock 18 56 0x6c2d5d858b417ae528bb1b16a0b4e54dd09d74676b133b83b93c2556d655b5c58d1169437b695edaa7b6b2b6f1adbc9303354075602e7595aeb0b4d9d9595b575516c2d6e609e1ad7a609eb8caf38abd12af4aad11bbb349326054919b2606d215b4a86f6b5d246749c1e488ac982b300b491ad270b4c02d910b8c02e903⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h5 : BetaIrreducible2Modes.m4788.check models[3]! input5=true := by
  apply ModeRow.check_shared (columns := Suffix21212.fits)
  all_goals decide +kernel

def input6 : Chunk := ⟨17,
      wordBlock 18 60 0xb6442e9030c3b830f60e50c515b1867461ad18b1a38c28e34a3a239604e5c1598b1a68c29a34ab12baeb26bae1b6992dac9b6c6ee05eba99033640ce9035ad0f6a856f11634866ca1a56c6b4c8ca0234a994a0252f695b465cd29a86eb266ad102b902af192d440b5402d6d1b8912e5000ed8c5d9519b3a302b8e20250359521666ce9a202e6ce ++
      wordBlock 18 57 0x2e528942765a99bb1b25616b697035850dbc436f216d645b5c8dbca54c1ad9dab6d1adbc6b6f2b9c2831731467460ee8c0ce501d95236602ebac2c35410e608534414dd053a415504634418e1069821a66a32f68eb863ce29b0b6b0f6ad3a6bce2af3aad4c1b7152ed1219d2634858d2a2648899a26b260acc02d246b4c02d6f2⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h6 : BetaIrreducible2Modes.m4788.check models[3]! input6=true := by
  apply ModeRow.check_shared (columns := Suffix21212.fits)
  all_goals decide +kernel

def input7 : Chunk := ⟨21,
      wordBlock 18 60 0xd95276903da463691b6d9d9b6896de49d0b575ac5e05e79e29e792ac4aeda64b6b26db1bba9733d12cf4ab5d54db2b76d126c999b4816d2a5b8806e991bba46f689bdaa749d1dd9478911e48dac91ab266af192d244b5102d6d1b744ae244b9326e6cacd2a75712d640f6280d9a276902dad31d48575e49dd957891ab903b9b3b3903ced8f5485 ++
      wordBlock 18 60 0xbb1b3373274676e0eecc5cf6d2a7b6a9edac7b6b6b6f1adbcab6f6d6d675b5bd6d71d656bac2f3ca56e609da897ae32b0f6af38ad4c1bb193515bd5d475771d82b76344d8d91b2606ca01b3a46d215b5ad74919d28075101e48079222b260ae102d246b49c2d2f6b6402d910b644ae300ba102e903ba4633485cd4033880d54035910d92236500 ++
      wordBlock 18 4 0x6c2d6d05ed84adda99⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h7 : BetaIrreducible2Modes.m4788.check models[3]! input7=true := by
  apply ModeRow.check_shared (columns := Suffix21212.fits)
  all_goals decide +kernel

def input8 : Chunk := ⟨22,
      wordBlock 18 60 0xd92076488d94036880da4036903da4636b590c3d839431561461ad8e30a38d29606e5c1598b1a68c2cc4af3d12d42d75d54d75936d12db59033a40d6b43b6115b4458d21664866ca1a56c6b4c1ad7232808f2b6548195b4656f1980766280ced875300d5207615bd8a036b4c0ed8c5d9519b3a302b8e20250359620266ce9a2033903ced8f5d12 ++
      wordBlock 18 60 0xdbc85b5916d705ba41a50c6dac8c3da34c18d8da36f18dbca54c1982b66a0bd6d675b5c0c5cc519d183bb5ca58c0ce501d95236602eced2f3ca5d523432f61530459531656c63848ea863ce28f3aa5a1b96b266cadcda273712d456f5751d5dc760add9c283dac15b5a348595bda6488993266689cd2033485cd2a33500ce2035500d640b5910 ++
      wordBlock 18 7 0x5b9cd84ae509d9585b509d0db5836f1⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h8 : BetaIrreducible2Modes.m4788.check models[3]! input8=true := by
  apply ModeRow.check_shared (columns := Suffix21212.fits)
  all_goals decide +kernel

theorem span4788 : BetaIrreducible2Modes.m4788.Ranked models[3]! BetaPrefixes.p33 2 11 :=
  ((((ModeRow.Ranked.leaf (j:=2) (ids:=BetaPrefixes.p33) input0 (by decide +kernel) h0).append (ModeRow.Ranked.leaf (j:=3) (ids:=BetaPrefixes.p33) input1 (by decide +kernel) h1)).append ((ModeRow.Ranked.leaf (j:=4) (ids:=BetaPrefixes.p33) input2 (by decide +kernel) h2).append (ModeRow.Ranked.leaf (j:=5) (ids:=BetaPrefixes.p33) input3 (by decide +kernel) h3))).append (((ModeRow.Ranked.leaf (j:=6) (ids:=BetaPrefixes.p33) input4 (by decide +kernel) h4).append (ModeRow.Ranked.leaf (j:=7) (ids:=BetaPrefixes.p33) input5 (by decide +kernel) h5)).append ((ModeRow.Ranked.leaf (j:=8) (ids:=BetaPrefixes.p33) input6 (by decide +kernel) h6).append ((ModeRow.Ranked.leaf (j:=9) (ids:=BetaPrefixes.p33) input7 (by decide +kernel) h7).append (ModeRow.Ranked.leaf (j:=10) (ids:=BetaPrefixes.p33) input8 (by decide +kernel) h8)))))


end Seven.GateBits.BetaIrreducible2Rows7
