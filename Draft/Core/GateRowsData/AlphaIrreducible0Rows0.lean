module

public import Draft.Core.GateComputedColumn
public import Draft.Core.GateRowsData.Suffix21111
public import Draft.Core.GateRankedSpan
public import Draft.Core.GateRowsData.AlphaIrreducible0Modes
public import Draft.Core.GateRowsData.AlphaPrefixLists

@[expose] public section

/-! # Scalar-representative centre-word blocks -/

namespace Seven.GateBits.AlphaIrreducible0Rows0

def input0 : Chunk := ⟨0,
      wordBlock 15 60 0x503ca10d423295952b4b0ad6302c625ac4b58d83a30756156c6adc21b8467106e215cc8399574c6ea21d463ba277470a1617a4a1e95112a325664ace9953334666ad074a1eb446aa22d446a99d540ee305c62b9a37457054e11ac23d85670af6285c50d8c0f1836360c6c79a233476710 ++
      wordBlock 15 60 0x4e90a0654af2d6060e4c6a5c22b8867322e989dd0423285070bd65474cd0a1e94466a21d4ccaa0d7342e88e0acc233856b141e362cd199d20bc71b0c5020c679c4d3a59844174b319a14292856540ca8295a92c6a5c40b8897912f2a6878d8c9b1a37446e8d31926724ce89d313a7281a ++
      wordBlock 15 60 0x290a5220ac2960e2d9c5bc8da61b5936c69b4537928505206b0556caadac603cc2d5c8d3b5976c6ee32123427485410b1a511cb4c96b32d8e6d14daca057417a895d4e9aa1171b2ecadda2bb5980d705ae12bc4e98a831ba66cecde59ccb3a8942c2a0c56acb8a979034346e8131a2675 ++
      wordBlock 15 22 0x16884a609ac454b0ac716102e686e7942ca94552aab081634c2e394112a6a6104ce399d754b31596375⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h0 : AlphaIrreducible0Modes.m260.check models[1]! input0=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input1 : Chunk := ⟨0,
      wordBlock 15 60 0x959d32a6668d0f2a235511aa675503b8c17346e715d10c153846b0ace285cd119c433a6675128065018bda17b536406c893262805500cb5a56b5b1b26368e245c4aba488407081656d4ade9921324686cd0daa899513ae906169c6458c8f34814055006c6d5d264206a1bd748b0b5e691 ++
      wordBlock 15 60 0x4ca0a05542f2d5170bce97a111c2b585c52b8a650552bba578ad719966b535b29ec9c01cd6ca36b8818a1595082b0a58d4b8817322f2a688cdc61ba24e989d4540f28505286a565615ac6058d8b58d83a30b56358e119c283885732ae981d443b8c774508d6142c2a0858d287a5444a99 ++
      wordBlock 15 60 0x94352b22614ccd0b9a18bcb3a4156c2d20a365690380587652922a03620328525214a4416ce2da25bc8dd1a6f24e9ca069481a9105b2ab6896d6303576b2ed8e11a424684c12d325b1ccd59b4536b2815d035a9535322ecaddacc03d80af01ae274c6c19b3b379140e2a565630bc61b08 ++
      wordBlock 15 3 0x5e4131a2d60⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h1 : AlphaIrreducible0Modes.m268.check models[1]! input1=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input2 : Chunk := ⟨0,
      wordBlock 15 60 0x4e9ca1194aca95a5858b1816b1307460eac2a58d5b1ac7086e119c41b990732ae98dd443a8c7744ee8e11a4235850b0bca17a4a8895992b3a615ccac99a3335683ad0f5a88b511aa6454ceaa075416e305c62b9a37356e8ae0abc23585670af6285c50d8c1b1b06363cd1d9c43388e74e ++
      wordBlock 15 60 0x951d2b22614ccab99a143d288cd443a999541ae31dcd0ba2382b30ad6283c60b8d8b3466715ce905468ad1162b2e0668d4dcaa62b5298c181c3a39ac750b0aa6168ca35983d4442a8d5c46b99d8223154e703cec650a4a8195a92b5858d4b8817912f2a6864d8c9b1a374698c9339274c ++
      wordBlock 15 60 0x9ac7733318f6762286a5214a441b4c4d9c9b45415a9035220b531c44391a74e8ed31dacc21e848d0982568cda2a19d5182a54dd1abb4576b30b1e274c6219aa7368e6f22a0c56acbc81a1a363c6e813a42819508aa579614ac635ac0c1c98d4b845710ce645d313a8e77410a0e17aca1a ++
      wordBlock 15 26 0xb7a2da960652d6a81a602c299c5530b4717ac359c6c453caa832506aa6414caad155ab508ae116436086c70e82531caf4⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h2 : AlphaIrreducible0Modes.m278.check models[1]! input2=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input3 : Chunk := ⟨0,
      wordBlock 15 37 0x15032f1c6c30d8d1b1e36c66e6533aa6ce4ee49e4542329035234a50d622ac6358d8b4556ad4285858d298e5474a9995472d8e6514ca999d9358a6ca95052b525e45421c2f4⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h3 : AlphaIrreducible0Modes.m284.check models[1]! input3=true := by
  apply ModeRow.check_shared (columns := Suffix21111.fits)
  all_goals decide +kernel

def input4 : Chunk := ⟨1,
      wordBlock 15 37 0x2774522aa5556c8148529105680b4716ce2e1c5e38d661b03363c6e80dd126ce4e90a16948829505a2ab5316d14260850b0ab2163436094c72bd0a82a67250870a1a17a4acc⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h4 : AlphaIrreducible0Modes.m284.check models[1]! input4=true := by
  apply ModeRow.check_shared (columns := Suffix21111.fits)
  all_goals decide +kernel

def input5 : Chunk := ⟨3,
      wordBlock 15 38 0xa9495882de45e38bc817a235986d64dc61ba04de49d313b127725234a5656caadac848d098213a428585590ad21794af496b333b26b14d952b525c44bc89b1952b50a1a17a4a8c⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h5 : AlphaIrreducible0Modes.m284.check models[1]! input5=true := by
  apply ModeRow.check_shared (columns := Suffix21111.fits)
  all_goals decide +kernel

def input6 : Chunk := ⟨7,
      wordBlock 15 30 0x1481a9595a2ab5556d64232846b0a1616342f29435288e571cb59982b30ae642cccc99a333b0a8295a92c645e44dd1a74e5034a5696b142f4⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h6 : AlphaIrreducible0Modes.m284.check models[1]! input6=true := by
  apply ModeRow.check_shared (columns := Suffix21111.fits)
  all_goals decide +kernel

def input7 : Chunk := ⟨8,
      wordBlock 15 36 0x99d656ad30726f24e98a04141929105286a5214af2c225a2ab5556b02d635b59088215042c685c10bca50f4a8895912bd260d4c22990b323266615052c646e8d3a742f4⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h7 : AlphaIrreducible0Modes.m284.check models[1]! input7=true := by
  apply ModeRow.check_shared (columns := Suffix21111.fits)
  all_goals decide +kernel

def input8 : Chunk := ⟨9,
      wordBlock 15 34 0x14a2c22b2d9c5ea5367274c4f22a041468291052a0a5654af2c295a2ab5561104283850b0a8216342f594472a0e54ccace9857323266894292a0a56a4d0cccd5⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h8 : AlphaIrreducible0Modes.m284.check models[1]! input8=true := by
  apply ModeRow.check_shared (columns := Suffix21111.fits)
  all_goals decide +kernel

def input9 : Chunk := ⟨10,
      wordBlock 15 36 0x2e646c30da6260e4ec4a04141928d052b2b5556ad2d9584410ad216342e085eb286a50f4a9995912b3a60d4c8c99a256a4b191711363298c93a7281a52b4b58a1434a8c⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h9 : AlphaIrreducible0Modes.m284.check models[1]! input9=true := by
  apply ModeRow.check_shared (columns := Suffix21111.fits)
  all_goals decide +kernel

def input10 : Chunk := ⟨11,
      wordBlock 15 35 0x6e89408282b5064a50d615ad155aaab5696caada285410b1a17042f285eb287a5444a8e95332b3a571cb63982b308a654cd6228525414d0c9ba35034a56a50cccd5⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h10 : AlphaIrreducible0Modes.m284.check models[1]! input10=true := by
  apply ModeRow.check_shared (columns := Suffix21111.fits)
  all_goals decide +kernel

def input11 : Chunk := ⟨12,
      wordBlock 15 34 0xad61b8c4d9c9d453b127725020a0ad46829595852b5316d6422085070a8215642b4858d0b42511ca99959130ae6464cd128525c44d8c9ba34e9ca56a17a4a19⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h11 : AlphaIrreducible0Modes.m284.check models[1]! input11=true := by
  apply ModeRow.check_shared (columns := Suffix21111.fits)
  all_goals decide +kernel

def input12 : Chunk := ⟨13,
      wordBlock 15 35 0x98d537927515064a4414a1a94852a0a56568aad4c5ab4b582141c28585410ad217943609435288e5a64c159835308a615cca299c45414b889b193746a0694ad4cd5⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h12 : AlphaIrreducible0Modes.m284.check models[1]! input12=true := by
  apply ModeRow.check_shared (columns := Suffix21111.fits)
  all_goals decide +kernel

def input13 : Chunk := ⟨21,
      wordBlock 15 36 0x4c6899d53a8a7725032a079422a8465206a565622ac555a2ab5556d6422c848d0a0e142ca0c943d288e51a4b5996c73056615cca29ac536b0a14950534326e8d3a74234⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h13 : AlphaIrreducible0Modes.m284.check models[1]! input13=true := by
  apply ModeRow.check_shared (columns := Suffix21111.fits)
  all_goals decide +kernel

def input14 : Chunk := ⟨22,
      wordBlock 15 35 0x5e54d8f260e4cea9d31419284550a0a40d48829485320b089615ac4558aab1b168aad555b2b087a1164260850b0a821b04a0c95112d3260acc1a98453688b191ba3⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h14 : AlphaIrreducible0Modes.m284.check models[1]! input14=true := by
  apply ModeRow.check_shared (columns := Suffix21111.fits)
  all_goals decide +kernel

def input15 : Chunk := ⟨23,
      wordBlock 15 42 0x25af16342c6a983933aa74c4ea2a04140ca81e50a0a4414a1a9505320b0ad631ac6c5a2ab5556b0426084e90a8215a43609419288e51a4a6395112d325accc15990b3230a1495053432b0b25464cac⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h15 : AlphaIrreducible0Modes.m284.check models[1]! input15=true := by
  apply ModeRow.check_shared (columns := Suffix21111.fits)
  all_goals decide +kernel

def input16 : Chunk := ⟨24,
      wordBlock 15 35 0x52a4ad01b1e3740983931aa6754ec4a115423291052b2a641614ac4558aab5556ad2da2846b091a15642b48741287a5a64b59982b3088a1496322e226c6540d4cac⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h16 : AlphaIrreducible0Modes.m284.check models[1]! input16=true := by
  apply ModeRow.check_shared (columns := Suffix21111.fits)
  all_goals decide +kernel

def input17 : Chunk := ⟨25,
      wordBlock 15 35 0x5620b08979037406e89314a6514ec4a0c942829035220a541615ad555ab4b5821304283850b0d8250f4a6395472d665b1cc1a9845328a65595052c64a069421ca19⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h17 : AlphaIrreducible0Modes.m284.check models[1]! input17=true := by
  apply ModeRow.check_shared (columns := Suffix21111.fits)
  all_goals decide +kernel

def input18 : Chunk := ⟨26,
      wordBlock 15 37 0x15ac4c5298d13a427514ee4a04140ca81e50a0a50d4a829595856b18d6a62d605b5908b213042ac86c1283254ccb4c985732326514d6228525c44d0c9b193746a56a11a4cac⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h18 : AlphaIrreducible0Modes.m284.check models[1]! input18=true := by
  apply ModeRow.check_shared (columns := Suffix21111.fits)
  all_goals decide +kernel

def input19 : Chunk := ⟨27,
      wordBlock 15 41 0x16882b406e8133a26754e909d453b12772508aa141488291a5286a641622ac6058d8b4556a62d5584590982141c285874128325444aa396992d665b1cc1599193288a8297113632a56a11a4c2c⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h19 : AlphaIrreducible0Modes.m284.check models[1]! input19=true := by
  apply ModeRow.check_shared (columns := Suffix21111.fits)
  all_goals decide +kernel

def input20 : Chunk := ⟨49,
      wordBlock 15 32 0xa1e94456a6654ceab537156e665d05ba59823b095e15ac4e98bd3182e31ec6c58d8f3596706ce2b9d8983ab0ab7086e20dd31d075a23d847b143668e⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h20 : AlphaIrreducible0Modes.m284.check models[1]! input20=true := by
  apply ModeRow.check_shared (columns := Suffix21111.fits)
  all_goals decide +kernel

def input21 : Chunk := ⟨50,
      wordBlock 15 32 0xa1e944ae89ad443a999533aa845c60b9d97416e965da2c15984d70bae2a0c5598bd31886374cd0d9b3b3876715ce98e10dcc83a6375195416e31668e⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h21 : AlphaIrreducible0Modes.m284.check models[1]! input21=true := by
  apply ModeRow.check_shared (columns := Suffix21111.fits)
  all_goals decide +kernel

def input22 : Chunk := ⟨52,
      wordBlock 15 34 0x1cad3a8876b2ee65dd050f4a99953a6a8cd5a9b999738ae88dd1abb2b82b305ae11ac2b589d315062acc6698d8b1ba6686cda39ccb3a6676260eae641d465075⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h22 : AlphaIrreducible0Modes.m284.check models[1]! input22=true := by
  apply ModeRow.check_shared (columns := Suffix21111.fits)
  all_goals decide +kernel

def input23 : Chunk := ⟨56,
      wordBlock 15 33 0x3b9977455216a6754e9aa0756a6e665cd1b9c573b2ed660b5c2358a0f142e2f4c6078c171a36362cc659acb3676715ce98c2ad8d5b88377475416e6add15⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h23 : AlphaIrreducible0Modes.m284.check models[1]! input23=true := by
  apply ModeRow.check_shared (columns := Suffix21111.fits)
  all_goals decide +kernel

def input24 : Chunk := ⟨57,
      wordBlock 15 35 0xe219c4d50f2a1e944d6a42d4ceaa11738ae82dd2cbb5982b308ae135c2eb8a1715062acc5e98c431a3635ec6c798cb3796710ce2b9d318d5ba8c77475322e8ae68e⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h24 : AlphaIrreducible0Modes.m284.check models[1]! input24=true := by
  apply ModeRow.check_shared (columns := Suffix21111.fits)
  all_goals decide +kernel

def input25 : Chunk := ⟨58,
      wordBlock 15 34 0x1ccabaa376b2ee6688ad4cea9d35422ad4dcd1ba5980af054e115c26b853b141e2a0c5698c1719a6346c6e99a23368e710ce98c2adc41ba8ca9915416e6ae360⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h25 : AlphaIrreducible0Modes.m284.check models[1]! input25=true := by
  apply ModeRow.check_shared (columns := Suffix21111.fits)
  all_goals decide +kernel

def input26 : Chunk := ⟨59,
      wordBlock 15 35 0xe219d443b4c76b2ee45dccd0d5a233446aa4454a9a98b533aa74d4f5aa3372b2e715d11ba59765700f60a9c29d8a831566334c6c58dd3319668ccde4ea3287ae15e⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h26 : AlphaIrreducible0Modes.m284.check models[1]! input26=true := by
  apply ModeRow.check_shared (columns := Suffix21111.fits)
  all_goals decide +kernel

def input27 : Chunk := ⟨60,
      wordBlock 15 36 0x710ce6add0cbb63a91152a6a6754e9aa077346e82dd1abb45807b04f6115c23584d70bae2a0c6078d8b1b1e632cd0d9acb3676715ce64c6ae87ad4c8b9ab7457143668e⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h27 : AlphaIrreducible0Modes.m284.check models[1]! input27=true := by
  apply ModeRow.check_shared (columns := Suffix21111.fits)
  all_goals decide +kernel

def input28 : Chunk := ⟨61,
      wordBlock 15 35 0xe6add41bb59a233533aa74d529b9a173b2e88dd1abb5982a708d614ec2b58a0f15062b4c6698d1b1b16363c6e99a2334666b2ce659d45855b1ab7106ea31dd1e0ab⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h28 : AlphaIrreducible0Modes.m284.check models[1]! input28=true := by
  apply ModeRow.check_shared (columns := Suffix21111.fits)
  all_goals decide +kernel

def input29 : Chunk := ⟨62,
      wordBlock 15 33 0x399a7698ee8a86ad119a9eb540ea94dd05ba3574b2ed160a9c23585670bae283c5418ad3182e363cc659bcb38830ab6356e20dd463ba3aa0b73571b06711⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h29 : AlphaIrreducible0Modes.m284.check models[1]! input29=true := by
  apply ModeRow.check_shared (columns := Suffix21111.fits)
  all_goals decide +kernel

theorem span260 : AlphaIrreducible0Modes.m260.Ranked models[1]! AlphaPrefixes.p0 0 1 :=
  (ModeRow.Ranked.leaf (j:=0) (ids:=AlphaPrefixes.p0) input0 (by decide +kernel) h0)

theorem span268 : AlphaIrreducible0Modes.m268.Ranked models[1]! AlphaPrefixes.p0 0 1 :=
  (ModeRow.Ranked.leaf (j:=0) (ids:=AlphaPrefixes.p0) input1 (by decide +kernel) h1)

theorem span278 : AlphaIrreducible0Modes.m278.Ranked models[1]! AlphaPrefixes.p0 0 1 :=
  (ModeRow.Ranked.leaf (j:=0) (ids:=AlphaPrefixes.p0) input2 (by decide +kernel) h2)

theorem span284 : AlphaIrreducible0Modes.m284.Ranked models[1]! AlphaPrefixes.p32 0 27 :=
  (((((ModeRow.Ranked.leaf (j:=0) (ids:=AlphaPrefixes.p32) input3 (by decide +kernel) h3).append ((ModeRow.Ranked.leaf (j:=1) (ids:=AlphaPrefixes.p32) input4 (by decide +kernel) h4).append (ModeRow.Ranked.leaf (j:=2) (ids:=AlphaPrefixes.p32) input5 (by decide +kernel) h5))).append ((ModeRow.Ranked.leaf (j:=3) (ids:=AlphaPrefixes.p32) input6 (by decide +kernel) h6).append ((ModeRow.Ranked.leaf (j:=4) (ids:=AlphaPrefixes.p32) input7 (by decide +kernel) h7).append (ModeRow.Ranked.leaf (j:=5) (ids:=AlphaPrefixes.p32) input8 (by decide +kernel) h8)))).append (((ModeRow.Ranked.leaf (j:=6) (ids:=AlphaPrefixes.p32) input9 (by decide +kernel) h9).append ((ModeRow.Ranked.leaf (j:=7) (ids:=AlphaPrefixes.p32) input10 (by decide +kernel) h10).append (ModeRow.Ranked.leaf (j:=8) (ids:=AlphaPrefixes.p32) input11 (by decide +kernel) h11))).append (((ModeRow.Ranked.leaf (j:=9) (ids:=AlphaPrefixes.p32) input12 (by decide +kernel) h12).append (ModeRow.Ranked.leaf (j:=10) (ids:=AlphaPrefixes.p32) input13 (by decide +kernel) h13)).append ((ModeRow.Ranked.leaf (j:=11) (ids:=AlphaPrefixes.p32) input14 (by decide +kernel) h14).append (ModeRow.Ranked.leaf (j:=12) (ids:=AlphaPrefixes.p32) input15 (by decide +kernel) h15))))).append ((((ModeRow.Ranked.leaf (j:=13) (ids:=AlphaPrefixes.p32) input16 (by decide +kernel) h16).append ((ModeRow.Ranked.leaf (j:=14) (ids:=AlphaPrefixes.p32) input17 (by decide +kernel) h17).append (ModeRow.Ranked.leaf (j:=15) (ids:=AlphaPrefixes.p32) input18 (by decide +kernel) h18))).append (((ModeRow.Ranked.leaf (j:=16) (ids:=AlphaPrefixes.p32) input19 (by decide +kernel) h19).append (ModeRow.Ranked.leaf (j:=17) (ids:=AlphaPrefixes.p32) input20 (by decide +kernel) h20)).append ((ModeRow.Ranked.leaf (j:=18) (ids:=AlphaPrefixes.p32) input21 (by decide +kernel) h21).append (ModeRow.Ranked.leaf (j:=19) (ids:=AlphaPrefixes.p32) input22 (by decide +kernel) h22)))).append (((ModeRow.Ranked.leaf (j:=20) (ids:=AlphaPrefixes.p32) input23 (by decide +kernel) h23).append ((ModeRow.Ranked.leaf (j:=21) (ids:=AlphaPrefixes.p32) input24 (by decide +kernel) h24).append (ModeRow.Ranked.leaf (j:=22) (ids:=AlphaPrefixes.p32) input25 (by decide +kernel) h25))).append (((ModeRow.Ranked.leaf (j:=23) (ids:=AlphaPrefixes.p32) input26 (by decide +kernel) h26).append (ModeRow.Ranked.leaf (j:=24) (ids:=AlphaPrefixes.p32) input27 (by decide +kernel) h27)).append ((ModeRow.Ranked.leaf (j:=25) (ids:=AlphaPrefixes.p32) input28 (by decide +kernel) h28).append (ModeRow.Ranked.leaf (j:=26) (ids:=AlphaPrefixes.p32) input29 (by decide +kernel) h29))))))


end Seven.GateBits.AlphaIrreducible0Rows0
