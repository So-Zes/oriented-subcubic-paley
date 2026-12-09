module

public import Draft.Core.GateComputedColumn
public import Draft.Core.GateRankedSpan
public import Draft.Core.GateRowsData.TetraIrreducible1Modes
public import Draft.Core.GateRowsData.TetraPrefixLists

@[expose] public section

/-! # Scalar-representative centre-word blocks -/

namespace Seven.GateBits.TetraIrreducible1Rows5

def input0 : Chunk := ⟨55,
      wordBlock 12 60 0x8f2a1cae1d1ad5c0700c80d02192212292f146246a4724ca81482c83495ca8dad5af5c8ecd6d4ed5615c42c54c54e67068d8198d6a62aceb1aca9d100f50f623423642967267668968e8d08d2a64ac9d12d640f023181cacdd16 ++
      wordBlock 12 4 0x336419636716⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h0 : TetraIrreducible1Modes.m374.check models[0]! input0=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input1 : Chunk := ⟨0,
      wordBlock 12 60 0xa63a89ba4c64cd2d150de16b1b53b456964a6967b18daa4badcb21c94d25d6a6566b178aa5cae1b0bca5d2ad540f615b1ad23642d67681bb1bcad3a45496897928d2a64ac9d12d643204486917b2890a4cad9d22d6c64eb23c95 ++
      wordBlock 12 60 0xa19c2c3b05688d822640d6a1771813a54b9ccead0a22440960e812a23c150760ad11b2f63103943a03ac4605485595615ad6366727a27aa8888ca8d08f295ba1bad1af1b19c2dcacd4cd5cd620ce1631953644c968e712749992 ++
      wordBlock 12 1 0x832⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h1 : TetraIrreducible1Modes.m383.check models[0]! input1=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input2 : Chunk := ⟨0,
      wordBlock 12 60 0x3223b23b444c56956c64c6908918d98daa48b22c91d206566b178aa5cae1b0bca5d2ad5432344e695895a4ed230f615b1ad23642d67681bb1bcad3a45496897928d2a64ac9d12d643204486917b2890a4cad9d22d6c64eb23c95 ++
      wordBlock 12 29 0x8deaded6b5596887aa8888f2a60af1d10d5c0ce1631953644c9795992a89acec64d630d90de16b16c1b21b5⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h2 : TetraIrreducible1Modes.m389.check models[0]! input2=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input3 : Chunk := ⟨0,
      wordBlock 12 49 0x44c44e7b58918958968deaded6b0eb17519e6b278e8c3a59ae3d2cd550f315d1ae30430644144568e791796882883a63acbaccd15d62d650de16b1b564e691696a4ba4cb23c95d22d25⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h3 : TetraIrreducible1Modes.m394.check models[0]! input3=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input4 : Chunk := ⟨1,
      wordBlock 12 50 0xb04c85c8cd4c44b64c8958deade0eb0ee17519e3865456566b278e8c3ae3b0cca2ca5d2cd550f315d1ae30430667268e796882a63acbacccacd15d650de64e6967b2a4ba4cb23c95d25d6c⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h4 : TetraIrreducible1Modes.m394.check models[0]! input4=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input5 : Chunk := ⟨3,
      wordBlock 12 57 0x39e0f25598d10d916c3223b23b544c44e56c7b58918958968d9b22c9119d19e3843865416516566b278e8c2a59b0cca2ca5d2c1ae30444144567268e791796882accb19cacd621b564e6916967b2a4cad9c95d22d6c⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h5 : TetraIrreducible1Modes.m394.check models[0]! input5=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input6 : Chunk := ⟨7,
      wordBlock 12 58 0x2053233b33b556b56c56e6957b58958dd8deadeb22d6b19e3865415456b278e8c3ae3b0bca2ca5d550f30f515d15e1ab1ae791796882883acbaccd15d62d650dd0de16b16e1b31b54057b2802803ad9b23c95d22d25d6c⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h6 : TetraIrreducible1Modes.m394.check models[0]! input6=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input7 : Chunk := ⟨8,
      wordBlock 12 60 0x42e68c832af3d04d1dd4c3253b340656b56c56e8958968deaded6b0eb0ee17317519e3843865456b278e8c28c3ae3b0cca2ca5d2cd550f315d15e1ab1ae30468e796882acbacccacd15d650de16b16e1b3206696802c95d25d6c ++
      wordBlock 12 2 0x8eb163⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h7 : TetraIrreducible1Modes.m394.check models[0]! input7=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input8 : Chunk := ⟨9,
      wordBlock 12 55 0x41955d8d6c8ccabd4cd5d3253b556c56e7b58918958d98dd8deadec910ee17519e38654578e8c3ae3b0cca5d2cd550f30f515d15e1ae304791796883acbcacd15d650dd0de16e1b5401691803ad9c95d25d6c⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h8 : TetraIrreducible1Modes.m394.check models[0]! input8=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input9 : Chunk := ⟨10,
      wordBlock 12 60 0x21e54e81e8328d5a8cacec8cd04d4cd5d3223b540656c56e7b58918968dd8deadec910ee17519e3865415456b278e8c2b0cca2d2cd550f515d15e1ae30468e791796882b19cacd62d650dd0de16e1b5206691696802ad9d22d6c⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h9 : TetraIrreducible1Modes.m394.check models[0]! input9=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input10 : Chunk := ⟨11,
      wordBlock 12 58 0x7a2d5d3223233253b556b7b58918958968dd8deadeb22c91d6b0ee17519d5456b28c28c3ae3b0bca2ca5d550f30f515d1ab68e882883acbd15d62d650dd0de16b1b31b52064014056916967b2802803ad9b23c95d22d25⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h10 : TetraIrreducible1Modes.m394.check models[0]! input10=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input11 : Chunk := ⟨12,
      wordBlock 12 58 0x4ce54e82b88b8abb11ba3c8ccabd04d11d4c2033223b356b56c56e8918deadec91d6b0eb0ee1733865416b278e8c3ae3b0cca2d2c0f315e1ab1ae304796882883acbaccb19cacd620de16b16e1b3401691803ad9d22d6c⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h11 : TetraIrreducible1Modes.m394.check models[0]! input11=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input12 : Chunk := ⟨13,
      wordBlock 12 60 0x632af3d1dd5d3223233253b23b33b556b56c7b58918958ddb22d6b0eb17519d5415456b28c28c3ae3b0bb0cca2ca5d2cd550f30f515d1ab304882883acbb19cacd15d62d650dd16b1b31b54056917b2802803b23c95d22d25d6c ++
      wordBlock 12 2 0x3a3565⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h12 : TetraIrreducible1Modes.m394.check models[0]! input12=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input13 : Chunk := ⟨21,
      wordBlock 12 60 0x6758aba19a8bba3c2cc85cabd1dd5d3223233253b344e56b56e695895a4eb22d6b17317519e6b278ea59b0cca2ca5d2cd5515d15e1ab1ae304306441445796882883d15d62d6516b16e1b320420640140564e803b23c95d22d25⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h13 : TetraIrreducible1Modes.m394.check models[0]! input13=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input14 : Chunk := ⟨22,
      wordBlock 12 57 0x3a367568c81eb1ec2cd1dd4cd5d16c3223233b23b33b540344c56c64c6957b5895b2217519e38654578eb0bb0cca5d2cd5515d1ab1ae304306445796cacd15d651b31b52042064057b2802803a4cb23c95d22d25d6c⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h14 : TetraIrreducible1Modes.m394.check models[0]! input14=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input15 : Chunk := ⟨23,
      wordBlock 12 60 0x68c81981e82b833a19a73c2cd04d4cd5d3b544b44c44e56b56c56e64c6957b5806895d6b17317519d384541545651656a59b0cca5d2cd5515d15e304441445a63cacd15d6516b16e1b520420640140564e803a4ba4cc95d25d6c ++
      wordBlock 12 4 0x1ac28442b54e⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h15 : TetraIrreducible1Modes.m394.check models[0]! input15=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input16 : Chunk := ⟨24,
      wordBlock 12 57 0xc15c5521e67581d832a19b11b1ed5d1b23223b244e56c56e801891a4eb22c9117519e3865415456516b278ea59b0cca2d2cd5515d15e1ae304306441445796882b19cacd62d6516e20640140564e6917b2802d22d6c⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h16 : TetraIrreducible1Modes.m394.check models[0]! input16=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input17 : Chunk := ⟨25,
      wordBlock 12 59 0x11e4196417a281e8aba19a73b03b1ec85cabd1dd5d1b23223233253b244b56b695895b22d6b17519e3865456516b278ea59b0bca2ca5d5515d1ae306441796882883a63d15d62d6516b2064017b2802803a4bb23c95d22d25⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h17 : TetraIrreducible1Modes.m394.check models[0]! input17=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input18 : Chunk := ⟨26,
      wordBlock 12 60 0x50e40e11e1591631a342e54c81e82ba19a73b1eba3c2cd04d113223233b340444b56b56c891b22c91d6b17319e6516b278ea59b0bb0cca2d2c1ab1ae304306441796882a63b19cacd6216b1b3204206401691803a4bb23d22d6c⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h18 : TetraIrreducible1Modes.m394.check models[0]! input18=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input19 : Chunk := ⟨27,
      wordBlock 12 59 0x3630ab41d43547555d67568ccabd11d1d3223233b544c56b56c64c7b5805891895b22c91d6b17317519d3845415456b2b0bb0cca2ca5d2cd5515d304445882883b19cacd15d62d6516b1b5204405691a4cb23c95d22d25d6c⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h19 : TetraIrreducible1Modes.m394.check models[0]! input19=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input20 : Chunk := ⟨49,
      wordBlock 12 57 0x15a1631951a61a931e5a96757a98ab95aaf4b1ecabd5a3b556b7b58deaded6b0eb17519e33446965178e89aae3b0cca2d553a654d68a68e7918d3a61a63accd14d15d620de16b1b532644d64e691893a4cb23c95d22⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h20 : TetraIrreducible1Modes.m394.check models[0]! input20=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input21 : Chunk := ⟨50,
      wordBlock 12 60 0x5606748a8958990a74af4b18b1ec62d4c6906946957b08958dea48aded20d23d680eb17519e33033446878e89889aae3b0cca2d54d553a03a654854d68a68e8d3a63accd14d150de3203263b044856864a64e890a4cb23c94c95 ++
      wordBlock 12 3 0x99a360470⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h21 : TetraIrreducible1Modes.m394.check models[0]! input21=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input22 : Chunk := ⟨52,
      wordBlock 12 60 0x37415a6758a88d1a74af4ca8ca9d1ad4cd5a0da1693226907b07b47b5895a48adad6919e33446846965178a78e89889aae1b0cd543a03a668a68e791a61accd14d621b53b03b444844d56964a64e6918908daa4cb21c94c95d22⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h22 : TetraIrreducible1Modes.m394.check models[0]! input22=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input23 : Chunk := ⟨56,
      wordBlock 12 60 0x58d23542b4cd56168d88a8ca993b1ac8dcabcd4d4d0da1691b43223236957b5adaadeb22d69d6b0eb17519e40d78a78e813ae1ae3ca2d54d550f515e1ab3a654d68a79181a8d3accd15d620de16b1b53b45698938dab23c95d22⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h23 : TetraIrreducible1Modes.m394.check models[0]! input23=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input24 : Chunk := ⟨57,
      wordBlock 12 52 0x21eaf4ca86957b4ad8adaadeb20d20d68d6b17519e22633033440878e81089aae3b0cca2d54d5515e1ab2303a642854854d68a68e81881a8d08d3accd14d150de16b3203b45688908d88dac94c95⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h24 : TetraIrreducible1Modes.m394.check models[0]! input24=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input25 : Chunk := ⟨58,
      wordBlock 12 60 0x21874e7a9830a8cba1c8dca8ca9cabd4dd613b57b5ad8adeb20d20d68d690eb17519e22033033440878e810813898ae1ae3b0cd550f515e2303a642842954854d7918188d08d3d14d150de1b53205685696918908938d8c94c95⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h25 : TetraIrreducible1Modes.m394.check models[0]! input25=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input26 : Chunk := ⟨59,
      wordBlock 12 58 0x7a98288308a88caad1b14ca8d1ad4dd5a1693223b56907b5ad8adaaded6917519e22022633440878e81089889aae1b0cca2d550f515e2303a642854d68a68e79181881a8d0d14d620de1b55696918908d88dab21c94d22⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h26 : TetraIrreducible1Modes.m394.check models[0]! input26=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input27 : Chunk := ⟨60,
      wordBlock 12 57 0x82888a8ca993b1aca8ca9d1a3223b556b7b5ad8adaadec91d6b0eb17522022640840d78a81081389889aae1ae3ca2d550f51ab23042842954d68a68e81881a8d08d3d15d620de16b1b56918908938d88dab23c95d22⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h27 : TetraIrreducible1Modes.m394.check models[0]! input27=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input28 : Chunk := ⟨61,
      wordBlock 12 56 0x5ab7a68888c8ac8ad4b1aca8cab1691b43227b4ad8adec93d69d6b0eb19e22033440878e81389889aae1ae3b0cca2d5415e1ab2303a642842968a8188d08d3accd14d620de16b3b45696918908938d8b21c94d22⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h28 : TetraIrreducible1Modes.m394.check models[0]! input28=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input29 : Chunk := ⟨62,
      wordBlock 12 60 0x88a993ad3b18ba3c8dca8ca9cabd4dd5a0da1693233b56907b5adad20d68d69d6b0eb17533033440d78a81389889aae3b0cca2d54d550f51ab54854d68a81a8d3d14d15d6216b1b53205685696918908938dab21b23c94c95d22 ++
      wordBlock 12 5 0x31842b43568d7a2⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h29 : TetraIrreducible1Modes.m394.check models[0]! input29=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

theorem span374 : TetraIrreducible1Modes.m374.Ranked models[0]! TetraPrefixes.p21 33 34 :=
  (ModeRow.Ranked.leaf (j:=33) (ids:=TetraPrefixes.p21) input0 (by decide +kernel) h0)

theorem span383 : TetraIrreducible1Modes.m383.Ranked models[0]! TetraPrefixes.p0 0 1 :=
  (ModeRow.Ranked.leaf (j:=0) (ids:=TetraPrefixes.p0) input1 (by decide +kernel) h1)

theorem span389 : TetraIrreducible1Modes.m389.Ranked models[0]! TetraPrefixes.p0 0 1 :=
  (ModeRow.Ranked.leaf (j:=0) (ids:=TetraPrefixes.p0) input2 (by decide +kernel) h2)

theorem span394 : TetraIrreducible1Modes.m394.Ranked models[0]! TetraPrefixes.p12 0 27 :=
  (((((ModeRow.Ranked.leaf (j:=0) (ids:=TetraPrefixes.p12) input3 (by decide +kernel) h3).append ((ModeRow.Ranked.leaf (j:=1) (ids:=TetraPrefixes.p12) input4 (by decide +kernel) h4).append (ModeRow.Ranked.leaf (j:=2) (ids:=TetraPrefixes.p12) input5 (by decide +kernel) h5))).append ((ModeRow.Ranked.leaf (j:=3) (ids:=TetraPrefixes.p12) input6 (by decide +kernel) h6).append ((ModeRow.Ranked.leaf (j:=4) (ids:=TetraPrefixes.p12) input7 (by decide +kernel) h7).append (ModeRow.Ranked.leaf (j:=5) (ids:=TetraPrefixes.p12) input8 (by decide +kernel) h8)))).append (((ModeRow.Ranked.leaf (j:=6) (ids:=TetraPrefixes.p12) input9 (by decide +kernel) h9).append ((ModeRow.Ranked.leaf (j:=7) (ids:=TetraPrefixes.p12) input10 (by decide +kernel) h10).append (ModeRow.Ranked.leaf (j:=8) (ids:=TetraPrefixes.p12) input11 (by decide +kernel) h11))).append (((ModeRow.Ranked.leaf (j:=9) (ids:=TetraPrefixes.p12) input12 (by decide +kernel) h12).append (ModeRow.Ranked.leaf (j:=10) (ids:=TetraPrefixes.p12) input13 (by decide +kernel) h13)).append ((ModeRow.Ranked.leaf (j:=11) (ids:=TetraPrefixes.p12) input14 (by decide +kernel) h14).append (ModeRow.Ranked.leaf (j:=12) (ids:=TetraPrefixes.p12) input15 (by decide +kernel) h15))))).append ((((ModeRow.Ranked.leaf (j:=13) (ids:=TetraPrefixes.p12) input16 (by decide +kernel) h16).append ((ModeRow.Ranked.leaf (j:=14) (ids:=TetraPrefixes.p12) input17 (by decide +kernel) h17).append (ModeRow.Ranked.leaf (j:=15) (ids:=TetraPrefixes.p12) input18 (by decide +kernel) h18))).append (((ModeRow.Ranked.leaf (j:=16) (ids:=TetraPrefixes.p12) input19 (by decide +kernel) h19).append (ModeRow.Ranked.leaf (j:=17) (ids:=TetraPrefixes.p12) input20 (by decide +kernel) h20)).append ((ModeRow.Ranked.leaf (j:=18) (ids:=TetraPrefixes.p12) input21 (by decide +kernel) h21).append (ModeRow.Ranked.leaf (j:=19) (ids:=TetraPrefixes.p12) input22 (by decide +kernel) h22)))).append (((ModeRow.Ranked.leaf (j:=20) (ids:=TetraPrefixes.p12) input23 (by decide +kernel) h23).append ((ModeRow.Ranked.leaf (j:=21) (ids:=TetraPrefixes.p12) input24 (by decide +kernel) h24).append (ModeRow.Ranked.leaf (j:=22) (ids:=TetraPrefixes.p12) input25 (by decide +kernel) h25))).append (((ModeRow.Ranked.leaf (j:=23) (ids:=TetraPrefixes.p12) input26 (by decide +kernel) h26).append (ModeRow.Ranked.leaf (j:=24) (ids:=TetraPrefixes.p12) input27 (by decide +kernel) h27)).append ((ModeRow.Ranked.leaf (j:=25) (ids:=TetraPrefixes.p12) input28 (by decide +kernel) h28).append (ModeRow.Ranked.leaf (j:=26) (ids:=TetraPrefixes.p12) input29 (by decide +kernel) h29))))))


end Seven.GateBits.TetraIrreducible1Rows5
