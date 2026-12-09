module

public import Draft.Core.GateRowsData.Suffix211111
public import Draft.Core.GateRowsData.Suffix31111
public import Draft.Core.GateRankedSpan
public import Draft.Core.GateRowsData.AlphaIrreducible8Modes
public import Draft.Core.GateRowsData.AlphaPrefixLists

@[expose] public section

/-! # Scalar-representative centre-word blocks -/

namespace Seven.GateBits.AlphaIrreducible8Rows2

def input0 : Chunk := ⟨76,
      wordBlock 15 60 0x7510ea2dd4cbaa37740f2b1ecad074a233446a9305274a8c151d6a81d508aa3354a6c81dc45b8d97442e88dd2cc15982d708ae12bc2b3856b0b1e285c5418ab315a6303c6218d8b1b1e374c91192a72a4668acd199aa73596748cea39d8b3b9695ad633ad335acb0757106e642a22d505 ++
      wordBlock 15 26 0x2e853ca27b414c129885d0cba338acb19966b4ce29ac475b0eb626152c2b185ab1ac688ad221c22b8507110e269ccaba83⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h0 : AlphaIrreducible8Modes.m851.check models[1]! input0=true := by
  apply ModeRow.check_shared (columns := Suffix211111.fits)
  all_goals decide +kernel

def input1 : Chunk := ⟨0,
      wordBlock 15 25 0x2c1195eb30566434cae999c50aca8195052b5658d0d8d1ba34c689d313a7281a508ca579614c235850b0bd650d4cd1⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h1 : AlphaIrreducible8Modes.m853.check models[1]! input1=true := by
  apply ModeRow.check_shared (columns := Suffix31111.fits)
  all_goals decide +kernel

def input2 : Chunk := ⟨1,
      wordBlock 15 32 0x322a6e95339a763506aa5394ae2c1a585cb119633421e84470b1a242c48e899d287656acaf5991d32ba66b142c2a0a58d133a274c503ca10d4af4232⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h2 : AlphaIrreducible8Modes.m853.check models[1]! input2=true := by
  apply ModeRow.check_shared (columns := Suffix31111.fits)
  all_goals decide +kernel

def input3 : Chunk := ⟨3,
      wordBlock 15 27 0xa53161142a995332b466114cae999c50a4a1615052c6458d0d0c9b1a374499d13a628195034b0a6142c28685eb2866614cca9⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h3 : AlphaIrreducible8Modes.m853.check models[1]! input3=true := by
  apply ModeRow.check_shared (columns := Suffix31111.fits)
  all_goals decide +kernel

def input4 : Chunk := ⟨7,
      wordBlock 15 26 0x254f4af5983d308e64715052b5658d0b1a97152f2a6868d0f1ba2374698d133a274c5034a10d615ac63943d2a3a654ccd1⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h4 : AlphaIrreducible8Modes.m853.check models[1]! input4=true := by
  apply ModeRow.check_shared (columns := Suffix31111.fits)
  all_goals decide +kernel

def input5 : Chunk := ⟨8,
      wordBlock 15 29 0x28155088a1d14ae2c6c5abcb59a0194486891d133a566cad595eb308e6474cd628585414b191634343c6e8d3a72c2b58c7287a5474c2c⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h5 : AlphaIrreducible8Modes.m853.check models[1]! input5=true := by
  apply ModeRow.check_shared (columns := Suffix31111.fits)
  all_goals decide +kernel

def input6 : Chunk := ⟨9,
      wordBlock 15 31 0xa0d143a294c52b8b04560aac665abd0066054c4a9946b2a3654f4ad195eb30566474cae285650b0a8195052c6a5c54bca9a194c6a9d3a614ccd1⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h6 : AlphaIrreducible8Modes.m853.check models[1]! input6=true := by
  apply ModeRow.check_shared (columns := Suffix31111.fits)
  all_goals decide +kernel

def input7 : Chunk := ⟨10,
      wordBlock 15 33 0x17354064a11143a294c52b8b0456172c465abd00ca24344a9951b2a7a568cad5991d32b8a1496322c6a5e54d0d1a1e36346e8931aa74e5032b0a650f4cd1⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h7 : AlphaIrreducible8Modes.m853.check models[1]! input7=true := by
  apply ModeRow.check_shared (columns := Suffix31111.fits)
  all_goals decide +kernel

def input8 : Chunk := ⟨11,
      wordBlock 15 30 0x160ac01e815312a650eca85951b2bd660acc2398553214a14942b2a065414ad596322f2a6c68dd11ba34c6a9d3940d28435856b18e615ccd5⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h8 : AlphaIrreducible8Modes.m853.check models[1]! input8=true := by
  apply ModeRow.check_shared (columns := Suffix31111.fits)
  all_goals decide +kernel

def input9 : Chunk := ⟨12,
      wordBlock 15 31 0x58cd00ca8115064a1d16af40a9895328ca51a4a9e95a3308e6574cce99ac50b0a8195ab343c6c68dd11ba34c6899d13a6281a58c7286a615cc2c⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h9 : AlphaIrreducible8Modes.m853.check models[1]! input9=true := by
  apply ModeRow.check_shared (columns := Suffix31111.fits)
  all_goals decide +kernel

def input10 : Chunk := ⟨13,
      wordBlock 15 29 0x44a98deb2a16546ca9995a32bd66114c23985450b0a8195052b5658c8bca9a1936346e88dd1a6355032a069421ac2b58c72866615ccd5⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h10 : AlphaIrreducible8Modes.m853.check models[1]! input10=true := by
  apply ModeRow.check_shared (columns := Suffix31111.fits)
  all_goals decide +kernel

def input11 : Chunk := ⟨21,
      wordBlock 15 30 0x16a72d6685e328ca56acaf5984732ba66b142b2a065414ad59a1e36346e8940d281e5086a579615ac635ac708d6142c28694352a3a615cc2c⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h11 : AlphaIrreducible8Modes.m853.check models[1]! input11=true := by
  apply ModeRow.check_shared (columns := Suffix31111.fits)
  all_goals decide +kernel

def input12 : Chunk := ⟨22,
      wordBlock 15 35 0x102b8c81991a332a6c74dd2a23544e8a0554a32c6c5acd03d616ac42c94392b3656acaf5982b306a611cc86991d3338a1615055034a10d4af2d63846908d6142cc2b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h12 : AlphaIrreducible8Modes.m853.check models[1]! input12=true := by
  apply ModeRow.check_shared (columns := Suffix31111.fits)
  all_goals decide +kernel

def input13 : Chunk := ⟨23,
      wordBlock 15 32 0x286850d50af224346c6a0d543a294c58d8b53210f422b85530b16178c42c890b2a66568caf5982b3214a16150534326878dd1c235850b0a1a5474cd5⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h13 : AlphaIrreducible8Modes.m853.check models[1]! input13=true := by
  apply ModeRow.check_shared (columns := Suffix31111.fits)
  all_goals decide +kernel

def input14 : Chunk := ⟨24,
      wordBlock 15 36 0x3b44a1d14a3294e52b8b0896172c465abd0aa616344a9946b2a66568cad5983d30aa6434cae999d3358a14942c34346878d8d1ba25034a0794234235850b0bd650d4a8e⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h14 : AlphaIrreducible8Modes.m853.check models[1]! input14=true := by
  apply ModeRow.check_shared (columns := Suffix31111.fits)
  all_goals decide +kernel

def input15 : Chunk := ⟨25,
      wordBlock 15 34 0x1131a946529cb0896172d4e5acd08c6119c2a985a30bc6215ca23950b2a3656acaf5983d308a6154c2e990d3358a1595052b566864d8d1ba23746a06940f2843⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h15 : AlphaIrreducible8Modes.m853.check models[1]! input15=true := by
  apply ModeRow.check_shared (columns := Suffix31111.fits)
  all_goals decide +kernel

def input16 : Chunk := ⟨26,
      wordBlock 15 35 0x640d121a946529cad3163640348153088e118c28185530b462164a0c94452b46611cc86995d3358a14942c34326868d8d1ba23746a06940f284352bcb0ad6162c63⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h16 : AlphaIrreducible8Modes.m853.check models[1]! input16=true := by
  apply ModeRow.check_shared (columns := Suffix31111.fits)
  all_goals decide +kernel

def input17 : Chunk := ⟨27,
      wordBlock 15 30 0x111aa82b5298b1b201a442b8953288e546ca9995a33056642942c2a065414ad59a1934346e88dd1a8195034a10e11a4235850b28666164cd5⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h17 : AlphaIrreducible8Modes.m853.check models[1]! input17=true := by
  apply ModeRow.check_shared (columns := Suffix31111.fits)
  all_goals decide +kernel

def input18 : Chunk := ⟨49,
      wordBlock 15 31 0x5c38bd6191e374a7655339a82c50eaa5716232c5558cab53a11642ac890b133a511ca8d95c5307a617142b2c686c6931a274c503ca11611a4285⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h18 : AlphaIrreducible8Modes.m853.check models[1]! input18=true := by
  apply ModeRow.check_shared (columns := Suffix31111.fits)
  all_goals decide +kernel

def input19 : Chunk := ⟨50,
      wordBlock 15 30 0x1339a95c585d08ce17142f0890b122224646ce9541307a6174cd628585418b1a1ba04ce89d313a7281e508aa1194af2c6058c508d25444cd0⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h19 : AlphaIrreducible8Modes.m853.check models[1]! input19=true := by
  apply ModeRow.check_shared (columns := Suffix31111.fits)
  all_goals decide +kernel

def input20 : Chunk := ⟨51,
      wordBlock 15 39 0x99c13a5a76350eaa50d4a6295c583cb0b96232c665a9cb5796b3421e844708ae15042f0890b123226746888d912872542cae0983d30ba642ccce99ac50b0a8315ac3740a10e142ca88⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h20 : AlphaIrreducible8Modes.m853.check models[1]! input20=true := by
  apply ModeRow.check_shared (columns := Suffix31111.fits)
  all_goals decide +kernel

def input21 : Chunk := ⟨52,
      wordBlock 15 32 0x54c4b0796282c6c5a9cb57a10f42a085c10b8a24644c894392b2a60f4c8899193358a1615062b586c6931a26724ce89d316162c6058c50a165464cd0⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h21 : AlphaIrreducible8Modes.m853.check models[1]! input21=true := by
  apply ModeRow.check_shared (columns := Suffix31111.fits)
  all_goals decide +kernel

def input22 : Chunk := ⟨53,
      wordBlock 15 40 0x448698cd339a76350aaa169439287554c4b0796172c465a9d087a111c2a0858d0b4217142f0885713223644a23950b2b2a60f4c2e991132826544cd628565418b881b1a5086a1156314cd0⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h22 : AlphaIrreducible8Modes.m853.check models[1]! input22=true := by
  apply ModeRow.check_shared (columns := Suffix31111.fits)
  all_goals decide +kernel

def input23 : Chunk := ⟨54,
      wordBlock 15 32 0x4cc69d8d4a72b4c84570a1215042e285e112323674a3495c52bca6464ce22b5858d0b881790363498d1339274c5086a1194af2c2c58c508d21794cac⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h23 : AlphaIrreducible8Modes.m853.check models[1]! input23=true := by
  apply ModeRow.check_shared (columns := Suffix31111.fits)
  all_goals decide +kernel

def input24 : Chunk := ⟨55,
      wordBlock 15 30 0xcca9b9044e89831415a85550b4a5314ae42e2890b1222264468c95412b425714af2991850acb1a1b1a374099c9422ac2c58c50bca5444cac⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h24 : AlphaIrreducible8Modes.m853.check models[1]! input24=true := by
  apply ModeRow.check_shared (columns := Suffix31111.fits)
  all_goals decide +kernel

def input25 : Chunk := ⟨56,
      wordBlock 15 32 0x32346c18d871ba540eaa15543aa94358d8b57a0794485944728d2611ccce99ac50acb1a1795343c6c68d8f26344e989d39422ac62943d2b3a615ccac⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h25 : AlphaIrreducible8Modes.m853.check models[1]! input25=true := by
  apply ModeRow.check_shared (columns := Suffix31111.fits)
  all_goals decide +kernel

def input26 : Chunk := ⟨57,
      wordBlock 15 29 0x284452b8b1b207944888919132251a4aa095c1307a611942c2a0c58d0b881a1e363c6e81339274c4e9ca115615ac2c58c7287a5444cac⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h26 : AlphaIrreducible8Modes.m853.check models[1]! input26=true := by
  apply ModeRow.check_shared (columns := Suffix31111.fits)
  all_goals decide +kernel

def input27 : Chunk := ⟨58,
      wordBlock 15 34 0xbc41b06374a98cd422295c585cb11962aac655abcb59a015c42c890b12322644a34950b2b425704c1e985c50acad617102f205e54d0f1ba04cea9d39422ca88⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h27 : AlphaIrreducible8Modes.m853.check models[1]! input27=true := by
  apply ModeRow.check_shared (columns := Suffix31111.fits)
  all_goals decide +kernel

def input28 : Chunk := ⟨59,
      wordBlock 15 34 0xc8d1a0c372a6e9533028345084a1d14a6295c585cb11962aac665abd007a07944888959133a51a4ae2983d321666b15062b585c40bc81a1e363499d53a74a1e⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h28 : AlphaIrreducible8Modes.m853.check models[1]! input28=true := by
  apply ModeRow.check_shared (columns := Suffix31111.fits)
  all_goals decide +kernel

def input29 : Chunk := ⟨60,
      wordBlock 15 33 0x101e2e2c5cc8bc417a03234688cdd2a01e42bca1694a1ac6b803d03ca215c4858911133a546cae2984650aca831790363499c933aa74e5086b0ad6314c2b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h29 : AlphaIrreducible8Modes.m853.check models[1]! input29=true := by
  apply ModeRow.check_shared (columns := Suffix31111.fits)
  all_goals decide +kernel

theorem span851 : AlphaIrreducible8Modes.m851.Ranked models[1]! AlphaPrefixes.p32 33 34 :=
  (ModeRow.Ranked.leaf (j:=33) (ids:=AlphaPrefixes.p32) input0 (by decide +kernel) h0)

theorem span853 : AlphaIrreducible8Modes.m853.Ranked models[1]! AlphaPrefixes.p312 0 29 :=
  (((((ModeRow.Ranked.leaf (j:=0) (ids:=AlphaPrefixes.p312) input1 (by decide +kernel) h1).append ((ModeRow.Ranked.leaf (j:=1) (ids:=AlphaPrefixes.p312) input2 (by decide +kernel) h2).append (ModeRow.Ranked.leaf (j:=2) (ids:=AlphaPrefixes.p312) input3 (by decide +kernel) h3))).append (((ModeRow.Ranked.leaf (j:=3) (ids:=AlphaPrefixes.p312) input4 (by decide +kernel) h4).append (ModeRow.Ranked.leaf (j:=4) (ids:=AlphaPrefixes.p312) input5 (by decide +kernel) h5)).append ((ModeRow.Ranked.leaf (j:=5) (ids:=AlphaPrefixes.p312) input6 (by decide +kernel) h6).append (ModeRow.Ranked.leaf (j:=6) (ids:=AlphaPrefixes.p312) input7 (by decide +kernel) h7)))).append (((ModeRow.Ranked.leaf (j:=7) (ids:=AlphaPrefixes.p312) input8 (by decide +kernel) h8).append ((ModeRow.Ranked.leaf (j:=8) (ids:=AlphaPrefixes.p312) input9 (by decide +kernel) h9).append (ModeRow.Ranked.leaf (j:=9) (ids:=AlphaPrefixes.p312) input10 (by decide +kernel) h10))).append (((ModeRow.Ranked.leaf (j:=10) (ids:=AlphaPrefixes.p312) input11 (by decide +kernel) h11).append (ModeRow.Ranked.leaf (j:=11) (ids:=AlphaPrefixes.p312) input12 (by decide +kernel) h12)).append ((ModeRow.Ranked.leaf (j:=12) (ids:=AlphaPrefixes.p312) input13 (by decide +kernel) h13).append (ModeRow.Ranked.leaf (j:=13) (ids:=AlphaPrefixes.p312) input14 (by decide +kernel) h14))))).append ((((ModeRow.Ranked.leaf (j:=14) (ids:=AlphaPrefixes.p312) input15 (by decide +kernel) h15).append ((ModeRow.Ranked.leaf (j:=15) (ids:=AlphaPrefixes.p312) input16 (by decide +kernel) h16).append (ModeRow.Ranked.leaf (j:=16) (ids:=AlphaPrefixes.p312) input17 (by decide +kernel) h17))).append (((ModeRow.Ranked.leaf (j:=17) (ids:=AlphaPrefixes.p312) input18 (by decide +kernel) h18).append (ModeRow.Ranked.leaf (j:=18) (ids:=AlphaPrefixes.p312) input19 (by decide +kernel) h19)).append ((ModeRow.Ranked.leaf (j:=19) (ids:=AlphaPrefixes.p312) input20 (by decide +kernel) h20).append (ModeRow.Ranked.leaf (j:=20) (ids:=AlphaPrefixes.p312) input21 (by decide +kernel) h21)))).append ((((ModeRow.Ranked.leaf (j:=21) (ids:=AlphaPrefixes.p312) input22 (by decide +kernel) h22).append (ModeRow.Ranked.leaf (j:=22) (ids:=AlphaPrefixes.p312) input23 (by decide +kernel) h23)).append ((ModeRow.Ranked.leaf (j:=23) (ids:=AlphaPrefixes.p312) input24 (by decide +kernel) h24).append (ModeRow.Ranked.leaf (j:=24) (ids:=AlphaPrefixes.p312) input25 (by decide +kernel) h25))).append (((ModeRow.Ranked.leaf (j:=25) (ids:=AlphaPrefixes.p312) input26 (by decide +kernel) h26).append (ModeRow.Ranked.leaf (j:=26) (ids:=AlphaPrefixes.p312) input27 (by decide +kernel) h27)).append ((ModeRow.Ranked.leaf (j:=27) (ids:=AlphaPrefixes.p312) input28 (by decide +kernel) h28).append (ModeRow.Ranked.leaf (j:=28) (ids:=AlphaPrefixes.p312) input29 (by decide +kernel) h29))))))


end Seven.GateBits.AlphaIrreducible8Rows2
