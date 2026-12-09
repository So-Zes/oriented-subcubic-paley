module

public import Draft.Core.GateComputedColumn
public import Draft.Core.GateRowsData.Suffix21121
public import Draft.Core.GateRankedSpan
public import Draft.Core.GateRowsData.AlphaIrreducible10Modes
public import Draft.Core.GateRowsData.AlphaPrefixLists

@[expose] public section

/-! # Scalar-representative centre-word blocks -/

namespace Seven.GateBits.AlphaIrreducible10Rows0

def input0 : Chunk := ⟨0,
      wordBlock 15 60 0x7320ea31dd1c234850d2a325664c2c9959335687ad11ea88b5322a82dc62b9ab7457055e15ec60d8d833476711ce9c5e5940c31ae7104e9861184caaa1e774530aee68a285a5400ad6963636366e913a4a81b5080b0b583b38807324ea261404cd2a2375102a64dc64c15b8c031b26712 ++
      wordBlock 15 60 0x332481d911b224044c889d91b22b6464c8c9d9a44b4ad6b5af2b5ed2401b815b03da2404489895b1326344c6c98da51bda9325276a5ed59dab695900b22592274406912d237a56f58deb49d6b650a4a8295a92c645c44bc89a1936326e8d31926725034a10d4ad2c625ac4c6adc21b883 ++
      wordBlock 15 25 0x2830634d10a264150d3c29b646b254eb4c2a0256a0b189ba14e94a1094ac2c2a70850bc250e4cd4aa038a1088d9912⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h0 : AlphaIrreducible10Modes.m920.check models[1]! input0=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input1 : Chunk := ⟨0,
      wordBlock 15 38 0x16a64cd1206c446ccc9202d40ec856d13b236456c9006e056c0f6895b1325318ac2a943850a4a82963234326e8d319274e5086b0b211a428698593354b1b17923636b592564ccad⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h1 : AlphaIrreducible10Modes.m922.check models[1]! input1=true := by
  apply ModeRow.check_shared (columns := Suffix21121.fits)
  all_goals decide +kernel

def input2 : Chunk := ⟨1,
      wordBlock 15 37 0x2d4c843d0ab081b11ad30366400c892076448089d91b240ad81ed1200ad41a1c85090bc1339274e5086b0b16314234951856b4b1b171234366e9133b284052b70a02656ccd2⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h2 : AlphaIrreducible10Modes.m922.check models[1]! input2=true := by
  apply ModeRow.check_shared (columns := Suffix21121.fits)
  all_goals decide +kernel

def input3 : Chunk := ⟨3,
      wordBlock 15 38 0x16ad44c89999334481b1900332480b513b2364815b03da256c4c92c6298c542142f02b525e44d0ca95a5ac50a1a17a4a1995993354a1695002c6c6e913a4a840585ab592656ccd2⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h3 : AlphaIrreducible10Modes.m922.check models[1]! input3=true := by
  apply ModeRow.check_shared (columns := Suffix21121.fits)
  all_goals decide +kernel

def input4 : Chunk := ⟨7,
      wordBlock 15 36 0x3224646d0ada26444ed02b607b4489895a5404ad4284252b10a121781711363299c96314a8c99585400ad6971236366e9133b27495080a56d632428085ed2a26656ccd2⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h4 : AlphaIrreducible10Modes.m922.check models[1]! input4=true := by
  apply ModeRow.check_shared (columns := Suffix21121.fits)
  all_goals decide +kernel

def input5 : Chunk := ⟨8,
      wordBlock 15 37 0x191b332480b50ada23646c902b607b44ad89925404b189ba14c629d2a545ccd42b525e454ad2d62850d0bd250ccacc99aa50b4a80163636366e9131b295b5ac90a0217b4cad⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h5 : AlphaIrreducible10Modes.m922.check models[1]! input5=true := by
  apply ModeRow.check_shared (columns := Suffix21121.fits)
  all_goals decide +kernel

def input6 : Chunk := ⟨10,
      wordBlock 15 35 0x128d0c80191b33247649016a15b44ec8d92016c036885b1202244ca1c951730a8a8296322e226c64dd1a74e5034a10e11a4c2c2a0058d8bc9274952b6b5921404a89⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h6 : AlphaIrreducible10Modes.m922.check models[1]! input6=true := by
  apply ModeRow.check_shared (columns := Suffix21121.fits)
  all_goals decide +kernel

def input7 : Chunk := ⟨14,
      wordBlock 15 42 0x1d475d05c235858f181e686ce2b9d3348d34896b5af6b693252f6aded92b7489695bd6b6c2bb1b331ab7086ee8e87ad505ba2b857b3a73076635ae649d323a89a1ed446ea64dc64ba25856f1b26712⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h7 : AlphaIrreducible10Modes.m922.check models[1]! input7=true := by
  apply ModeRow.check_shared (columns := Suffix21121.fits)
  all_goals decide +kernel

def input8 : Chunk := ⟨15,
      wordBlock 15 41 0x399575115bcac8d614ec2c78c433a632766b5af6b693252f6aded644b489695bd6b6e10ae32e28460eae10dcc83a63751941d688f5445a991718b3a73076774943daa805d12c15b856f1806364⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h8 : AlphaIrreducible10Modes.m922.check models[1]! input8=true := by
  apply ModeRow.check_shared (columns := Suffix21121.fits)
  all_goals decide +kernel

def input9 : Chunk := ⟨17,
      wordBlock 15 43 0xe64697a54cca9eb6442e8d6310c953a56b5acb2766880d225a56bcad7b494bda98056f6d200e109dd0dcd4ce9543d688f54c8b8c5735708f630660ece101cc93ba4a1ed5326a8060adc6018d933896749⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h9 : AlphaIrreducible10Modes.m922.check models[1]! input9=true := by
  apply ModeRow.check_shared (columns := Suffix21121.fits)
  all_goals decide +kernel

def input10 : Chunk := ⟨21,
      wordBlock 15 40 0xb2358c43254b3a46912d6b5ed6d264a5ed5bdac89591bc95b9527489695bd6b6ea2ee32e28460eac2adc41b99075195116a645c62c23d8c1b1b0671160ece201dd2511baa017193056e712⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h10 : AlphaIrreducible10Modes.m922.check models[1]! input10=true := by
  apply ModeRow.check_shared (columns := Suffix21121.fits)
  all_goals decide +kernel

def input11 : Chunk := ⟨22,
      wordBlock 15 35 0x14bd3142e95ad699ad65a403489695af69297b56f6c95ba56f5adb0ae75175405c41d0f5c1578a1b1b0668ece22c2b5cc93a89774943da88dd4c9aa01734b1806364⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h11 : AlphaIrreducible10Modes.m922.check models[1]! input11=true := by
  apply ModeRow.check_shared (columns := Suffix21121.fits)
  all_goals decide +kernel

def input12 : Chunk := ⟨24,
      wordBlock 15 40 0xa233646ae8d6910d234d225ad6bdada4c949dab3b6549d201a44b5adb993a0e7540708eb1ab7106ee8ea82dd15c6c19c473a73076635ae201cc93a64751341da88ddc64c2b78c031b26712⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h12 : AlphaIrreducible10Modes.m922.check models[1]! input12=true := by
  apply ModeRow.check_shared (columns := Suffix21121.fits)
  all_goals decide +kernel

def input13 : Chunk := ⟨0,
      wordBlock 15 60 0xa1e5446aa675503b8c17347054e11ac2b38a17181e363ce219d30b199713343ab0b963330707088e651d46bba585e3335a88c54caaa0582a3140e3612a0056b4b1b179236366e9133b27495080a56d6b23076635ae201cc93a89774932b687b511ba9937192e89615bc6018d933896749 ++
      wordBlock 15 60 0x5298d225ad6b9ac750af6b600dc0ad81ed0aa6168c480895b132651acccea4c94bdaa8d56f6b237711b154e359c95b9c0f4806912d2b7ad6ca1595032b5858d4b881795343c6c68dd126354ce8a07942329595856b181854b1ac708ce655d443ba2846b0a161794a1e951130ae668d074 ++
      wordBlock 15 16 0xba359aa75ac942e503b08cc8d695a2332480b50ada24044ec8d91315a874⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h13 : AlphaIrreducible10Modes.m924.check models[1]! input13=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input14 : Chunk := ⟨0,
      wordBlock 15 36 0x3224646ccc91a0944c889d91b240ad885b1226256c4c998253090a14950534326e8d319274e5034a10d6164234850d286666a95ad2c6c5c48bc9295b58c8b59217b4a89⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h14 : AlphaIrreducible10Modes.m928.check models[1]! input14=true := by
  apply ModeRow.check_shared (columns := Suffix21121.fits)
  all_goals decide +kernel

def input15 : Chunk := ⟨1,
      wordBlock 15 41 0x421e85c11322511981b320064490ada23644ec8d914292b5b58db00da056c22485811b48ad4171634390a11339274e5086b0b16314234951932b0a8015ad2c6c686cdd2263650370a02656ccd2⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h15 : AlphaIrreducible10Modes.m928.check models[1]! input15=true := by
  apply ModeRow.check_shared (columns := Suffix21121.fits)
  all_goals decide +kernel

def input16 : Chunk := ⟨3,
      wordBlock 15 40 0x99d86648d04a24044ec8d914a92b64815b03da16042e4885b12b626496313742a108ad49791343299c94ad2c62850d28665664cd5285a5400b1b1712374898d933b2749508108da17b4c2d⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h16 : AlphaIrreducible10Modes.m928.check models[1]! input16=true := by
  apply ModeRow.check_shared (columns := Suffix21121.fits)
  all_goals decide +kernel

def input17 : Chunk := ⟨7,
      wordBlock 15 48 0x44e8a50e16342d085c11216254c4c89533338888d97093224646d03b215b44c889d9429294054c8ad6d6292c6d815b03da15242c089011226256c6892b50a5621421711363299c96314a8c99585400ad69ba44e92a10217b4cd2⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h17 : AlphaIrreducible10Modes.m928.check models[1]! input17=true := by
  apply ModeRow.check_shared (columns := Suffix21121.fits)
  all_goals decide +kernel

def input18 : Chunk := ⟨8,
      wordBlock 15 43 0x13054c8d999234126e251b226095280a5496a940ad85c91202256c4c98da51bda54dcae42a0298c654595a92e226864d8cad62850d0bd250ccacc99aa50b4a801636374898d93a4a95b585ab5921404c2d⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h18 : AlphaIrreducible10Modes.m928.check models[1]! input18=true := by
  apply ModeRow.check_shared (columns := Suffix21121.fits)
  all_goals decide +kernel

def input19 : Chunk := ⟨10,
      wordBlock 15 40 0x815712a4cc9207644c88d914092b49582500b624044898d13289254da9582a0a5c44d8c9ba34c649d39421ac2c846930b0a1695002b5a58d8b89179236369d2540dac64846d0a02544cc2d⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h19 : AlphaIrreducible10Modes.m928.check models[1]! input19=true := by
  apply ModeRow.check_shared (columns := Suffix21121.fits)
  all_goals decide +kernel

def input20 : Chunk := ⟨14,
      wordBlock 15 45 0x54e9ba358dd3481eb4c6b5ae96e82dd2f6b225646ee76dd2dc16d84b7244e6b6ceeda44b48de95bd636c2b9cc9d4cdc23b8d998d5b843774743d6e6ae15ece9cc1d9cc93a647513446ea64dc64ba2582b71b26689⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h20 : AlphaIrreducible10Modes.m928.check models[1]! input20=true := by
  apply ModeRow.check_shared (columns := Suffix21121.fits)
  all_goals decide +kernel

def input21 : Chunk := ⟨15,
      wordBlock 15 45 0x591ac621a469ad6ba5b7b49416e93252f6ada55bdac695912b8db8a931bb64adceeda44b4adeb5bc5098d9b38b38437320e98dd465075a23d5116a64611ec2bd8c1983b30ad635ae101d323ba4aa01734b056e364⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h21 : AlphaIrreducible10Modes.m928.check models[1]! input21=true := by
  apply ModeRow.check_shared (columns := Suffix21121.fits)
  all_goals decide +kernel

def input22 : Chunk := ⟨17,
      wordBlock 15 44 0x772353d6c88591aba358c43354e772d2b5ad65a44b4ad70a4f69293b5676b20173b705b62b6c66d92b739b6752d225ad91c213ba1a1eb447ae315cd5c50cc1d9c20399277495102a64d500c15b8c031b26689⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h22 : AlphaIrreducible10Modes.m928.check models[1]! input22=true := by
  apply ModeRow.check_shared (columns := Suffix21121.fits)
  all_goals decide +kernel

def input23 : Chunk := ⟨21,
      wordBlock 15 41 0x6732d235ad6697b5912b2378a9319b64add2b7ad275add501c508c2adc41b990751941d6a22d4c8b8c582af08f6306c6c19c4583b30ad635ae101c403a64751341da87b511ba881734b056e749⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h23 : AlphaIrreducible10Modes.m928.check models[1]! input23=true := by
  apply ModeRow.check_shared (columns := Suffix21121.fits)
  all_goals decide +kernel

def input24 : Chunk := ⟨22,
      wordBlock 15 45 0x3488b2219dcb481eb19d6b3ad8dd4dbcad7b24f69297b5509aded634ac8de2b6c95b9d4b48de95bd637ad275adbba1a99b9d29855b883a1eb8a1b1b0668ece22e201cc93a897749446ea64d500b9a5846f1806364⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h24 : AlphaIrreducible10Modes.m928.check models[1]! input24=true := by
  apply ModeRow.check_shared (columns := Suffix21121.fits)
  all_goals decide +kernel

def input25 : Chunk := ⟨24,
      wordBlock 15 43 0xf68aa8464a9ca91a469a44bd927b5b416e9325276aa13646ee96e12dc6ed92033bb6912d2b7ac6f5a4d073c23ac2adc21bba3aa0b7457055e15ece22c1d9c40399274c9446ea805c64c5018c031b26689⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h25 : AlphaIrreducible10Modes.m928.check models[1]! input25=true := by
  apply ModeRow.check_shared (columns := Suffix21121.fits)
  all_goals decide +kernel

def input26 : Chunk := ⟨0,
      wordBlock 15 42 0xb071a0e40e885654a1ac15803d00d6054c2c6890b12a62674c8522366448c8d999240ec899113b2364805b10b6244c6c9285ca0761199795343c98d56b1cace2b5a58d8dd2274952b70bda656ccd2⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h26 : AlphaIrreducible10Modes.m930.check models[1]! input26=true := by
  apply ModeRow.check_shared (columns := Suffix21121.fits)
  all_goals decide +kernel

def input27 : Chunk := ⟨1,
      wordBlock 15 38 0x16a6402b85c5288e60acc889940446cc89199242b688d9132236480370b4a2402670995056b0b88281e508cb18211ac28585e52b38a1695002b5a58d8b89179234366e9133b2c2d⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h27 : AlphaIrreducible10Modes.m930.check models[1]! input27=true := by
  apply ModeRow.check_shared (columns := Suffix21121.fits)
  all_goals decide +kernel

def input28 : Chunk := ⟨3,
      wordBlock 15 45 0x2d5181532b88c801992405a88d913b26404ec8ad92016c0ad81ed0b4a216c489285cb584b1a971036346e8931aa674503ca11a1794ca999a250b4ad696362e245e48dd226364cec9d254202c64846d0a0217b4a89⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h28 : AlphaIrreducible10Modes.m930.check models[1]! input28=true := by
  apply ModeRow.check_shared (columns := Suffix21121.fits)
  all_goals decide +kernel

def input29 : Chunk := ⟨7,
      wordBlock 15 38 0xc89191b3324899113b2364891312b6264ca80363099c2654142b2b585c4140f284652b2b18211ac28585e52a20a8015ad2c6c5c48bc91a1b363699d940dac2d5ac90a0217b4ac9⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h29 : AlphaIrreducible10Modes.m930.check models[1]! input29=true := by
  apply ModeRow.check_shared (columns := Suffix21121.fits)
  all_goals decide +kernel

theorem span920 : AlphaIrreducible10Modes.m920.Ranked models[1]! AlphaPrefixes.p0 0 1 :=
  (ModeRow.Ranked.leaf (j:=0) (ids:=AlphaPrefixes.p0) input0 (by decide +kernel) h0)

theorem span922 : AlphaIrreducible10Modes.m922.Ranked models[1]! AlphaPrefixes.p31 0 12 :=
  ((((ModeRow.Ranked.leaf (j:=0) (ids:=AlphaPrefixes.p31) input1 (by decide +kernel) h1).append ((ModeRow.Ranked.leaf (j:=1) (ids:=AlphaPrefixes.p31) input2 (by decide +kernel) h2).append (ModeRow.Ranked.leaf (j:=2) (ids:=AlphaPrefixes.p31) input3 (by decide +kernel) h3))).append ((ModeRow.Ranked.leaf (j:=3) (ids:=AlphaPrefixes.p31) input4 (by decide +kernel) h4).append ((ModeRow.Ranked.leaf (j:=4) (ids:=AlphaPrefixes.p31) input5 (by decide +kernel) h5).append (ModeRow.Ranked.leaf (j:=5) (ids:=AlphaPrefixes.p31) input6 (by decide +kernel) h6)))).append (((ModeRow.Ranked.leaf (j:=6) (ids:=AlphaPrefixes.p31) input7 (by decide +kernel) h7).append ((ModeRow.Ranked.leaf (j:=7) (ids:=AlphaPrefixes.p31) input8 (by decide +kernel) h8).append (ModeRow.Ranked.leaf (j:=8) (ids:=AlphaPrefixes.p31) input9 (by decide +kernel) h9))).append ((ModeRow.Ranked.leaf (j:=9) (ids:=AlphaPrefixes.p31) input10 (by decide +kernel) h10).append ((ModeRow.Ranked.leaf (j:=10) (ids:=AlphaPrefixes.p31) input11 (by decide +kernel) h11).append (ModeRow.Ranked.leaf (j:=11) (ids:=AlphaPrefixes.p31) input12 (by decide +kernel) h12)))))

theorem span924 : AlphaIrreducible10Modes.m924.Ranked models[1]! AlphaPrefixes.p0 0 1 :=
  (ModeRow.Ranked.leaf (j:=0) (ids:=AlphaPrefixes.p0) input13 (by decide +kernel) h13)

theorem span928 : AlphaIrreducible10Modes.m928.Ranked models[1]! AlphaPrefixes.p31 0 12 :=
  ((((ModeRow.Ranked.leaf (j:=0) (ids:=AlphaPrefixes.p31) input14 (by decide +kernel) h14).append ((ModeRow.Ranked.leaf (j:=1) (ids:=AlphaPrefixes.p31) input15 (by decide +kernel) h15).append (ModeRow.Ranked.leaf (j:=2) (ids:=AlphaPrefixes.p31) input16 (by decide +kernel) h16))).append ((ModeRow.Ranked.leaf (j:=3) (ids:=AlphaPrefixes.p31) input17 (by decide +kernel) h17).append ((ModeRow.Ranked.leaf (j:=4) (ids:=AlphaPrefixes.p31) input18 (by decide +kernel) h18).append (ModeRow.Ranked.leaf (j:=5) (ids:=AlphaPrefixes.p31) input19 (by decide +kernel) h19)))).append (((ModeRow.Ranked.leaf (j:=6) (ids:=AlphaPrefixes.p31) input20 (by decide +kernel) h20).append ((ModeRow.Ranked.leaf (j:=7) (ids:=AlphaPrefixes.p31) input21 (by decide +kernel) h21).append (ModeRow.Ranked.leaf (j:=8) (ids:=AlphaPrefixes.p31) input22 (by decide +kernel) h22))).append ((ModeRow.Ranked.leaf (j:=9) (ids:=AlphaPrefixes.p31) input23 (by decide +kernel) h23).append ((ModeRow.Ranked.leaf (j:=10) (ids:=AlphaPrefixes.p31) input24 (by decide +kernel) h24).append (ModeRow.Ranked.leaf (j:=11) (ids:=AlphaPrefixes.p31) input25 (by decide +kernel) h25)))))

theorem span930 : AlphaIrreducible10Modes.m930.Ranked models[1]! AlphaPrefixes.p31 0 4 :=
  (((ModeRow.Ranked.leaf (j:=0) (ids:=AlphaPrefixes.p31) input26 (by decide +kernel) h26).append (ModeRow.Ranked.leaf (j:=1) (ids:=AlphaPrefixes.p31) input27 (by decide +kernel) h27)).append ((ModeRow.Ranked.leaf (j:=2) (ids:=AlphaPrefixes.p31) input28 (by decide +kernel) h28).append (ModeRow.Ranked.leaf (j:=3) (ids:=AlphaPrefixes.p31) input29 (by decide +kernel) h29)))


end Seven.GateBits.AlphaIrreducible10Rows0
