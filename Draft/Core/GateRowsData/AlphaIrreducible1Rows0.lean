module

public import Draft.Core.GateComputedColumn
public import Draft.Core.GateRowsData.Suffix22111
public import Draft.Core.GateRankedSpan
public import Draft.Core.GateRowsData.AlphaIrreducible1Modes
public import Draft.Core.GateRowsData.AlphaPrefixLists

@[expose] public section

/-! # Scalar-representative centre-word blocks -/

namespace Seven.GateBits.AlphaIrreducible1Rows0

def input0 : Chunk := ⟨0,
      wordBlock 15 60 0x3768981932f27695046a1214b5ac055ae8c1398c2b8487140e6c9d363a917769083a1484ae9996b448ea2854d9b9b574cb04ae123c5218db334ce769280a5440acaa7595006a1814b1b04670c0e689d263aa977590a221674ad9986b33ca881d4d1aa2171d2e795d22c6999a4738d6759 ++
      wordBlock 15 60 0x3756a68a6b66206cebc5420ac29b8c4c1c9d45428294358d8b5318cab88877190a821634a239533338a82f50cea8c15422e715d1ac16b858f1506310cd539ccb3a894912db49b694912db5600cedaddb6424c96d736d28035db4bb6b801712766da282a5480ada96062e445e68d019b2b ++
      wordBlock 15 9 0x16f25220a4696d6427496c733566d61ad9⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h0 : AlphaIrreducible1Modes.m316.check models[1]! input0=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input1 : Chunk := ⟨0,
      wordBlock 15 60 0x2f34680cdda26064cbc9da54b5ac05609cc2558c2b8487140e6c9d363a917769083a16f4c0599b5413a86354d9aa4171330a1e290c6d99c88a0295102b2a5878b8d1a2b37589d654302963586ab1d182331b570c0e689d263aa9945733ca86f5103a9a35442e3a5d22c2d78a23348e71a ++
      wordBlock 15 60 0x840b0d321da4d6ca80b70d710362cecc3c5420ac29b033718983932327515056a1414a1ac6c5a98e141ccd421e85410b1a511ca9995a33056642cce2a9d354231506310c6e99cc8a4896de4dbca489491adb4600ae48ddb5bb6c8499093a5b64db5a00d5256edae006cdbc5054a9015b5 ++
      wordBlock 15 16 0x5220b0ae13042f2943d2d8ca0194d135b29ec940329a25ad6e00dcb1ba2b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h1 : AlphaIrreducible1Modes.m318.check models[1]! input1=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input2 : Chunk := ⟨0,
      wordBlock 15 60 0x84eb0d8a6b1cd9129525a38b67179635986c30dcc9ba14ce29b393a527724f22a46968aad555acab656123427494c72a8e565cb6399a933b26b115022e266c74dd2a6735088b19a140ca8d995d3358a81950636346c7933a284585070a16654ccab2b525e45421a95a5ac50a1a17a4acc ++
      wordBlock 15 5 0x1ace4f2aa41948f4245⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h2 : AlphaIrreducible1Modes.m341.check models[1]! input2=true := by
  apply ModeRow.check_shared (columns := Suffix22111.fits)
  all_goals decide +kernel

def input3 : Chunk := ⟨1,
      wordBlock 15 60 0x4f20a45548f295d84e50ad6179ca9a99a7338e6b04d90290a5220ac415a82d1c5c58bcb1acc3698a141481a91052b0a64168aad555acb098213a428485690d821d04acb994533b0ad517134ce6a5716334cd62a065418b881790363c6e80dd126744e98a119631ca88959c99c963142f4 ++
      wordBlock 15 8 0x85889bce6d7148e299c5530d67274d⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h3 : AlphaIrreducible1Modes.m341.check models[1]! input3=true := by
  apply ModeRow.check_shared (columns := Suffix22111.fits)
  all_goals decide +kernel

def input4 : Chunk := ⟨3,
      wordBlock 15 60 0x374c9dd142f2d6184eb2b8a654148529525404ac415a82d1c5cc8bcb1acc36386d65379274a4ea29dc93c8a8425234a641632ad95848d098213a42a096b3328a66a4cec9ac45408dd2a95c58cd0bc6546ccae2b585e40bca9b1a37409d31422a959850b0bca5444cd12b526c656b142f4 ++
      wordBlock 15 7 0x6d84a65291486c256b8dc41b8e⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h4 : AlphaIrreducible1Modes.m341.check models[1]! input4=true := by
  apply ModeRow.check_shared (columns := Suffix22111.fits)
  all_goals decide +kernel

def input5 : Chunk := ⟨7,
      wordBlock 15 50 0xd6629435a2ab5956d12dac95172b2e571cd959b4450a8a8115aa2f266c74dd2a63352b8b59a178ca1d951b2b3666b142b2a0656b0b1a97154c6aa5654af2c2b846508d6141c28585e50bd665595052b525e44dd1a74e50350bd25664cd5⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h5 : AlphaIrreducible1Modes.m341.check models[1]! input5=true := by
  apply ModeRow.check_shared (columns := Suffix22111.fits)
  all_goals decide +kernel

def input6 : Chunk := ⟨8,
      wordBlock 15 53 0x2d1085e733aca4294884de4a04140c28d05286b5556b2adac844108c217843609845328a66a4cec9b5850a8bc99b1d52b8b0ba546cc2e99ac56acad617102e2a68793a4274c503ca5796b02d6384650a1650f4ac8959c5414b191ba34c649d3940d42f4⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h6 : AlphaIrreducible1Modes.m341.check models[1]! input6=true := by
  apply ModeRow.check_shared (columns := Suffix22111.fits)
  all_goals decide +kernel

def input7 : Chunk := ⟨9,
      wordBlock 15 58 0xb8a26104deab442669942829105320a84179636386d30dd0a6ce5020a06146829585a2ab656110423085090ad216342e085e12b2e571cb4c2c666c74dd2a63352b8b59a140c2f1951b3358a1597104e909d3140ca95e5856b582141c2f5995332aca8295a92f22686650cccd5⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h7 : AlphaIrreducible1Modes.m341.check models[1]! input7=true := by
  apply ModeRow.check_shared (columns := Suffix22111.fits)
  all_goals decide +kernel

def input8 : Chunk := ⟨10,
      wordBlock 15 59 0x5b4137aa774528cb080a4414a92a025614d861b1c36b26e64dd0a6d14e94a3416aaad655b2b088211842a0858d2d326154ca29ac53654a151502374aa5716172d6685030bc6566cc2e2f2a6878d8d274c503ca5654af423285eb286a50f4a8e95912b38ad496322f2298c93a72d62⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h8 : AlphaIrreducible1Modes.m341.check models[1]! input8=true := by
  apply ModeRow.check_shared (columns := Suffix22111.fits)
  all_goals decide +kernel

def input9 : Chunk := ⟨11,
      wordBlock 15 53 0x294529905b45307274a51a0a50d68aad555acab68a16342f0982b3688a8115aa2e266c74dd2a6334e970a06178ca1d951b2b366174cae99ac50acad59795343c6e8940f2c2b5ac708ca11ac283850b0bca5674cd099a250a4b191a19374698c94ad4a19⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h9 : AlphaIrreducible1Modes.m341.check models[1]! input9=true := by
  apply ModeRow.check_shared (columns := Suffix22111.fits)
  all_goals decide +kernel

def input10 : Chunk := ⟨12,
      wordBlock 15 56 0x4c609dd25af148829905844bcb1acc36386e31308a6ce4da29d293b928105030a50d6d6422084610a1216342e09945335267615022c665e4d319a74b52b8b59a140c2f199ac50acad595ac4e98a5654af2c295856b58e5674cd028525c44d0c9ba34e9cb58a17a4a19⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h10 : AlphaIrreducible1Modes.m341.check models[1]! input10=true := by
  apply ModeRow.check_shared (columns := Suffix22111.fits)
  all_goals decide +kernel

def input11 : Chunk := ⟨13,
      wordBlock 15 60 0x4f26a576161c2c585e72b88a44158536189bc93a529105286a56168aad555acab68a511cacb982b308a6154caa99c450a8ad51793343a6e95319a74b52b90a0650ecacd285656acb881ba24c6a9d213a629595856b58e119423585070a161794cab2e226c64dd1a81a52b4b58a5464cd5⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h11 : AlphaIrreducible1Modes.m341.check models[1]! input11=true := by
  apply ModeRow.check_shared (columns := Suffix22111.fits)
  all_goals decide +kernel

def input12 : Chunk := ⟨21,
      wordBlock 15 60 0x5b470aca5af16112f1c5e58dc626114ca29d454a1ac555acb091a5064a1c96b32d8e60acca29955358a6d615022e265e4d3a5a81c5acd08c650eca8d985c50aca8315ab2b585c54d0f1b1e4c6a99d540ca81e508aa579615c23585070a1650f4c2b995650a4a829a1937469d394ad2d62⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h12 : AlphaIrreducible1Modes.m341.check models[1]! input12=true := by
  apply ModeRow.check_shared (columns := Suffix22111.fits)
  all_goals decide +kernel

def input13 : Chunk := ⟨22,
      wordBlock 15 56 0x4f2ab68d6d5c2759b405e5942829905b4508c2130428487412d326d115022b546c74dd2a6335088a5716174a1d951b30b8a1595062b565c40b8a97902f2a6878d8d1b1e37406e8931a26744cea9d2140f28455ac108ca11ac28594352a20b191ba35034b0b25464c2c⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h13 : AlphaIrreducible1Modes.m341.check models[1]! input13=true := by
  apply ModeRow.check_shared (columns := Suffix22111.fits)
  all_goals decide +kernel

def input14 : Chunk := ⟨23,
      wordBlock 15 56 0x291a5a226d015852b50a50d4ac423084c109d21424a0c94c72d8e6ca9633363a6e95319a74b5088a572118ca1d951a50aca1616352e205c54bc81a1e374098d133a26754e909d3140ca81e508aa1194af2c2958c0b5816b1c235850b2a22615950534332a326164cac⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h14 : AlphaIrreducible1Modes.m341.check models[1]! input14=true := by
  apply ModeRow.check_shared (columns := Suffix22111.fits)
  all_goals decide +kernel

def input15 : Chunk := ⟨24,
      wordBlock 15 60 0x52aab1a65af15012b505844bc717964ca29d294882990582ab1556b2c220848d0a1215a4b4c96b330566114c2a9955358a6d115022b5468754ae2c2e58ccb59a118c281985c5418b88179036346c78dd01ba24c6a99d53a62819508aa1194aca95e585308d650d4a1e985332a4d8cccac⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h15 : AlphaIrreducible1Modes.m341.check models[1]! input15=true := by
  apply ModeRow.check_shared (columns := Suffix22111.fits)
  all_goals decide +kernel

def input16 : Chunk := ⟨25,
      wordBlock 15 60 0x290a56a0b08979636b29945338a74a4ea2a14148829905aaab5956d14220846109821b043a094c72a2e5accc2a99453588ad516332e266c75339a74b585d08c6546cc2e2856540ca8317152f206878d8f1ba24e90a079614ac6058c6b58e11942839435287a65595054c64a0694ad4a19 ++
      wordBlock 15 5 0x158e2b5c9d56131cd63⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h16 : AlphaIrreducible1Modes.m341.check models[1]! input16=true := by
  apply ModeRow.check_shared (columns := Suffix22111.fits)
  all_goals decide +kernel

def input17 : Chunk := ⟨26,
      wordBlock 15 60 0x96b530426d1960e2c225cc8da6260e4c2298c5328a6714ee4a0414a1adac8461098214242b486c12832531cb4c2a0458ccb8997934c6699cd3a5a81c52b908c614095032a0c56acad61a1e36346c7931a27484e98a0794acac2b58c0b18d6b04a1e28526e8d421ac2c5ac528666164cac ++
      wordBlock 15 4 0x2b1d0a8a1d1cb48⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h17 : AlphaIrreducible1Modes.m341.check models[1]! input17=true := by
  apply ModeRow.check_shared (columns := Suffix22111.fits)
  all_goals decide +kernel

def input18 : Chunk := ⟨27,
      wordBlock 15 60 0x86c728626144d639b213680a4294882a026e313a5299058cab4556caadac8461098213a428496b3328a6ca95022e266874d8e9ba54e96a071422295c85032876546942c2a0658d0b1a97902f2a6c68dd026354cea9d21422a9595ac0b58e11ac28399565414b889b1952b4b58a11a4c2c ++
      wordBlock 15 1 0x2790⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h18 : AlphaIrreducible1Modes.m341.check models[1]! input18=true := by
  apply ModeRow.check_shared (columns := Suffix22111.fits)
  all_goals decide +kernel

def input19 : Chunk := ⟨49,
      wordBlock 15 50 0x1c2f552bc56b7452e9666b2cd9d9c3b3a5677274caea35dd2d502b8cd735b140e713ce96c1d18d4b845708ce215cc8b995a1e9446aa21d446a999533aa81d506c153856b142e305c6c58d8f38ab8437106e98ee8ae0abc23d8a1b183668e⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h19 : AlphaIrreducible1Modes.m341.check models[1]! input19=true := by
  apply ModeRow.check_shared (columns := Suffix22111.fits)
  all_goals decide +kernel

def input20 : Chunk := ⟨50,
      wordBlock 15 51 0x18dd5835b99aa23b74b313a6284c6698dd334566b2ce2cc6a1c223a8db9ad745b0546118ce26c1c983a3846710ae219d443ba0774541ca87a5443a88d5332a675503aa0d718ee886285c6079c573a4674c7086e98e88f5505c23d8a1b1b0668e⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h20 : AlphaIrreducible1Modes.m341.check models[1]! input20=true := by
  apply ModeRow.check_shared (columns := Suffix22111.fits)
  all_goals decide +kernel

def input21 : Chunk := ⟨52,
      wordBlock 15 49 0x63727134e56aed667727088e211d46bba5a0e1532aa815c66c6038d858d4b1ac708ae215c433991732ae981d443a8e7740ee8a83a50f2a1e9446688d5446a9997346e88e0a9c159846708d6362cd119a3183ad075a88b718b1436711⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h21 : AlphaIrreducible1Modes.m341.check models[1]! input21=true := by
  apply ModeRow.check_shared (columns := Suffix22111.fits)
  all_goals decide +kernel

def input22 : Chunk := ⟨56,
      wordBlock 15 58 0x307a62b2c56b8cc98af31ae7104e469cad39937698ed65db1bb9977435216a66d4e9ab53768aed66135c2bb8bd31a36374cc659a2b36766d1ce94e651d46bba5aa05735b1b0e68bce279d2d8d4b991732b43caa6654ceb9a38567141e285c60b9c55855b883aa0b7356e8ae15e⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h22 : AlphaIrreducible1Modes.m341.check models[1]! input22=true := by
  apply ModeRow.check_shared (columns := Suffix22111.fits)
  all_goals decide +kernel

def input23 : Chunk := ⟨57,
      wordBlock 15 57 0x62a2c6879d55c0d38827134e60dcc9bb63771943ce8d5d485ba2974b2ed660aec2bb85d71826334c68d8dd3319668acde4c2a1c423994751b43c288c54cab9ad84630ac674b6358e215d443a8ea1e55332a675cd0ba218a17182e363cd119a333886715635774571b0668e⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h23 : AlphaIrreducible1Modes.m341.check models[1]! input23=true := by
  apply ModeRow.check_shared (columns := Suffix22111.fits)
  all_goals decide +kernel

def input24 : Chunk := ⟨58,
      wordBlock 15 58 0x2ed4b15e635ced66879d11da95353a6ad4dd14ba5980af08ee135c2bb85d714262b4c6098cd31a36366c6e99b3b368b0a8751aee968785118b9ad82a308c6158c5039a2d854b0ac6352e215cc8b995a99d7342e68dd10c1538a0f142e688cd199c4338ae7486156e20ee8ae360⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h24 : AlphaIrreducible1Modes.m341.check models[1]! input24=true := by
  apply ModeRow.check_shared (columns := Suffix22111.fits)
  all_goals decide +kernel

def input25 : Chunk := ⟨59,
      wordBlock 15 56 0x76c588cb3bab91a72b4ec65dd0d4a9a98b5406a94d5a9b959738ae8a5d2cc03d82bb0bae284c5418ad319a6366cc659a29c423ba5a1e1532b0546281c6038d85854b0ac6352e219cc8b995751143ca88d54ceb9a17346e88e11ac2b38d8b344668ca9917357143674e⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h25 : AlphaIrreducible1Modes.m341.check models[1]! input25=true := by
  apply ModeRow.check_shared (columns := Suffix22111.fits)
  all_goals decide +kernel

def input26 : Chunk := ⟨60,
      wordBlock 15 57 0x6232c6eac079ccd3a1976c743ce88ed429a9535316a74dda2c03d82bb07ae135c2bb9acb368e7326150ea35dd2d0f0a995540ae6b60a8c5039c4f3a5b0a9710ae219ccabba2a235533aa81dcd0b9a3846b141e285c6078d8b1b1e6886156c6adc41d4c8b9ab7457143668e⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h26 : AlphaIrreducible1Modes.m341.check models[1]! input26=true := by
  apply ModeRow.check_shared (columns := Suffix22111.fits)
  all_goals decide +kernel

def input27 : Chunk := ⟨61,
      wordBlock 15 57 0x55acb9d2e209c8d395a7306e64dda63b5976c750a6a445501aa5372b2e765d14ba5980af14262a0c5e98c1319a6346c6cd8dd334567726150e652a815cd6c5038c07345e74b6152c2b288cd11aa999533ae685cd1c153846b0ace15ac5078d8f34630ab6356ee8f388e74e⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h27 : AlphaIrreducible1Modes.m341.check models[1]! input27=true := by
  apply ModeRow.check_shared (columns := Suffix22111.fits)
  all_goals decide +kernel

def input28 : Chunk := ⟨62,
      wordBlock 15 53 0x623272b4ea8ddacd485aa03738ae966284c5418ad31826334cc659d2b3b930a87108ea35dd2d4cac1518563140e301c6c2c2b1ccaba88774543ca88cd11aba217447054e119c50b8c0f1b1e688ce219c573a4674c6356e20dd463ba3a1eb5416e6ae711⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h28 : AlphaIrreducible1Modes.m341.check models[1]! input28=true := by
  apply ModeRow.check_shared (columns := Suffix22111.fits)
  all_goals decide +kernel

def input29 : Chunk := ⟨70,
      wordBlock 15 55 0xe57a8995134ab578ad5c41395a7326e985dacbb8ca23b5106a34dc2cb8cb76b30bae234c6cd9a2b3596716cea39dc9cca3a65751b540ae335d16c6c39a2f389e74b708ae119c42d11aa88d540ea836159c2b58a0f1b130756156c6addd1d11ea88b7457183674e⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h29 : AlphaIrreducible1Modes.m341.check models[1]! input29=true := by
  apply ModeRow.check_shared (columns := Suffix22111.fits)
  all_goals decide +kernel

theorem span316 : AlphaIrreducible1Modes.m316.Ranked models[1]! AlphaPrefixes.p0 0 1 :=
  (ModeRow.Ranked.leaf (j:=0) (ids:=AlphaPrefixes.p0) input0 (by decide +kernel) h0)

theorem span318 : AlphaIrreducible1Modes.m318.Ranked models[1]! AlphaPrefixes.p0 0 1 :=
  (ModeRow.Ranked.leaf (j:=0) (ids:=AlphaPrefixes.p0) input1 (by decide +kernel) h1)

theorem span341 : AlphaIrreducible1Modes.m341.Ranked models[1]! AlphaPrefixes.p32 0 28 :=
  (((((ModeRow.Ranked.leaf (j:=0) (ids:=AlphaPrefixes.p32) input2 (by decide +kernel) h2).append ((ModeRow.Ranked.leaf (j:=1) (ids:=AlphaPrefixes.p32) input3 (by decide +kernel) h3).append (ModeRow.Ranked.leaf (j:=2) (ids:=AlphaPrefixes.p32) input4 (by decide +kernel) h4))).append (((ModeRow.Ranked.leaf (j:=3) (ids:=AlphaPrefixes.p32) input5 (by decide +kernel) h5).append (ModeRow.Ranked.leaf (j:=4) (ids:=AlphaPrefixes.p32) input6 (by decide +kernel) h6)).append ((ModeRow.Ranked.leaf (j:=5) (ids:=AlphaPrefixes.p32) input7 (by decide +kernel) h7).append (ModeRow.Ranked.leaf (j:=6) (ids:=AlphaPrefixes.p32) input8 (by decide +kernel) h8)))).append (((ModeRow.Ranked.leaf (j:=7) (ids:=AlphaPrefixes.p32) input9 (by decide +kernel) h9).append ((ModeRow.Ranked.leaf (j:=8) (ids:=AlphaPrefixes.p32) input10 (by decide +kernel) h10).append (ModeRow.Ranked.leaf (j:=9) (ids:=AlphaPrefixes.p32) input11 (by decide +kernel) h11))).append (((ModeRow.Ranked.leaf (j:=10) (ids:=AlphaPrefixes.p32) input12 (by decide +kernel) h12).append (ModeRow.Ranked.leaf (j:=11) (ids:=AlphaPrefixes.p32) input13 (by decide +kernel) h13)).append ((ModeRow.Ranked.leaf (j:=12) (ids:=AlphaPrefixes.p32) input14 (by decide +kernel) h14).append (ModeRow.Ranked.leaf (j:=13) (ids:=AlphaPrefixes.p32) input15 (by decide +kernel) h15))))).append ((((ModeRow.Ranked.leaf (j:=14) (ids:=AlphaPrefixes.p32) input16 (by decide +kernel) h16).append ((ModeRow.Ranked.leaf (j:=15) (ids:=AlphaPrefixes.p32) input17 (by decide +kernel) h17).append (ModeRow.Ranked.leaf (j:=16) (ids:=AlphaPrefixes.p32) input18 (by decide +kernel) h18))).append (((ModeRow.Ranked.leaf (j:=17) (ids:=AlphaPrefixes.p32) input19 (by decide +kernel) h19).append (ModeRow.Ranked.leaf (j:=18) (ids:=AlphaPrefixes.p32) input20 (by decide +kernel) h20)).append ((ModeRow.Ranked.leaf (j:=19) (ids:=AlphaPrefixes.p32) input21 (by decide +kernel) h21).append (ModeRow.Ranked.leaf (j:=20) (ids:=AlphaPrefixes.p32) input22 (by decide +kernel) h22)))).append (((ModeRow.Ranked.leaf (j:=21) (ids:=AlphaPrefixes.p32) input23 (by decide +kernel) h23).append ((ModeRow.Ranked.leaf (j:=22) (ids:=AlphaPrefixes.p32) input24 (by decide +kernel) h24).append (ModeRow.Ranked.leaf (j:=23) (ids:=AlphaPrefixes.p32) input25 (by decide +kernel) h25))).append (((ModeRow.Ranked.leaf (j:=24) (ids:=AlphaPrefixes.p32) input26 (by decide +kernel) h26).append (ModeRow.Ranked.leaf (j:=25) (ids:=AlphaPrefixes.p32) input27 (by decide +kernel) h27)).append ((ModeRow.Ranked.leaf (j:=26) (ids:=AlphaPrefixes.p32) input28 (by decide +kernel) h28).append (ModeRow.Ranked.leaf (j:=27) (ids:=AlphaPrefixes.p32) input29 (by decide +kernel) h29))))))


end Seven.GateBits.AlphaIrreducible1Rows0
