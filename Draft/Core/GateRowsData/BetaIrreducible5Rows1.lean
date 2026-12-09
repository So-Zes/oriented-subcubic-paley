module

public import Draft.Core.GateRowsData.Suffix22211
public import Draft.Core.GateRankedSpan
public import Draft.Core.GateRowsData.BetaIrreducible5Modes
public import Draft.Core.GateRowsData.BetaPrefixLists

@[expose] public section

/-! # Scalar-representative centre-word blocks -/

namespace Seven.GateBits.BetaIrreducible5Rows1

def input0 : Chunk := ⟨22,
      wordBlock 18 60 0x940d65d959807a6a4cce40f601e0cb1832e60cd9033a40d30434e90e30852f614dd054c11550458d21654c638419524658519634695b8cb1a32e68ea863ae18f38a3cea94a025cd298a033364d4c035374d5d475771d846f6300d8d136689d9c2b67499837b6206d99383943156163a2398b1b33200d5a453b41a36a3206d5a465c959881b316b ++
      wordBlock 18 41 0x5d1214cc065080f3a83da51734a30ad8ee9263849ae326b9cd58db691bda56f3803d50143320942d6660ed98385d948f68a56f198076648d9ad73302eda468358519304654194ac26a99cca8352b0d4cc357320ed8c5d951891a302b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h0 : BetaIrreducible5Modes.m3096.check models[3]! input0=true := by
  apply ModeRow.check_shared (columns := Suffix22211.fits)
  all_goals decide +kernel

def input1 : Chunk := ⟨24,
      wordBlock 18 60 0xd5214b42d2d400bba4358d8d71239400e58d39e28ea1b3ac6ceb8c3ae7138404f1915636559d9575155dc558135610159435654d5d5459d25695bcc2b73280ccc033364d44cf5173d4dd356b1d5c4b5751d5dc7609dd8a036344d9c29316bcec8f60ded9938ba2335ec8e60e4e50d5c155983b312b390155803d5a44bb233501538035993b316b ++
      wordBlock 18 48 0x2f2b754403aa6756562ea84bc2d2f6b53264549c1537459e2969825a66b306ecd2a33500d540356763725557b2d8178bda22f6a8dd943a46932665a409691a5ad733481d9217648d2d61558505a16352b0d4cc357322f488d03535a44dd9539b393d2257655601e5891968da⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h1 : BetaIrreducible5Modes.m3096.check models[3]! input1=true := by
  apply ModeRow.check_shared (columns := Suffix22211.fits)
  all_goals decide +kernel

def input2 : Chunk := ⟨0,
      wordBlock 18 60 0x52d3214a985b44942d254a095ad25c4897922686c9b1b26e70aa1b2ac6caba4310b4c508314a0c5ad31c28c7323282ccb0b458591656461411858471511c6c498d9267649dc5281b4a1612c644b5914636519d94749872b61cd288a8222b088bda2a998aa862c258b296423690bda4a8992b264cea2ac8d464e31ec91d6c8ab64a7b2535b21ad9 ++
      wordBlock 18 59 0xc99244d9224c9244ac9a2348179260e902d64c15240ac991328078a508480792266500d54850840ae122684a8212b084b1a20b5900d640ad91234a70a29e28a99a306d54374531514d54853a61aa186b8620de90818901e26e90c02b44079203549d2528405256e1280880d6402b93348c40d3163518134654e222688b98a91a2b6894274⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h2 : BetaIrreducible5Modes.m2610.check models[3]! input2=true := by
  apply ModeRow.check_shared (columns := Suffix22211.fits)
  all_goals decide +kernel

def input3 : Chunk := ⟨1,
      wordBlock 18 60 0xa9bcaa91ab09d1161645959181b4656d1c2d471511c6c498d9267649dc5281b4b0954636530b59850661619898669719b9c68275a0b568675aa646aa65aaa1702b5ca89a417a906ea43ba911ba51a29c54a734aa11bb03dac12bb04cec508b14a2cceab34a94a4caa3691751531b19a996a669c1b572e3294e9a837aace2b31b11d6c66242ad22 ++
      wordBlock 18 60 0x4a931136448899260e53055c58d46d8693204686d2b635204d495368999a2a06b295c48d716b6a266a9422c330b1cc9116b49939280350dd14d5466a85a982a9cc91d644ad652b61500cd4b4b669919ba47264a9500a9326a6f1b1b2ac6f2b334acd1247055477164275ab9c701b9c0b5a44aea05e46d6542745200d94a96b689c2747224296d1 ++
      wordBlock 18 1 0x11a23⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h3 : BetaIrreducible5Modes.m2610.check models[3]! input3=true := by
  apply ModeRow.check_shared (columns := Suffix22211.fits)
  all_goals decide +kernel

def input4 : Chunk := ⟨3,
      wordBlock 18 60 0xa74aaa133b01bac0ee05b441b59075b026f20ab6447b212d304dac8437a120685b4626f2a5b46a448aa46ac27406348195b0664823640a56c45ad8686e1cad888da22a088ac22a998aa862c2590ac242f69282e4a89930b6905ea41ba911ba54a29c54a71b2ac64b04aec508b14a01ad9aa36823b40a6684374115a6a0deb1120156910ed2ad22 ++
      wordBlock 18 57 0x278a06d901ba4b24421a23910364c1509b2a26ca09304258d840ae12a084b9a201e882d626b1900d640ad91b3a9850a91a2a508b1c2ac7320a60a1aa186b8620de93256cc5404d9013a405b58254909bc42b61126484b4b85b5a203588a022ac9900ae46ca91bca96d6a6442a6f1aa462c6f2b3348195306668458d8a88e912b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h4 : BetaIrreducible5Modes.m2610.check models[3]! input4=true := by
  apply ModeRow.check_shared (columns := Suffix22211.fits)
  all_goals decide +kernel

def input5 : Chunk := ⟨7,
      wordBlock 18 60 0xca469905e641b990ad661419858666499a5c66e71a0b568675a8986a991aa996aa85aba4701d9c0ad72a26905ea43ba9468a54a29c54a71b29d12a81daa11bb04aec133b1326c508b14a2cceac446f209dc82d722a0c8d9326b1c9dc7412bd05cf4330d1a27470ad1ccb47496a669c1b572e3294e9a837aace2c45af1751d0dd1ca4cab48b1691 ++
      wordBlock 18 60 0xaa40b1481651a195ad68999aca571235c5ada595a9913a899aa2f6b0bdac330b1b3b1913c656f2898ca56f448dd2c2d9aa16a60a94c1b3153270acac8f4344669919ba46b695c992a5b5aa4c9b334acd12c4d932689c9d27428068179ab9ca44ae9d2aa84cec06ec42772133d02d74771652a5ada2709d1c890a5b46a448aa46ac274c4c8314a9 ++
      wordBlock 18 1 0x1c244⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h5 : BetaIrreducible5Modes.m2610.check models[3]! input5=true := by
  apply ModeRow.check_shared (columns := Suffix22211.fits)
  all_goals decide +kernel

def input6 : Chunk := ⟨8,
      wordBlock 18 60 0xb68847b2123684b4c8481a14a989bcb1320c52a7291ad2d3015ad0656c199208bd823640a56c42f68686e1c2d8734a223688a8222b08a86e2a998aa862c25908da42b09282e4a89930b64cadc446f209dc8a8326b1c9dc74133d05cf4330d1c2b4732135b31569053a418da08ed0299a10dd21a99c45af27328ab67416b0a36843b486b671691 ++
      wordBlock 18 60 0x930541b6109b284d9489b28258511b3a12e68807a2636c4ac31330d1237450805304438412e321aa186b8620de9081a4c95c9c2b434404e9016d606d701d94076b024c90ad8448d2126484b4b136aa102e85b5a22809122246ca91bcb1364c52a32300c9a272749d0c0019531163622e68a88f112bc84cf2173d02d7477106d641d6c09bc82ad9 ++
      wordBlock 18 6 0x898381ae106e932488d24421a23⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h6 : BetaIrreducible5Modes.m2610.check models[3]! input6=true := by
  apply ModeRow.check_shared (columns := Suffix22211.fits)
  all_goals decide +kernel

def input7 : Chunk := ⟨10,
      wordBlock 18 60 0xc6d67291ad2d30942d256b496162686c9b9c298d8aa1b310b4c508316b4c63631cc8ca0b32c2d16564614118584656d1c2d471511c6c498d9267649dc528584a56d2c644b5914676530b710adc446f1712c8277211bc8a8322b0c9ac740add04af4173d0ac34330d1c2b4732d1d24ad22c55a4a73232e33116bd0dd0c7b2475b32320535b31691 ++
      wordBlock 18 60 0x48899260ec8d10a90244818991328078a19d29034a58d44179106e4807920764899940355204d48505254f12a0ca2632a99cad7344a9d2a249b2329e28a99a306d5264e4a00d4c54c6a67270a240789ba42b694c792440792b594ad871364c6d732689c9d272b593103518134654f109dc44af2173d02d4a4052a468ada2336b1480352d3314a9 ++
      wordBlock 18 5 0x348983264898132688d205e⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h7 : BetaIrreducible5Modes.m2610.check models[3]! input7=true := by
  apply ModeRow.check_shared (columns := Suffix22211.fits)
  all_goals decide +kernel

def input8 : Chunk := ⟨14,
      wordBlock 18 60 0x2c0acb7b22f488d0353600cdb234c0ad32064d939601e5a9316d6c8c0ae503595a465ad999014b5002ee90d50039034e58d39c28e78a3a86ceb8c3ae713840558d957515604d58405654d5c545755167495a10232268ca0232e68ea863ae18f38a3cea94a0262802e00cd1b54c5ad62069501660de35614d7b24e50e62c69ab64bb235993a5c95 ++
      wordBlock 18 60 0x4c5ce60ee394a158588cac0b03334074e02e4c0cd501d580ba303394076602e2dcc8db9c3a40ce9824ddc5524654d116c6c8c3ba348596a665ae19b3a8e8035481a34052de48bda236c6ce7923a46936364d9d9527455d256b4c5b59234a98eb263cd29520656d19686e5ac99b0b66cad9b348b5282d614e5083ac2d565656141694394ac252c6 ++
      wordBlock 18 1 0xd19d⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h8 : BetaIrreducible5Modes.m2610.check models[3]! input8=true := by
  apply ModeRow.check_shared (columns := Suffix22211.fits)
  all_goals decide +kernel

def input9 : Chunk := ⟨15,
      wordBlock 18 60 0xb9421364e4ed8d62465a9316d6c75215da4c7891ab903b891ae6cebb4893c2d4f191567655d4557715604d59435654d5d546c2b5b8406e201b9826e991baa16ee91d84076201e09d78675e8407a201e9827a669eb8cac1bab0eead102b4c1ad3a6b500af38ad133b5102d500b734ae440b9402e64e4e50d5c155983968037817ae448af4893803 ++
      wordBlock 18 58 0x792a13173adbc6b6f26c2d5d858b417ae12b4ddc56b4b6c981b48574919d28076a65db9c78e12d246b5b5aeceabb4a93a235481966566c6d5b89074275d19d75616b133acc8136364dd256b5c5b591b4a96e649dba4786b5e48dac1dab0f6ac91ab266b49d2d4c9b5b46e6cabb192ed125585956565614168585a50dd850ad4a2e4c1⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h9 : BetaIrreducible5Modes.m2610.check models[3]! input9=true := by
  apply ModeRow.check_shared (columns := Suffix22211.fits)
  all_goals decide +kernel

theorem span3096 : BetaIrreducible5Modes.m3096.Ranked models[3]! BetaPrefixes.p33 10 12 :=
  ((ModeRow.Ranked.leaf (j:=10) (ids:=BetaPrefixes.p33) input0 (by decide +kernel) h0).append (ModeRow.Ranked.leaf (j:=11) (ids:=BetaPrefixes.p33) input1 (by decide +kernel) h1))

theorem span2610 : BetaIrreducible5Modes.m2610.Ranked models[3]! BetaPrefixes.p33 0 8 :=
  ((((ModeRow.Ranked.leaf (j:=0) (ids:=BetaPrefixes.p33) input2 (by decide +kernel) h2).append (ModeRow.Ranked.leaf (j:=1) (ids:=BetaPrefixes.p33) input3 (by decide +kernel) h3)).append ((ModeRow.Ranked.leaf (j:=2) (ids:=BetaPrefixes.p33) input4 (by decide +kernel) h4).append (ModeRow.Ranked.leaf (j:=3) (ids:=BetaPrefixes.p33) input5 (by decide +kernel) h5))).append (((ModeRow.Ranked.leaf (j:=4) (ids:=BetaPrefixes.p33) input6 (by decide +kernel) h6).append (ModeRow.Ranked.leaf (j:=5) (ids:=BetaPrefixes.p33) input7 (by decide +kernel) h7)).append ((ModeRow.Ranked.leaf (j:=6) (ids:=BetaPrefixes.p33) input8 (by decide +kernel) h8).append (ModeRow.Ranked.leaf (j:=7) (ids:=BetaPrefixes.p33) input9 (by decide +kernel) h9))))


end Seven.GateBits.BetaIrreducible5Rows1
