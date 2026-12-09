module

public import Draft.Core.GateRowsData.Suffix211111
public import Draft.Core.GateRowsData.Suffix31112
public import Draft.Core.GateRankedSpan
public import Draft.Core.GateRowsData.BetaIrreducible3Modes
public import Draft.Core.GateRowsData.BetaPrefixLists

@[expose] public section

/-! # Scalar-representative centre-word blocks -/

namespace Seven.GateBits.BetaIrreducible3Rows2

def input0 : Chunk := ⟨8,
      wordBlock 18 60 0x932424f10956425a5096b442701122044c9116b448ca12348494b1256c49aa8487a122e848da128084b5a12f68686e1b5c8734a1d94876b22236889c22a898ab262ae18ad662c1d8b0962c2d8b2962cad90a0242b09282e4a1b928ce4ac99332a4cd2c407b102ec42b7111bc4c031712c80772035c82772270c8d93402bd00cf4133d1a274749 ++
      wordBlock 18 50 0x8ae322b9c8b0364a13c44cf1666d1b44126604b981468054a0247009234258d096744470113c449131254e122684a821c548764a1daa88a622b5c8b1922c8d8b2762d64c40b7106ec43bb1266c595b208dd044f4310d18db46a904e5014a80644019180656c1992089c022f608d9023a4⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h0 : BetaIrreducible3Modes.m1089.check models[3]! input0=true := by
  apply ModeRow.check_shared (columns := Suffix211111.fits)
  all_goals decide +kernel

def input1 : Chunk := ⟨10,
      wordBlock 18 60 0x312a0c500316b4c63631c28c71231e28c7923282cca1b328cccb4b45859162e45959167645b59181b461011850461611910470b51c54471911c6c475511d9449d25281b4a1612c1d4b0952d644b695463651b2947495206d482b520cf102ec446f16d6c8077209dc82b720b5c856f2260c89c32280c8c634133d056f4173d09c342b0d1a274749 ++
      wordBlock 18 47 0x97a2268cd1da2c489b12e629034a48d29420a58d2abc4ab9c473491d92476a92d5c51b2547715204d4850521a14953c41bb10d6c43bb1266c4a83208dc82972276c8bdb4113d0c4094a825460962e25e489b1b29074a42d290d4a5a5296b4a6f12ac6cab612ae90c488⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h1 : BetaIrreducible3Modes.m1089.check models[3]! input1=true := by
  apply ModeRow.check_shared (columns := Suffix211111.fits)
  all_goals decide +kernel

def input2 : Chunk := ⟨14,
      wordBlock 18 60 0x39e28ea1b3ac6ceb4c3ae70eba44d8b936364d91936664d9d937494f1915636559d956d155d2557715606d58405640d59135650d59535656d5c44571515d9459b2967495a409691a5a56d6c1d5b0b56c648c8da32668cb1a32e68cbda3a818ea263aa18ed863c2d8f34a3cea8f68a524494a025a1b968ce5a899734a5d949b0766c859b2b66cd2 ++
      wordBlock 18 49 0xb5412d614b6f62eb84db8439a2537415744969435a52d69825b6b63a648f2963da594b1a52d694e12539496d725d549ad2e6cc22d204b4a92d400b6362de48b7a22dea8bb612ee90d6f135c48da3336c4cdb1b36e50dba439034e42d39234e50039614e58d396b4e6ca39c08e70a⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h2 : BetaIrreducible3Modes.m1089.check models[3]! input2=true := by
  apply ModeRow.check_shared (columns := Suffix211111.fits)
  all_goals decide +kernel

def input3 : Chunk := ⟨15,
      wordBlock 18 60 0x5656d5c44571515c6457551681b5a10169025b0b56c445b571b0766c2b5b9926e991ba816ea25baa1740cdd07676201d9037644dd99276991da8976e51dba478235e09d782b5e19d786b5e8407a201e91a7a609ea647ad31eb8cac0bab066ac3dab440ad206b4c1ad326bd12b40ced11bb5326dc44b744ae11bb9216e48db9326ec64bb32aed02 ++
      wordBlock 18 47 0x137414f695564655b5968c25b0356dad6c0d9b1a5745cdd8337686dda5c76e11e18d7a629ea1b7ad2deb5bad386bda5b435ae58db96b6ecc2bb3aaed0abb4a936364d91936664d9d937494dd853c2d4f6a9567655b4556f155d2557515604d581b5610159035644d5953⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h3 : BetaIrreducible3Modes.m1089.check models[3]! input3=true := by
  apply ModeRow.check_shared (columns := Suffix211111.fits)
  all_goals decide +kernel

def input4 : Chunk := ⟨17,
      wordBlock 18 60 0x18e1063a41923464c919614658d196b468c21a32869021a56c69821a648699a8c89a322e8c8da32468ea063ae18ed863cad8f34a3cea8f6aa524494a025a1b968ce5a8196a265af19765262449a86e6a899b0b66c859b2366cad9b32ab02eac19ab06eac1dab0f6ad102b481ad2a6b4c9af44abd2ab41dad11bb7112dc54b7192dd94b9326ed12 ++
      wordBlock 18 46 0x14e70591b192b469438e9925394969125b5c975525d649ad6e6c9daf696e40db90b6e4adbb152ec8dbb38aed2a0c91832c60cb9832f60d50435610d6b438c20e40839820e648524414bd8534414d90538414e5054f11552459031644c59431654c595b189106364⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h4 : BetaIrreducible3Modes.m1089.check models[3]! input4=true := by
  apply ModeRow.check_shared (columns := Suffix211111.fits)
  all_goals decide +kernel

def input5 : Chunk := ⟨21,
      wordBlock 18 60 0x7640dd91376911da7476a25db9478075e08d786b5e8807a469e9827a991eb4c7ad71eb8cac0bab066ac1bab0eeac3dab481ad306b500af38abd12b40ced113b446ed440b5326dc44b7152dd94b846ee440b9216e48db9326ec64bb32aed02cc2b73246cc99b3364cda073712cdd875033d444f515bd4a035344d4dd360add8d9366cad9c0b670a ++
      wordBlock 18 46 0x760cdd9437654dda1b76951db1b76e11db9c7a629eb5bad386bda5b406ee41db9616e58dbb0b6ecc2bb3aaed0abb4aaedadcc8bb32a8ccb1b32e6cd8db36a1cdac736d6cdd073771d454f5330d4d5356f6d852db0666c1d9b9826e649ba816ea85bb61740cdd076⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h5 : BetaIrreducible3Modes.m1089.check models[3]! input5=true := by
  apply ModeRow.check_shared (columns := Suffix211111.fits)
  all_goals decide +kernel

def input6 : Chunk := ⟨22,
      wordBlock 18 60 0x16648635c18e9064c919614658d196b468c21a32869021a56c69821a66a32468c99a32f68ea063aa18eb863b618f0b63cad8f34a3ce28f3aa3da28f6aa52449686e5a3396a265ad19765262449a86e6a899b0b66c859b2366cad9b32b302ecc91b3266cca033364cda273712d446f515bd45cf5244d4d135689d5c4b601dd8237611bd9c0b670a ++
      wordBlock 18 36 0xd5858591b8f0965a23969125c549b6573276cd8db3676cda8736b1d4c4356d6d80b7614b0c99832e60cbd834c10d3a435410d6b439820e648524414bd8539414e9054c11532459031644c59431654c595b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h6 : BetaIrreducible3Modes.m1089.check models[3]! input6=true := by
  apply ModeRow.check_shared (columns := Suffix211111.fits)
  all_goals decide +kernel

def input7 : Chunk := ⟨24,
      wordBlock 18 60 0x36e50e42d39214e48d39400e58d396b4e6ca39c08e70a39e28ea1b3ad30eb9c3ae91362e4d91936664d9d937494f5913daa558d956d155bc557495604d581b5610159035650d5953571115c545765166ca5a409691a5b0756c2d5b19330adcc91b3266cca033364cda073712d444f511bd456f5244d49d35344d5b47609dd82b7635cd9b2b6702 ++
      wordBlock 18 41 0xbaf1cc2d4b4c12d504b6f62ea84bae136e10eac94f69568c25a329694b5a6096d025b6b73236cc9933276ccb9b3676cda8736f6cdc2b5264d4ac352f6d5b58b4812d400b62e2de48b7aa2ed84bba4358d8d6f13686cda3336c0cdb1b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h7 : BetaIrreducible3Modes.m1089.check models[3]! input7=true := by
  apply ModeRow.check_shared (columns := Suffix211111.fits)
  all_goals decide +kernel

def input8 : Chunk := ⟨0,
      wordBlock 18 60 0x8b67497922ae70c7aa471912c1d4b59148135206d4973848ba1cea8aac62ac98b07642a8928ce4ac9251609a6429160a460291c0aa64311c0c676462a126894a2c12cad51a254888522a2131084c621d1288c624d1229ac4a6f12ad64ab6131b28c6f2476511dac51b2a1b5c86e721d9488980952825858ca0b4585927714a1612c2590ac24a0b ++
      wordBlock 18 7 0xc6f132dcd16ee476a94d928ad722b64⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h8 : BetaIrreducible3Modes.m1818.check models[3]! input8=true := by
  apply ModeRow.check_shared (columns := Suffix31112.fits)
  all_goals decide +kernel

def input9 : Chunk := ⟨1,
      wordBlock 18 60 0x92dcc9712296b4aba431400c530328cccb334b07547715206d48335214149738489a12a884b1a12f68734a2c1d90aa0945829160aa6431100c470462a14880532b613008744a4300252a096d626d70a6f129dc4aaa12ad84c6f245b592da551bca1b5c871b21dac889822b598b6964270936a8c732459591850471b127714a1622ca5251a22330 ++
      wordBlock 18 10 0x31b4546d132c4e4b1332dcd46f15244e1daa8ad722b64⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h9 : BetaIrreducible3Modes.m1818.check models[3]! input9=true := by
  apply ModeRow.check_shared (columns := Suffix31112.fits)
  all_goals decide +kernel

def input10 : Chunk := ⟨3,
      wordBlock 18 60 0x8ae922d64258b8a40d290b4a53029634a5a5310b4c530328cd1636459d926365254e122e84aa212ee873aa2c2d90aa24ac9930b4944029100a67631100c470462a11cad4b2b54689522214cad84c0213108744a430092cce4d1225b58a6f12ad84cb4b45b591d9449bc52da551b2946f251cca1c54876522b6145959185088ac242b09282e2330 ++
      wordBlock 18 11 0x9b334768a2b4c2a9d128884b234a48d2ad90c4e945bda2b64⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h10 : BetaIrreducible3Modes.m1818.check models[3]! input10=true := by
  apply ModeRow.check_shared (columns := Suffix31112.fits)
  all_goals decide +kernel

def input11 : Chunk := ⟨7,
      wordBlock 18 60 0x25c48a518296b4aba432ccd166e4b19148505256e12a884bda1cd288bda2c9d92a264cd2299d8aa64462a1288051a25488886c6e1d1288c0094a825b58aa992aa84ab59312a0c6f232d2d16d6464411918476b129184b69546f251c294732536aa1c54871b21dac889822b598b6964b4b31420cb0b4595a2ca5251a0c46846261289888cc24330 ++
      wordBlock 18 6 0x2ad70c6f1476a946f1876aa2b5c⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h11 : BetaIrreducible3Modes.m1818.check models[3]! input11=true := by
  apply ModeRow.check_shared (columns := Suffix31112.fits)
  all_goals decide +kernel

def input12 : Chunk := ⟨8,
      wordBlock 18 60 0x5364a1d928b590962e25e48a40d290d4a58d31e48cb1b458b919534757149435254d495b848ba123684b9a12ee84bda1c2d88a6222e68b2764a334620118a851ac548a8522c14cad84c02131886c6e230088c6094a825b589b5c29ac4aa992ad64ab6131220c6ca32d2d16d64765126f14a4612da551c294cea876522da592d2cca0b462624b0b ++
      wordBlock 18 8 0x476892c8d2ad90c4e931bc4cb5b473a91d92⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h12 : BetaIrreducible3Modes.m1818.check models[3]! input12=true := by
  apply ModeRow.check_shared (columns := Suffix31112.fits)
  all_goals decide +kernel

theorem span1089 : BetaIrreducible3Modes.m1089.Ranked models[3]! BetaPrefixes.p33 4 12 :=
  ((((ModeRow.Ranked.leaf (j:=4) (ids:=BetaPrefixes.p33) input0 (by decide +kernel) h0).append (ModeRow.Ranked.leaf (j:=5) (ids:=BetaPrefixes.p33) input1 (by decide +kernel) h1)).append ((ModeRow.Ranked.leaf (j:=6) (ids:=BetaPrefixes.p33) input2 (by decide +kernel) h2).append (ModeRow.Ranked.leaf (j:=7) (ids:=BetaPrefixes.p33) input3 (by decide +kernel) h3))).append (((ModeRow.Ranked.leaf (j:=8) (ids:=BetaPrefixes.p33) input4 (by decide +kernel) h4).append (ModeRow.Ranked.leaf (j:=9) (ids:=BetaPrefixes.p33) input5 (by decide +kernel) h5)).append ((ModeRow.Ranked.leaf (j:=10) (ids:=BetaPrefixes.p33) input6 (by decide +kernel) h6).append (ModeRow.Ranked.leaf (j:=11) (ids:=BetaPrefixes.p33) input7 (by decide +kernel) h7))))

theorem span1818 : BetaIrreducible3Modes.m1818.Ranked models[3]! BetaPrefixes.p331 0 5 :=
  (((ModeRow.Ranked.leaf (j:=0) (ids:=BetaPrefixes.p331) input8 (by decide +kernel) h8).append (ModeRow.Ranked.leaf (j:=1) (ids:=BetaPrefixes.p331) input9 (by decide +kernel) h9)).append ((ModeRow.Ranked.leaf (j:=2) (ids:=BetaPrefixes.p331) input10 (by decide +kernel) h10).append ((ModeRow.Ranked.leaf (j:=3) (ids:=BetaPrefixes.p331) input11 (by decide +kernel) h11).append (ModeRow.Ranked.leaf (j:=4) (ids:=BetaPrefixes.p331) input12 (by decide +kernel) h12))))


end Seven.GateBits.BetaIrreducible3Rows2
