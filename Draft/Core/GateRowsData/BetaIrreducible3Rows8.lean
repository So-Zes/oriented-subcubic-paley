module

public import Draft.Core.GateRowsData.Suffix31121
public import Draft.Core.GateRankedSpan
public import Draft.Core.GateRowsData.BetaIrreducible3Modes
public import Draft.Core.GateRowsData.BetaPrefixLists

@[expose] public section

/-! # Scalar-representative centre-word blocks -/

namespace Seven.GateBits.BetaIrreducible3Rows8

def input0 : Chunk := ⟨27,
      wordBlock 18 57 0x2c3106691294605282d94a868179aa5c702b5c4a8722a29458a817aa133a8cc2a530b13a6c6cab1ccaccca499592c54509814b635309594887098296cea9b46c260459d918404a101484052141495b661019a64682b5a8407210290f6a5402a4c1a9326a500b140116564616127714b095905e66141a0b5b33a9160e4a141a850⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h0 : BetaIrreducible3Modes.m2790.check models[3]! input0=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

def input1 : Chunk := ⟨42,
      wordBlock 18 60 0xb244c15ad0666823740ad6444c9113a449738407a12168487a12ee8585a1cad873aa201d882d6402b900ce46f2a54629918a744a9d2aa817aa0f6a9182a470a9462a6f1aa462ac64b03bac0f6b11c016ce12d8e148885b3a1a0b9089a4c25aa442c26004bd81364093a449921266a12b0a719222b090ac24a0ba417a90eeb04aec5288b0564a23 ++
      wordBlock 18 12 0xadd02b94b0c402b640ae704ac991bc423941158620158a84e9cca⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h1 : BetaIrreducible3Modes.m2790.check models[3]! input1=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

def input2 : Chunk := ⟨43,
      wordBlock 18 60 0x8e1044c1a6402c113b240ec913056b41b5c08dd023a48407a1a1b872b61cd28807620358abc62c1d900ce4cada516296d6a6162a05ea84cea330a9162a530aa162ac64b01bac53009b444b6389b462ad193296a910ab15012c604e102585096b448d21256e122684b1a12f688a024280a43da9500b14022ca5a417a9468b04cec46890a824a23 ++
      wordBlock 18 14 0x5e8ac6c10add246a98589a46d1a599ac310066a82b5cb21a04561056141982⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h2 : BetaIrreducible3Modes.m2790.check models[3]! input2=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

def input3 : Chunk := ⟨44,
      wordBlock 18 60 0x660823840a50c45418b2162c8da419a9900a9b26cd0208e9026f1113a448f212d2e10ee84a6220b588a622c9d900ae4ccaa6462a6f1aa462ac64b03bac0f605b381b4c85b3a1a0b92a864ca5a433a96ce04bd813a4093a4254109524494384a0212f688a022cad90a029500a9402a508b046e22b08aa864a0ba43ba9468b11a2ccea90a829508 ++
      wordBlock 18 9 0x246e90ad329d02aa4202b5c0ae9046f1b21a018ca⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h3 : BetaIrreducible3Modes.m2790.check models[3]! input3=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

def input4 : Chunk := ⟨45,
      wordBlock 18 60 0xa64029ce2a8c02a900b240ec91308e9026f1113a44b4b85b5a1cad8734a1cea882d6402b900ce46caa435a9910a744aa4e1a94c2c530b1b28158d05b3827510a54c2d9510b984b638522216ce8682e42e692b8690ceaa442ac5404bd813a409304258d1230849531264a12c68ab262cad9334a90f6a5402a500b140222b090ac290eeb04cecce2 ++
      wordBlock 18 11 0x246e90ae5298cab1b442ba491b24198a08e521ce28b23690e6⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h4 : BetaIrreducible3Modes.m2790.check models[3]! input4=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

def input5 : Chunk := ⟨46,
      wordBlock 18 60 0x8d104541880b62c8d9284e9900aa402c913b3408139c0666a101e840ba122e84a622298900ae46f292a26911ba44ae96d6a64629d12a74aaa0f6a94c2a6f1b14c01b4c09b4626d18ab46a910ab15012c604bd813440950425491250c495b12648499a84bda22808b0b642809334aa500a9422a528b046ec500a54a2c12bb04cec5288b0569508 ++
      wordBlock 18 14 0xad102b4c11b46208d91b46a908b1b442b9c92bc4239488056970aa742818c2⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h5 : BetaIrreducible3Modes.m2790.check models[3]! input5=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

def input6 : Chunk := ⟨47,
      wordBlock 18 60 0x8b2369900aa400237411524498a8407a16d68686e1cd2880d622988b276403392b2690d6a5b5a9c5ca81daa11ba91c2ac64b01dac10bb09c2c70a0563416ce06e3027510a54c2d9510b984b6385b3a26d190b9a90cea9b46c260b1180134404e9025410963449431254c495b84a0212e688a0242809286e9500a9402ccd28b096905e9288ecce2 ++
      wordBlock 18 12 0xadd02b9491b46a908b1b442b5c11dc6a87006628456108d104541⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h6 : BetaIrreducible3Modes.m2790.check models[3]! input6=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

def input7 : Chunk := ⟨48,
      wordBlock 18 60 0x8e1220ada51829840aa102c84004e7023a412d2e101e840ba16d68686e1c158734a402b92b269518a5b5a9918a744a9d2aa9386a518aa46016ce09d44295310b984b6385b3a4ae1a433a96cea9b46a91004b9825850963425ad1254c498284a0212a08b2b642809286e9440a7192a440a94a2c440b344a22a0a41ba9c6cb04aec5288b05642a0 ++
      wordBlock 18 7 0x2b8c0ae702ba408e50456188056a310⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h7 : BetaIrreducible3Modes.m2790.check models[3]! input7=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

def input8 : Chunk := ⟨49,
      wordBlock 18 60 0x8b2369066a6402a900b044ecd0208e90454912d2e16d6872b61cd288a622c9d91bca4a89932b690d6a446e96d6a64629d12a8cc2a530aa462c06eb03dacd0a06d3026d189b464aa193296a6d1aa442ac5404e1013a4095042549096b448d21250e128084a8212f688a024280a54029c64a9402a508b046e22a08b296906eb04cec46890a829508 ++
      wordBlock 18 14 0x91aa42b4c11b46208d91b46a908066a82b5ca5c2a9d0a0660823841150620ad⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h8 : BetaIrreducible3Modes.m2790.check models[3]! input8=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

def input9 : Chunk := ⟨50,
      wordBlock 18 60 0x115062c858b23690e6a6402a9000664823a40969444e9123ca16d6873aa20b588a622c9d900ae46f2a435a911ba546296d6a64629cd2a83daa918b042ec6f2b342816ce0a54c2d9510b984b6385b3a1a0b90b9a4ae1a433a96cea9b44134404e9025410963449431254c499284a0212b084b9a42809334a90f6a5402a500a942222b090ac24a0b ++
      wordBlock 18 11 0x246e90ae5246d1aa422c6d10ad702ba491bc4198a08e502344⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h9 : BetaIrreducible3Modes.m2790.check models[3]! input9=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

def input10 : Chunk := ⟨51,
      wordBlock 18 60 0xa8c02a900b240c23a40967425a512d2e101e840ba1c158734a201d900ae4ac9a446e912ba546296d6a64429918a744a9d2aa94c2a918b0cc2c7320563416ce06e30275112d8e16ce89b4642e692b8690cea5b3aa910ab15013a40963448c21254c499a84b1a12e68ab262c2d9286e9500a9326a500b1402cd12a54a2c12bb04cec5288b0564ce2 ++
      wordBlock 18 9 0x2c6d10ae702ba408e52201511306202da439a9900⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h10 : BetaIrreducible3Modes.m2790.check models[3]! input10=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

def input11 : Chunk := ⟨52,
      wordBlock 18 60 0x115069900b244c199a08dd02b6112d2e101e840ba12988585a1a1b870b620358889a223688a622a23900ae4033928ce4a89a44ae9918a74aaa05ea846ea918ab192c076b34281b4c12d8e422693096a910b0982c46004d102541096b4494312648499a8489a123684a02228090a024a1ba41da9500a9402a5088b096905eb04aec5088b0564a23 ++
      wordBlock 18 12 0xadd02b4c8589aa908b0c402b9c11dc4456188056970aa74282344⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h11 : BetaIrreducible3Modes.m2790.check models[3]! input11=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

def input12 : Chunk := ⟨53,
      wordBlock 18 60 0xaa1c2c86811584198208e129840aa102c84008dd023a4125cc4b4b8407a1a1b8734a201d880d62c1d92b269458a5b5a9858a81daa470a9386a858b01dac6ca0563416ce09d4429530b65442e612d8e16ce89b4690cea9b4413a409614258d1254c495b1260a123684a0212a08b2b642809286e9440a9102ccd28b296905ea71b2c46890a824a23 ++
      wordBlock 18 6 0xadd246a90ae5246d10ad704771⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h12 : BetaIrreducible3Modes.m2790.check models[3]! input12=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

def input13 : Chunk := ⟨54,
      wordBlock 18 60 0x11bc42394880544585892369066a51829840aa102c840b244c199a06e7023a41132444e98407a16168686e1cea882d6402ba446e9518a64629d12a74aaa0f6a846eac64b03dac6f28522216ce8682e4aa19329690ceaa44012f604e1025851260849921266a128088a024280a5102a440a94a2c11bb110222b08b2964a0bb04aec5288b05642a0 ++
      wordBlock 18 5 0x4af10ae52c3100ae702ba4⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h13 : BetaIrreducible3Modes.m2790.check models[3]! input13=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

def input14 : Chunk := ⟨55,
      wordBlock 18 60 0x91b261c258b2369900b044ec300b240ec91308dd044c9113a449738407a1a1b872b61cd2873aa201d882d62c1d900ae4033a516296d6a61629910a817aa133a94c2a858ab192c6ca05b3826d112d8e16ce8682e2ad1a433aa6d1ab152c260b118012f604d9024c11230848d21256e122684b1a9500a9402c50088ac22c25a417ac133b33aa4a23 ++
      wordBlock 18 6 0xadd246e9b0c40235c0ad7210ad⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h14 : BetaIrreducible3Modes.m2790.check models[3]! input14=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

def input15 : Chunk := ⟨98,
      wordBlock 18 60 0x702d5c4a8722a1ca89a54629910a74aaa270a9182a470a9462c270b11c2c4c9b1b2ac6f2c44af1310c4c631328c5c4b1910c856f2318c8d932761d0ca34488d1a27472ad1dc5948866221a1956b65690cea5b3ac260b11832310ca4434163d2d8dc99272669905e661619b9c682d5a858a417a9528b04aec528b34ab20b5c8ac32771d04af42b0 ++
      wordBlock 18 20 0x69675c48da4bbaa266c644f49736ae51c460a732aa310c62234761696b692f6d256d98a8676b1a8b06a991ab9c⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h15 : BetaIrreducible3Modes.m2790.check models[3]! input15=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

def input16 : Chunk := ⟨99,
      wordBlock 18 60 0xd1d859b84b340b2681d044f4310d244f495bd2d6dada5722a1cdaaa5162a05ea83daa330a93c6a530c9d872b59d02b6a6d1ab152c260ca4434b63662019ba4686b5a88072161c8807260a90f6a5402a468a9402c500b344b12a0c4c031364c4dd32300d0c01905e641b99850661619a5c6aa86905ea51a29c6cb11a32330d05cf47326a14342a0 ++
      wordBlock 18 4 0x6768a9666691c1aa54⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h16 : BetaIrreducible3Modes.m2790.check models[3]! input16=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

def input17 : Chunk := ⟨101,
      wordBlock 18 60 0xa4b9a9ce2d0c4347516b695c0ad712a1c888a73aa9d12a8cc2a4e1a94c2c4e9c42b712a8c4d531910d052f42a8d12a34749d2d2d948866221a195a5b3b2910d058d907666101a0ad6a101aa8972101c8507264a90f6a5402a4c9a9402c500c4c031364c82b72300d0c019850682d690eea7152c133b33ab20b5d0cc3473266e31a850b338b2751 ++
      wordBlock 18 4 0x716371888692b690e6⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h17 : BetaIrreducible3Modes.m2790.check models[3]! input17=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

def input18 : Chunk := ⟨105,
      wordBlock 18 60 0x6a9529d0ad1a85a888a5183208dd0c43495ba83daa530c456f1318c646320a5d052f474965221caa17368aa6d1ab152c260c6d33291066201a1ad6a201aa8972141c8807260a90f6a54029c64a91a2a4c1a9402a508b046ec500b344b1300c4d132300d056f4300d1c49906e66261a09d6aa65aaa1a71b2c468c8cc34133d1cc9a850a542342a0⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h18 : BetaIrreducible3Modes.m2790.check models[3]! input18=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

def input19 : Chunk := ⟨106,
      wordBlock 18 60 0xb13c5ab8ca439a92e6a738b4153d1d4749536b695c4a8722a2911bb03dac4e9c456f1318c4d53135cc52a31918d02b742a8d2d2d94886865690ced058d988066e91a88072201c8987264a90f6a5402a4e9a9402a508b046ec500c4ac31300c4d9320adc8c03430066261a0b56a261aa99b33ab209dc82d722b0c9ac742b066e329508b338b2751⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h19 : BetaIrreducible3Modes.m2790.check models[3]! input19=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

def input20 : Chunk := ⟨108,
      wordBlock 18 60 0x6a221aa816b6b6cd02c82374702d244f4943d256d9dac6a1c1aa64a44aea076a89c2ac64b01db112bc4c632374cad874328d1dc594886b655c260b0982c460c5c2b2910d058f4b63641d998806a201aa8972201c992a41da9500a9402c11bb1402cd12c4c031344c4d931374c8c032749d056d905e66262905ea54a2c12bb1423209dd04ae9508 ++
      wordBlock 18 4 0xa89d9ab94d1d85a5ad⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h20 : BetaIrreducible3Modes.m2790.check models[3]! input20=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

def input21 : Chunk := ⟨112,
      wordBlock 18 60 0x89237248dd244c199a096742b590ad8444c911bc84973126aa101e843ba121e8585a1c15872b61cea880762a1b912a3112bc4c431318c4ca31918c8d932918d0ca34528d1a27472ad1dc416ce12d8e148885b3a1a0b930971488c8c43291004d9024c9093a4495b84bdb1374c9a2622b08b09642b09282f20b5c8ac32771d04af41738b0564a23 ++
      wordBlock 18 15 0x32888076482b640ae731518cad7018ca08e5045618433a1cca880562216c62234761⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h21 : BetaIrreducible3Modes.m2790.check models[3]! input21=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

def input22 : Chunk := ⟨113,
      wordBlock 18 60 0xc94032900d044f4500d240c15ad0656c23740ad66101e852a216d6872b61cd288076203588bda2af18b07644a891bca4cadc52a31910c856f2761cad6740add12a026d112d8c4da289b462ad1ca440137404e102585096b448d21256e122684a0212f688a022cad90a0312a0c4c031330c82b72300d0c0347128b2972330c9dc7473290a8342a0 ++
      wordBlock 18 24 0x5e882b7491aa41da28589a46d1c52834681066a82b5c890d72530d22a01585066081ba41130610f6852024480c45cf1500c64031b64⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h22 : BetaIrreducible3Modes.m2790.check models[3]! input22=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

def input23 : Chunk := ⟨114,
      wordBlock 18 60 0x85202248d8b2371500c94032741113a445ad123ca1298852a21cea8b276402b91bca4ccac42b7115bc4c631918c6d732918d02b740b5d12a34508d1ac416ce06d32148885b3a1a0b92a864ca5c5423170a04bd8138404e9024e90961449431256e128084a8222808ab262cad90a0312b0c8c03274988ac22ca59282f209dc82d722b090a8342a0 ++
      wordBlock 18 12 0xad3314a0ca4232b4cc62a348a80632a10ced1a84198206e9210f6⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h23 : BetaIrreducible3Modes.m2790.check models[3]! input23=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

def input24 : Chunk := ⟨115,
      wordBlock 18 60 0x843da16f68738b1500c64032500ca403475105b581d940b6944b4b852a21cd2900ae44a891bca4a33c42b712a8c644342a8d12a346b1d1d2416ce0b65442e612d8e148885b3a26d18ab4642e692b871488c6d332910d058c12e604bd824c1093a4258d84b1a12e68ab262cadc82b72300c9d2622b090ac24a0b933ab20b5c8cc34133d0cc32751 ++
      wordBlock 18 14 0xae532b5491b4728880ae9210d60662823948433b1888c854c16f60630844c1⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h24 : BetaIrreducible3Modes.m2790.check models[3]! input24=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

def input25 : Chunk := ⟨116,
      wordBlock 18 60 0xc94232900d14034913056b416d60656c199a076501dac136aa102e848ba129885b5a1a1b870b626f19122246f2c456f1318c5c4b1918c8c634328d14a3472ad1d274b4b06d3026d1852222ad1c5423170ac6d332310ca44012f6095042549096b449431256c499284a0222808aa262c2d90a024a1bc8c034300c82772330d04af4133d0cc22c15 ++
      wordBlock 18 19 0x4ad1cad101d9a91b4729088684e4af1c94c023948805418c289216248d8b23644809284f1900c82372500⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h25 : BetaIrreducible3Modes.m2790.check models[3]! input25=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

def input26 : Chunk := ⟨117,
      wordBlock 18 60 0xc54031900c6d932500c94232900d054f4702d1d4416d608dd049731262a101e84b5a16d68734a2035888da2c9d912224ac9c4c631918c8c632364ca463414bd1d2416ce06e302d9510b984b638522216ce90b9b150804d1013a40950425490963449431254c495b1264a123684a02228090a024a1bd0c022ae18b097209dc9dc741739288f2751 ++
      wordBlock 18 16 0xadd02b94d158646d1932772908cad302ba40662845618433a1036858da1ce28b2371173⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h26 : BetaIrreducible3Modes.m2790.check models[3]! input26=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

def input27 : Chunk := ⟨118,
      wordBlock 18 60 0xc52031880c921726a9ca2034480076504b4b8407a16d68686e1cad8734a2a1b912a24ac9932b7111bc4c631354c54a31712c646320a5c846f2918d052f472ad1d274b4b05b381b8c12d8e16ce8ab464ae1c6d332310d058c25850963425ad1254e128084a8222808b2b642809286f428088a822ae18b29722a0d04ae2c1590a824ce2c9d4742a0 ++
      wordBlock 18 13 0x1d9a0ae3246d1cad302b9c858bb151808e5210ce880541982852021ce2⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h27 : BetaIrreducible3Modes.m2790.check models[3]! input27=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

def input28 : Chunk := ⟨119,
      wordBlock 18 60 0xc6403208dc94032508ca4034113d0c434913056b445ad872b61cd28b2764488932b710adc456f1318c64631b5cc8297414bd12a34508d1d274b4b06d32148889b464aa1932971508c5c2b291004bd813a4095242585096b449431256c498284a8212c684bda228090a031344c8c032749d056e22a08aa662aa18b297209dc8cc3413390a8342a0 ++
      wordBlock 18 12 0x768a46d1c52832908cad3019aad1a841982843da248d8b2371500⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h28 : BetaIrreducible3Modes.m2790.check models[3]! input28=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

def input29 : Chunk := ⟨120,
      wordBlock 18 60 0xc54031900c94032900d1d442da5852a216d68734a402b912a246f2c4c631354c52a31918ca46340add02d742a8d12a34508d1ac7474905b3829530b65442e612d8e14888682e4ae1c5423170ad058c12e604bd81344093a425410963449431256c499284a0212b084b9a22808ab264280c8c032749d0c0222b08aa664a0b933ab209dc82d722b0 ++
      wordBlock 18 10 0xae5246d1ca4232b4c0ae90198a8433a10f68738a2c8d⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h29 : BetaIrreducible3Modes.m2790.check models[3]! input29=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

theorem span2790 : BetaIrreducible3Modes.m2790.Ranked models[3]! BetaPrefixes.p331 19 49 :=
  (((((ModeRow.Ranked.leaf (j:=19) (ids:=BetaPrefixes.p331) input0 (by decide +kernel) h0).append ((ModeRow.Ranked.leaf (j:=20) (ids:=BetaPrefixes.p331) input1 (by decide +kernel) h1).append (ModeRow.Ranked.leaf (j:=21) (ids:=BetaPrefixes.p331) input2 (by decide +kernel) h2))).append (((ModeRow.Ranked.leaf (j:=22) (ids:=BetaPrefixes.p331) input3 (by decide +kernel) h3).append (ModeRow.Ranked.leaf (j:=23) (ids:=BetaPrefixes.p331) input4 (by decide +kernel) h4)).append ((ModeRow.Ranked.leaf (j:=24) (ids:=BetaPrefixes.p331) input5 (by decide +kernel) h5).append (ModeRow.Ranked.leaf (j:=25) (ids:=BetaPrefixes.p331) input6 (by decide +kernel) h6)))).append ((((ModeRow.Ranked.leaf (j:=26) (ids:=BetaPrefixes.p331) input7 (by decide +kernel) h7).append (ModeRow.Ranked.leaf (j:=27) (ids:=BetaPrefixes.p331) input8 (by decide +kernel) h8)).append ((ModeRow.Ranked.leaf (j:=28) (ids:=BetaPrefixes.p331) input9 (by decide +kernel) h9).append (ModeRow.Ranked.leaf (j:=29) (ids:=BetaPrefixes.p331) input10 (by decide +kernel) h10))).append (((ModeRow.Ranked.leaf (j:=30) (ids:=BetaPrefixes.p331) input11 (by decide +kernel) h11).append (ModeRow.Ranked.leaf (j:=31) (ids:=BetaPrefixes.p331) input12 (by decide +kernel) h12)).append ((ModeRow.Ranked.leaf (j:=32) (ids:=BetaPrefixes.p331) input13 (by decide +kernel) h13).append (ModeRow.Ranked.leaf (j:=33) (ids:=BetaPrefixes.p331) input14 (by decide +kernel) h14))))).append ((((ModeRow.Ranked.leaf (j:=34) (ids:=BetaPrefixes.p331) input15 (by decide +kernel) h15).append ((ModeRow.Ranked.leaf (j:=35) (ids:=BetaPrefixes.p331) input16 (by decide +kernel) h16).append (ModeRow.Ranked.leaf (j:=36) (ids:=BetaPrefixes.p331) input17 (by decide +kernel) h17))).append (((ModeRow.Ranked.leaf (j:=37) (ids:=BetaPrefixes.p331) input18 (by decide +kernel) h18).append (ModeRow.Ranked.leaf (j:=38) (ids:=BetaPrefixes.p331) input19 (by decide +kernel) h19)).append ((ModeRow.Ranked.leaf (j:=39) (ids:=BetaPrefixes.p331) input20 (by decide +kernel) h20).append (ModeRow.Ranked.leaf (j:=40) (ids:=BetaPrefixes.p331) input21 (by decide +kernel) h21)))).append ((((ModeRow.Ranked.leaf (j:=41) (ids:=BetaPrefixes.p331) input22 (by decide +kernel) h22).append (ModeRow.Ranked.leaf (j:=42) (ids:=BetaPrefixes.p331) input23 (by decide +kernel) h23)).append ((ModeRow.Ranked.leaf (j:=43) (ids:=BetaPrefixes.p331) input24 (by decide +kernel) h24).append (ModeRow.Ranked.leaf (j:=44) (ids:=BetaPrefixes.p331) input25 (by decide +kernel) h25))).append (((ModeRow.Ranked.leaf (j:=45) (ids:=BetaPrefixes.p331) input26 (by decide +kernel) h26).append (ModeRow.Ranked.leaf (j:=46) (ids:=BetaPrefixes.p331) input27 (by decide +kernel) h27)).append ((ModeRow.Ranked.leaf (j:=47) (ids:=BetaPrefixes.p331) input28 (by decide +kernel) h28).append (ModeRow.Ranked.leaf (j:=48) (ids:=BetaPrefixes.p331) input29 (by decide +kernel) h29))))))


end Seven.GateBits.BetaIrreducible3Rows8
