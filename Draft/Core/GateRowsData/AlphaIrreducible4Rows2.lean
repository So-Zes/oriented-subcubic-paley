module

public import Draft.Core.GateRowsData.Suffix21112
public import Draft.Core.GateRowsData.Suffix21212
public import Draft.Core.GateRowsData.Suffix22112
public import Draft.Core.GateRankedSpan
public import Draft.Core.GateRowsData.AlphaIrreducible4Modes
public import Draft.Core.GateRowsData.AlphaPrefixLists

@[expose] public section

/-! # Scalar-representative centre-word blocks -/

namespace Seven.GateBits.AlphaIrreducible4Rows2

def input0 : Chunk := ⟨22,
      wordBlock 15 60 0x710ae219c81b91072b4e865d443a8e7632ed8ddd1501ea06b42ae87950f4a8535216a54d4cca99d540ee885d11bb4576b300f6035c1eb84670ace15ac5078c0f1b1e688ce90e351d66d158aa958e8587938d1759d45668ad554cbac1758f0d663a261577357055e286c6c19c45d665d62 ++
      wordBlock 15 19 0x156ab3ca381e76c156b2ec8e2356150e65288c5cd6c1518c07389e74b603cc0d58d4b1ac⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h0 : AlphaIrreducible4Modes.m583.check models[1]! input0=true := by
  apply ModeRow.check_shared (columns := Suffix22112.fits)
  all_goals decide +kernel

def input1 : Chunk := ⟨24,
      wordBlock 15 60 0xcd16c07981ab0746152e069c2339037220e469ccaba887632ed31dacbb63774540ae83a50aba235510ea235488a953540ee165c63ba237657054e119c235856711a6246c4e98c0f182e688ce219d233a65158bacd9e4e8acd54caa9d7582eb1e3a2c7479e55855b84374c78d83388d15e ++
      wordBlock 15 21 0x3a0cb85cea8ee36303272bced39db05032a85972a6ed5e01a6150ee96a815c66c1518a07180e361⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h1 : AlphaIrreducible4Modes.m583.check models[1]! input1=true := by
  apply ModeRow.check_shared (columns := Suffix22112.fits)
  all_goals decide +kernel

def input2 : Chunk := ⟨0,
      wordBlock 15 60 0x868d0dd0a0094462ce85ed4d91264c500ca215654ad6b86072b7a58d4c9129525a38b6716d12e645d38d061b634c229b39368a9035286b3556caada2858d2d325b1cba39b2b3688a261a4e4d2aa2461914d239ad85414b1926325859286661617b234c69a396b64ad99a2a593964acb23 ++
      wordBlock 15 32 0x2adca3761d9952b37349dd142f2d545b550ad6570cb5c9b4736acd2e1a5e4d629ad669515ab503ca1194af2c63850b0bd650f4a8e959c53a54c1a99a⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h2 : AlphaIrreducible4Modes.m589.check models[1]! input2=true := by
  apply ModeRow.check_shared (columns := Suffix21212.fits)
  all_goals decide +kernel

def input3 : Chunk := ⟨1,
      wordBlock 15 60 0x510ab5ae56d4ade96352c7a688148529105320ac295882d9c5bc8b99174e35186d30db1a6ce4de4a16946829105234a50d4c82c555b2b09d215042b4858d0b821d04a2396992d8e6314d959b589a556484b20508708d2546144534c6a00d6562d6c840d0c1a64a94482c9c69314484d22 ++
      wordBlock 15 23 0x5b58b841b9c99d46978a1595062b506e814af2c2b5ac733421a34374971859d0b3a97b42f6a6c80d91264a⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h3 : AlphaIrreducible4Modes.m589.check models[1]! input3=true := by
  apply ModeRow.check_shared (columns := Suffix21212.fits)
  all_goals decide +kernel

def input4 : Chunk := ⟨3,
      wordBlock 15 60 0x96352c7a68814a929905a38b6716d12de45c38b991b4c36b26e30dcca6ce4da29bc93a8a7724f22a14146829105234b3556d6424684c10b1a1704a9996992d6660acc629b4536b0b241a4e51230c88ab4a8da5a450ed26b614292b52a5696b1428699aa5014b392d6c860c512164ac320 ++
      wordBlock 15 30 0xac629915aa8b6521b14b6196105418b8826355032a079421284658c10a14a62a99a86e85118bd897b434c46c814032885510cb2a56b54ade⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h4 : AlphaIrreducible4Modes.m589.check models[1]! input4=true := by
  apply ModeRow.check_shared (columns := Suffix21212.fits)
  all_goals decide +kernel

def input5 : Chunk := ⟨7,
      wordBlock 15 60 0x4d10a215655ad6b86072b7a58f4c9199285220a6415082a525520ac295882d9c5bc8db19b8c4d9c9bc93a8a85050b4a4414a1a9505320b1556362d955b59091a1304274858d0b821b043a095472d665b1cce29b2ab48a5261b194ce532b0d9194482c9c6931348a890592b0c82591cd22 ++
      wordBlock 15 22 0xdce277158d52a726751a5c4d6334a8a8315a82f20a1154ac2d6085070bc25644cd0288c5ed4d301b22⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h5 : AlphaIrreducible4Modes.m589.check models[1]! input5=true := by
  apply ModeRow.check_shared (columns := Suffix21212.fits)
  all_goals decide +kernel

def input6 : Chunk := ⟨8,
      wordBlock 15 60 0x510cb2a56b5c30399213246688148529525420aa4168e2d9c5b44b791acc36986d64db1a60e4d9c9b4537927114f22a40d4a1acd55b44b6b21b04a9995472d325accce29ac5368a6d64b202ad26b653d928da876856a4b8897913632a56a1434a1999aa5015441ad6c992aa24164ac320 ++
      wordBlock 15 31 0x5610aa0a9822b185e294c8ad9435bd0eca6b595032e206879614ad60943d2a225474c2999565314a7497515334b3b21ba14062f625ed1402a806⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h6 : AlphaIrreducible4Modes.m589.check models[1]! input6=true := by
  apply ModeRow.check_shared (columns := Suffix21212.fits)
  all_goals decide +kernel

def input7 : Chunk := ⟨10,
      wordBlock 15 60 0x5952b2ad6b4ad6b84070c0e58d4c919a213444a4414a92a1054a4aa41a0c36b26d8d3a8a91a52a0b1b168aad955b45091a13a42a086c1298e54ccaa396992d665b1cc159b2b3689448ac902ad335b0a82963236326e8d3a7284384685014bd91b235006a20e68a964e4d22a2421904d22 ++
      wordBlock 15 36 0x8766b2a2181150d2e6a5e2a5ae4b5e9b4736aa6d5a6b1866b0ed4ad597954e90a5614af2c635ac70a0e50e4a1e9516a66a1a34374288c59d0bda9b224c989a21402a806⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h7 : AlphaIrreducible4Modes.m589.check models[1]! input7=true := by
  apply ModeRow.check_shared (columns := Suffix21212.fits)
  all_goals decide +kernel

def input8 : Chunk := ⟨14,
      wordBlock 15 60 0xbac785b31d163a3cd2b9e55815b15e7034e40dc8d39837432ea65da63b63a06b417a835d429a90b52a6e165c6cbb2b807b05ae12bc469891b13a6346cd9d9b4739930d971bd55af1dab16b7006ec8e8dad405b92b837b103664e6356e98ddd1d0f5b9ab9d3987aba4cba44eb66eb667b2 ++
      wordBlock 15 12 0x710d510ea81e3056364e255c68bacea1b3513aaa65d23⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h8 : AlphaIrreducible4Modes.m589.check models[1]! input8=true := by
  apply ModeRow.check_shared (columns := Suffix21212.fits)
  all_goals decide +kernel

def input9 : Chunk := ⟨15,
      wordBlock 15 60 0xaa997482eb1e16cc3598c8b34ae790cf2ac0ad8af385a7234ee32815d06ba90b5422e165c55b8d972b2e715dacc03d82d711a6274c54199cb367670ece64e37a8b663b5cf68c5adc01d1b5c40d993983ab99074c741d688f5445a991847b18331b57121437a8af5448ba458c81c6d63b4 ++
      wordBlock 15 15 0x19931dd054ceaa0d7443346674cab10c6d1c4aba48749ceb21d67544e⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h9 : AlphaIrreducible4Modes.m589.check models[1]! input9=true := by
  apply ModeRow.check_shared (columns := Suffix21212.fits)
  all_goals decide +kernel

def input10 : Chunk := ⟨17,
      wordBlock 15 60 0x7591436aa27554cba4186a70d66322c7459a5582f309e616ac479c2839107234e569ccd3a19771940d682f5429a90b52a6a62d508ab5373b2ed1601ec06b83d71306374cd9d9bcb3996751cee545b2eb4e1b2a80b7257103664ea991718ae6ae11ec60ce341d665d62cd22eb66eb663b4 ++
      wordBlock 15 15 0xea3a88d611ac2b58a173a65c1561e4c6c98da3891712ae355d243a4e⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h10 : AlphaIrreducible4Modes.m589.check models[1]! input10=true := by
  apply ModeRow.check_shared (columns := Suffix21212.fits)
  all_goals decide +kernel

def input11 : Chunk := ⟨21,
      wordBlock 15 60 0xa89d7482e91dd63c2d386b31916323c64d9a4334ae790cf2ae169c8d3a997632ed8ddc6505ea90b52a6a94dc6cbb2b76b305ae274cce59b3b379670ece659d45c6f3adaaad775a71dae7b462d6ec8e8dadc95c1bd993983ab883a88b718b18331b571a0e932aa45d22c7419a4586f516b ++
      wordBlock 15 16 0x732b533ae88e11ac6c79a3187931b47122e255d243a4e759d436a8acd44c⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h11 : AlphaIrreducible4Modes.m589.check models[1]! input11=true := by
  apply ModeRow.check_shared (columns := Suffix21212.fits)
  all_goals decide +kernel

def input12 : Chunk := ⟨22,
      wordBlock 15 60 0x759d436a8acd54cba477582eb1e169c2d986a70d663a2cd219a5581ab0b57206e441cad399a7432ea8dd8cbb59a03d40d6a14d488a9535316ad4dcecbb4576b300f612bc6e99bcb0d967b462d6ec8ea02e2066157735734767117120eb32eb16320cf22c379c6d3ad9a2d755a6eb663b4 ++
      wordBlock 15 13 0x3a8e77458467142e303c6c59c433a4674cc58cc6d1c4ab8d1⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h12 : AlphaIrreducible4Modes.m589.check models[1]! input12=true := by
  apply ModeRow.check_shared (columns := Suffix21212.fits)
  all_goals decide +kernel

def input13 : Chunk := ⟨24,
      wordBlock 15 60 0xbac785a71916323c7458e8f3cab01e60bcc579c0d39107334ea65d8cbb4c76b2ed8e80f502ba06b417a855d488a9535422a94dc6cbb4584af09ae234c48d89d31506346c6e99ccb3a8e1b2c76ae00dd91d405c40cc2ad8d5b8437106e98ddd1dd15ce22e242aa461abaad375b30dae7b2 ++
      wordBlock 15 18 0x1dd1611ac23b8c173443a0cab0b98398d938917126e93aa27554caa9d7482e92dd60⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h13 : AlphaIrreducible4Modes.m589.check models[1]! input13=true := by
  apply ModeRow.check_shared (columns := Suffix21212.fits)
  all_goals decide +kernel

def input14 : Chunk := ⟨0,
      wordBlock 15 54 0xaa6a8d35b230e9a5b14d912a066c68d8f26744ceaa11a142ccab99a85104a2194752ce869d134526a95104a21544328ab5952b2ae1824305863d345268d14a92d1c5b38d6626ce4f22a46968aad9594c72d8e6b115052b525e45421a95a850d0bd0a22c306⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h14 : AlphaIrreducible4Modes.m599.check models[1]! input14=true := by
  apply ModeRow.check_shared (columns := Suffix21112.fits)
  all_goals decide +kernel

def input15 : Chunk := ⟨1,
      wordBlock 15 57 0x2d5d95e66998a46a8d352272d80ad41b1e37406e894ac2d60850b2a225674af428865118a3016462ce8690cd3a26884d18a2154432caa86212c0e58e4b1e9a0b344268a14852a905a38b671b4c4d9ca40d48829905a2ab68a130427486c12d326d11505995859c8d31c306⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h15 : AlphaIrreducible4Modes.m599.check models[1]! input15=true := by
  apply ModeRow.check_shared (columns := Suffix21112.fits)
  all_goals decide +kernel

def input16 : Chunk := ⟨3,
      wordBlock 15 55 0x1099a530cb612f2099d53a52845508cb11563042f2951c5918b3a9a60510aa221642aca986092c6a58e4d149a345220b4716d12de46b30da626d14de49c453c8a91a5320b6556d12dac848d09821d04b4c96b3358a6cacda22b526c65339428685e851153474b19⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h16 : AlphaIrreducible4Modes.m599.check models[1]! input16=true := by
  apply ModeRow.check_shared (columns := Suffix21112.fits)
  all_goals decide +kernel

def input17 : Chunk := ⟨7,
      wordBlock 15 60 0x35e86d7937a2913522aa64d4caacd45b530d8e1d34b5e9743358e6d1cda9285650d4a8197154c6aa566119423585072a2e615a68a5104a215455c30596073468a4296ce2da25d38d661b4c36b26d8d36726d14f22a46968aada25b592d325accba39ac536566d115052b5258c931942f4 ++
      wordBlock 15 5 0x28d6532d0d7218d14ab⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h17 : AlphaIrreducible4Modes.m599.check models[1]! input17=true := by
  apply ModeRow.check_shared (columns := Suffix21112.fits)
  all_goals decide +kernel

def input18 : Chunk := ⟨8,
      wordBlock 15 58 0xab2979436b86d7948aadab285056acad617102f2c68793a4274c52b0a5796b1ad6584610bca50d4c1a990b334266a26864d149a31442a8865110b2aa182430586212c72688148529905520b4716ce2de46b30da626ce5220b6b21b04b63974736b0a82a6324e9d0a1a5464d15⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h18 : AlphaIrreducible4Modes.m599.check models[1]! input18=true := by
  apply ModeRow.check_shared (columns := Suffix21112.fits)
  all_goals decide +kernel

def input19 : Chunk := ⟨9,
      wordBlock 15 60 0x36b86d794c8a995874d2d7a6b2cda5283250a0a1597102e2a5e54dd0a6314e98a5654af2d605acb0a0e16842f095172b3a568cc2999a1334534426a9510aa221642aca959570c1258e4d059a213450a42948829525320b6716d12e9c6d3136726d14f22a4421b014292b5328656564d15 ++
      wordBlock 15 4 0x532d28ccaa716f5⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h19 : AlphaIrreducible4Modes.m599.check models[1]! input19=true := by
  apply ModeRow.check_shared (columns := Suffix21112.fits)
  all_goals decide +kernel

def input20 : Chunk := ⟨10,
      wordBlock 15 60 0x36b86d7937aa9025322a654a1415012f2a5e58d0f1ba14e98a5796ad2d65846108ca17aca1a943d2a3a5674ad19855334134326884d52a2216462ca959550c1258e4d119a345220a5494c82d1c5b38b6896f235186d30daca6d14f22a34166acb599b2a56a4d8ca6324e9d0a1a6562cac ++
      wordBlock 15 4 0x86345538b6816f5⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h20 : AlphaIrreducible4Modes.m599.check models[1]! input20=true := by
  apply ModeRow.check_shared (columns := Suffix21112.fits)
  all_goals decide +kernel

def input21 : Chunk := ⟨11,
      wordBlock 15 58 0xaae95a52f550c68aa69b4b36b4a64d4caadab9ac7368cad59795343c6e8931aa74a846b0bd650f4a8e983532ae668a8865110a2ad642aca986072c6a68d148829525320b4716ce2da25bc8db1a6d151a0a40d68aad955b452d8e5d1cda228525414d0ca63252b50a1a50ca68e⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h21 : AlphaIrreducible4Modes.m599.check models[1]! input21=true := by
  apply ModeRow.check_shared (columns := Suffix21112.fits)
  all_goals decide +kernel

def input22 : Chunk := ⟨12,
      wordBlock 15 60 0x532d0c68d7a1b5c36bc9e594c9ad945b46b6ae1b1c3a68759368ca1415012b589d314acc23085072b2e615ccd099a29a2134526a95104a221654acaa59570c12588cb1c9a285220a5494c82d9c5b44ba71b4c36c69b39368a8d096c72e8e6b114292e22a5696b142f4951932b16564b19⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h22 : AlphaIrreducible4Modes.m599.check models[1]! input22=true := by
  apply ModeRow.check_shared (columns := Suffix21112.fits)
  all_goals decide +kernel

def input23 : Chunk := ⟨13,
      wordBlock 15 60 0x36b89e554c9adab87450e8ca1595ab2c6a6c7131aa7484e989d896b0428485e50bd650d4a8898573232654ccaa99569a213452882510aa221455ac8559530c12182c31096072c72682cd109a225520b791b4c36b2a40d4882d9586c12d8e5d1cd629b2b3688a8297113746a0694ad2cac ++
      wordBlock 15 2 0xad296d5⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h23 : AlphaIrreducible4Modes.m599.check models[1]! input23=true := by
  apply ModeRow.check_shared (columns := Suffix21112.fits)
  all_goals decide +kernel

def input24 : Chunk := ⟨21,
      wordBlock 15 60 0x874d2d7a5b0cda39b5656acad616342e2a5e58d1a1b1c4c6299d540ca81e508aa579614ad5a85070a1650f4a83985330aca20944628ea5918d30a68a5104a215455ac8559550c1618f4b0396353450dac9b635234b4556d64b5996c72e8e6b14dac2a0a68653a72c2c5ac508d1441c306 ++
      wordBlock 15 3 0x9a361812da3⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h24 : AlphaIrreducible4Modes.m599.check models[1]! input24=true := by
  apply ModeRow.check_shared (columns := Suffix21112.fits)
  all_goals decide +kernel

def input25 : Chunk := ⟨22,
      wordBlock 15 60 0x5aba9a15346a8a85950b6ae5ae4b602a0c56b0b8326354e909d31422ac2b5ac0b5961424a1e951130ae64614752ce86980d3a2688510b0c0e182c31096072c6a58e4b1e9a0b344268a4d1a29105520d461b4c5320b4556d1427486c10e825a64ba39b2b368a6d616323746a06a6561445⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h25 : AlphaIrreducible4Modes.m599.check models[1]! input25=true := by
  apply ModeRow.check_shared (columns := Suffix21112.fits)
  all_goals decide +kernel

def input26 : Chunk := ⟨23,
      wordBlock 15 59 0x5c14bd6268d59510c525824b1896c33694ad417903740a5614af2c2b5ac70a12142ca88985330acb3896742cea690cd30a6884d18a215642ac8c86092c72682cd142a905d38da61b595220b4556d6424686c10e82531cb4c96b32d8e6cacdac28525414d0ca74e846932b0a229a63⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h26 : AlphaIrreducible4Modes.m599.check models[1]! input26=true := by
  apply ModeRow.check_shared (columns := Suffix21112.fits)
  all_goals decide +kernel

def input27 : Chunk := ⟨24,
      wordBlock 15 60 0x2f5cb575340a6aa51530e8a5af4b612a0c5464bd11ba04c6aa1154aca95e588ab59611ac28498345104a2314752c8c59c4b3a9a614d149aa54412c8c5952b2aa182431096232c6a58e4b1e9a286a30da61b595220a4694c82da287412d326b14da22c64686540d295a288ab2b21834b19⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h27 : AlphaIrreducible4Modes.m599.check models[1]! input27=true := by
  apply ModeRow.check_shared (columns := Suffix21112.fits)
  all_goals decide +kernel

def input28 : Chunk := ⟨25,
      wordBlock 15 60 0x8635344d6c82daa96c25418ad417152f205e88dd01ba24e90a0794a42c2958c6b56a1184283850b287a60d4c2b99545104a2194602ce2690cd301a614d14a209442a8ab86070c1618f4b0396352c78a429b635220a64168aada286c10e82531cb5996c7358a6d116325086a569441cd15 ++
      wordBlock 15 2 0x16aea68d⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h28 : AlphaIrreducible4Modes.m599.check models[1]! input28=true := by
  apply ModeRow.check_shared (columns := Suffix21112.fits)
  all_goals decide +kernel

def input29 : Chunk := ⟨26,
      wordBlock 15 60 0x2ce09a061812d145b290e9a6ca4da32a0c5464ad595ac2f2c6878d8f27484e98a079415a95852b2b18e1424c2b991932a4a2094432ce26980d30a68a4d189aa54412c8c59550c12588cb1c9a233468aa41a8c369909821b04a6396992d665b1cba39ac45c44d0ca84352b508d0d31acac ++
      wordBlock 15 1 0x1461⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h29 : AlphaIrreducible4Modes.m599.check models[1]! input29=true := by
  apply ModeRow.check_shared (columns := Suffix21112.fits)
  all_goals decide +kernel

theorem span583 : AlphaIrreducible4Modes.m583.Ranked models[1]! AlphaPrefixes.p31 10 12 :=
  ((ModeRow.Ranked.leaf (j:=10) (ids:=AlphaPrefixes.p31) input0 (by decide +kernel) h0).append (ModeRow.Ranked.leaf (j:=11) (ids:=AlphaPrefixes.p31) input1 (by decide +kernel) h1))

theorem span589 : AlphaIrreducible4Modes.m589.Ranked models[1]! AlphaPrefixes.p31 0 12 :=
  ((((ModeRow.Ranked.leaf (j:=0) (ids:=AlphaPrefixes.p31) input2 (by decide +kernel) h2).append ((ModeRow.Ranked.leaf (j:=1) (ids:=AlphaPrefixes.p31) input3 (by decide +kernel) h3).append (ModeRow.Ranked.leaf (j:=2) (ids:=AlphaPrefixes.p31) input4 (by decide +kernel) h4))).append ((ModeRow.Ranked.leaf (j:=3) (ids:=AlphaPrefixes.p31) input5 (by decide +kernel) h5).append ((ModeRow.Ranked.leaf (j:=4) (ids:=AlphaPrefixes.p31) input6 (by decide +kernel) h6).append (ModeRow.Ranked.leaf (j:=5) (ids:=AlphaPrefixes.p31) input7 (by decide +kernel) h7)))).append (((ModeRow.Ranked.leaf (j:=6) (ids:=AlphaPrefixes.p31) input8 (by decide +kernel) h8).append ((ModeRow.Ranked.leaf (j:=7) (ids:=AlphaPrefixes.p31) input9 (by decide +kernel) h9).append (ModeRow.Ranked.leaf (j:=8) (ids:=AlphaPrefixes.p31) input10 (by decide +kernel) h10))).append ((ModeRow.Ranked.leaf (j:=9) (ids:=AlphaPrefixes.p31) input11 (by decide +kernel) h11).append ((ModeRow.Ranked.leaf (j:=10) (ids:=AlphaPrefixes.p31) input12 (by decide +kernel) h12).append (ModeRow.Ranked.leaf (j:=11) (ids:=AlphaPrefixes.p31) input13 (by decide +kernel) h13)))))

theorem span599 : AlphaIrreducible4Modes.m599.Ranked models[1]! AlphaPrefixes.p32 0 16 :=
  (((((ModeRow.Ranked.leaf (j:=0) (ids:=AlphaPrefixes.p32) input14 (by decide +kernel) h14).append (ModeRow.Ranked.leaf (j:=1) (ids:=AlphaPrefixes.p32) input15 (by decide +kernel) h15)).append ((ModeRow.Ranked.leaf (j:=2) (ids:=AlphaPrefixes.p32) input16 (by decide +kernel) h16).append (ModeRow.Ranked.leaf (j:=3) (ids:=AlphaPrefixes.p32) input17 (by decide +kernel) h17))).append (((ModeRow.Ranked.leaf (j:=4) (ids:=AlphaPrefixes.p32) input18 (by decide +kernel) h18).append (ModeRow.Ranked.leaf (j:=5) (ids:=AlphaPrefixes.p32) input19 (by decide +kernel) h19)).append ((ModeRow.Ranked.leaf (j:=6) (ids:=AlphaPrefixes.p32) input20 (by decide +kernel) h20).append (ModeRow.Ranked.leaf (j:=7) (ids:=AlphaPrefixes.p32) input21 (by decide +kernel) h21)))).append ((((ModeRow.Ranked.leaf (j:=8) (ids:=AlphaPrefixes.p32) input22 (by decide +kernel) h22).append (ModeRow.Ranked.leaf (j:=9) (ids:=AlphaPrefixes.p32) input23 (by decide +kernel) h23)).append ((ModeRow.Ranked.leaf (j:=10) (ids:=AlphaPrefixes.p32) input24 (by decide +kernel) h24).append (ModeRow.Ranked.leaf (j:=11) (ids:=AlphaPrefixes.p32) input25 (by decide +kernel) h25))).append (((ModeRow.Ranked.leaf (j:=12) (ids:=AlphaPrefixes.p32) input26 (by decide +kernel) h26).append (ModeRow.Ranked.leaf (j:=13) (ids:=AlphaPrefixes.p32) input27 (by decide +kernel) h27)).append ((ModeRow.Ranked.leaf (j:=14) (ids:=AlphaPrefixes.p32) input28 (by decide +kernel) h28).append (ModeRow.Ranked.leaf (j:=15) (ids:=AlphaPrefixes.p32) input29 (by decide +kernel) h29)))))


end Seven.GateBits.AlphaIrreducible4Rows2
