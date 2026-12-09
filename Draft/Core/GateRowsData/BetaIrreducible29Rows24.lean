module

public import Draft.Core.GateRowsData.Suffix32111
public import Draft.Core.GateRankedSpan
public import Draft.Core.GateRowsData.BetaIrreducible29Modes
public import Draft.Core.GateRowsData.BetaPrefixLists

@[expose] public section

/-! # Scalar-representative centre-word blocks -/

namespace Seven.GateBits.BetaIrreducible29Rows24

def input0 : Chunk := ⟨297,
      wordBlock 18 56 0xd8d89b07676e45e91aad6a6d4f1b8336e48dbb40aed1acc99b3686cdc5b3761cdd8b5364d5a2756d1d5d27601dd82b76364d9c09e95c7a876bcd6af41b5231d4bc5b1a96c6a9b8466e989ba6676205e885b43c6dcd1b846b30a9ccd8b611ad85736285d8c0b668dd9d31b8427a10adcd476652b442ad40abc66b932b3361⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h0 : BetaIrreducible29Modes.m1006.check models[3]! input0=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input1 : Chunk := ⟨301,
      wordBlock 18 51 0x1bb6176a2ed113b7652ec65bb40b515bd5d27608dd9b29e88c7a995eba5ad18abcd6af45b5311d5a2db0a96e989ba66741d2d074b7446dd13b846b30a9d9a33668d6e109d8837a109ea8cb5406e445ccc1b5284d8a11d84476651e8447a212b442ad40ae442b932b3281ccd875281d4c075713⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h1 : BetaIrreducible29Modes.m1006.check models[3]! input1=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input2 : Chunk := ⟨302,
      wordBlock 18 56 0xcc589da8b76e91e95a7ad32b0f6af68ae48dbb34b3686cdc473762d446f515bd4bd35364d5bc7601dd823760add8d91e95c7a875ea85ad6aabcaeaf35b32a9d4bc75311d5a0f568bd5d2db1a96c6a9b8866ee89d88176645e885b43c6d0f4b540edd11b744f30a9ccd89bba1b5406dcd4cca1b674a7aa36e4caccd875713⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h2 : BetaIrreducible29Modes.m1006.check models[3]! input2=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input3 : Chunk := ⟨304,
      wordBlock 18 60 0x769d2b4a9af44abdaab446edc64bb44aed15bb46b3166cdaa75033d456f5274d5d276364d9c0b67127a571ea1d7ae96b5aaaf0bae51ad4c475633d5a0f568b6c2a5b1aa6e119b8816e999bba2741d2b446b41d2d443b5112dd11b846ae444cc2a73302d85736302d8c17674c741cdd8437620dd993ad406d073ccd99d8447a112b502af19b5281 ++
      wordBlock 18 2 0xbb6b5b9aa⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h3 : BetaIrreducible29Modes.m1006.check models[3]! input3=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input4 : Chunk := ⟨308,
      wordBlock 18 53 0x23da2968d25a899b06a6cadcc59b3686cdc4b374ecdd9b5073d444f515bd4d935631d5a2756d1d823760add9c4835020d68858441940868448f19a3c868f35a6a850ce8858d1195326285cc2a75303d846b615cd8a176302d9d3033661664c64cd8ca1a52349a87330aeccd98695c8ca0652819ab375713⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h4 : BetaIrreducible29Modes.m1006.check models[3]! input4=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input5 : Chunk := ⟨309,
      wordBlock 18 59 0x3362e1a6b0356614d8c554b18c0863a5d490c39021610c595b196b468421a46a32f68f18a5a1b96a325d94989126c1c9b2166c8d9b2b66cd2cc0bb3166cc99b3706cdc4b3766d41cf515bd49d3608dd82b767020d40858441a1123c668f59a6a85d58cf574b19532523398a17615cd8c0b668dd9d303366948d26a1cccd9859941932a3c2e⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h5 : BetaIrreducible29Modes.m1006.check models[3]! input5=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input6 : Chunk := ⟨310,
      wordBlock 18 57 0x3602d0e3585444d40c750741540455491640c59131911465ad8c8da32f6949d25a3196a0e5ad196bc65d94989126a849b0b66c859b2326c8d9b3366cd5cc0bb3686cda3b3711d444f5631d5b47601dd823458441a1123c868f35b568bd5d2f30a9d4c0f668c193363286cca1b52840cd8459948ca063cae94a066a1dccd875713⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h6 : BetaIrreducible29Modes.m1006.check models[3]! input6=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input7 : Chunk := ⟨311,
      wordBlock 18 54 0xd40c4390215524691a8f68a5a19968c65a8996b325ad1976526c8d9b2b73266cdc0b3706cdd273761cdd8b5364d5a27608dd9c4834420d40858f419408694c8f19a6a850ce885991195325cd198a1730a9d856b615cd8a176302d9a37674c0d6a464cd1a56a32869ab3058d416650654a8ca063c2e9a8773361⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h7 : BetaIrreducible29Modes.m1006.check models[3]! input7=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input8 : Chunk := ⟨312,
      wordBlock 18 60 0x1a41469958e99a5c839764c33060e10838d21520455011552458831640c595b196b468421a328691a8c99a32f68ea263b618f68a5a3396a0e5a899b06a6c1d9b0b66ccacc99b3681cdc4b3716d40cf511bd456f5749d9b2b67120d40835a28f19a3cd6d58cf5683d5a2e523394a0f30a9d8c0b63051664e3c2ad5c47611d0cd8464ca9a8773361 ++
      wordBlock 18 3 0x3514b9ae943446⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h8 : BetaIrreducible29Modes.m1006.check models[3]! input8=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input9 : Chunk := ⟨313,
      wordBlock 18 54 0xd8d8855011640c69928c8da3da28f6aa5a33968d25a8996a2e5d94989126c1c9b0b26cd2cc0bb3166cdc47374ecdd9b5073d444f511bd4d9356f1d891363640d58858441956868441a3323c66d58cf56730ce885991195326acad4c0f615a0d6a66a1c9ab333366d5c47674a0ce8435aa19328695c8ca065281⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h9 : BetaIrreducible29Modes.m1006.check models[3]! input9=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input10 : Chunk := ⟨314,
      wordBlock 18 52 0x1941469021a46a3ba18f68a5a3396b325ad1976526cac9b2b73702cdd273761cdd8b5033d444f56f10d40835621611058841a11068cc94b475633d5c0c33a21634464cc195325cd19a86b3362d4c0f615ad8c0b6305d9a37674c0d6a459931a56a3c2a94a1033a10d6a858d41932a6a1d9aa375713⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h10 : BetaIrreducible29Modes.m1006.check models[3]! input10=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input11 : Chunk := ⟨315,
      wordBlock 18 59 0x26ba5d4d663a66cc5875074d444435610e34839021540455491640c595b18e9065ad1a40a32668f18a3cd2949d25a8b96a325d949b2b66ccacc99b3681cdc473712cdd273761d444f515bd49d35749d823760add9c0834421940868441a2123c669aa17568bd5c0e6acacc2a7611ad8c0b668c94a126284d5c4433611665064ca8ca065281⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h11 : BetaIrreducible29Modes.m1006.check models[3]! input11=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input12 : Chunk := ⟨316,
      wordBlock 18 55 0x5901d40c455011640c59131a64a3da2968c65a8996a2e5acc96b465d949b2166cadcdc475113d4d935631d823763641a3323c868f35b5683d5a2f5703d5d2c33a219532528398a173362d4c0f615ad8a17668dd9d3035a98ca1a5cd49ab3330aecca1b674a0ce8435aa1665064ca19528695c8ca063c2e9a8773361⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h12 : BetaIrreducible29Modes.m1006.check models[3]! input12=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input13 : Chunk := ⟨317,
      wordBlock 18 55 0x69050cc1835491552459031941469021a52a3ba18f58a3da29686e5a3396b465ad4976526c1a9b0b73716cdd273761d40cf5113d4d936364d9c4834420d408356214e4458f41a3323c6694b475633d5c0c33a21634464cc973475303d856b6302d8c17674c1664e3c2a94bd25cd49ab3033a10d6a864ca1a5726a1d⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h13 : BetaIrreducible29Modes.m1006.check models[3]! input13=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input14 : Chunk := ⟨318,
      wordBlock 18 60 0x1552458831656c624419414691a1a64a32468ea263da2968d25a8396a265a8b989126b4c9ad726c1c9b0766c2dcc0bb3166cdc473712cdd3b3761cdd9b5033d41cf515bd48d35274d4d935681d5c076244d8d936702d9c4835021611065021a1123c66d5a2c33a21953330a9d4a0f6302d9d3059938f0ab57110cd8435aa94a066a1dcca073361 ++
      wordBlock 18 1 0x5481⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h14 : BetaIrreducible29Modes.m1006.check models[3]! input14=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input15 : Chunk := ⟨319,
      wordBlock 18 53 0x35159d8d8854f11610c64451a64a32368ee863da29686e5a33968d25a8c96b465d949b2166c8d9b34b302ecc59b374ecdd873762cdd9b5033d5b475749d823435620d68853911611068cc1a5323c6694b475633d59ce6acad856b615cd8a17668cd9a3435a914bd262849a87033a11635064ca8f0bb3361⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h15 : BetaIrreducible29Modes.m1006.check models[3]! input15=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input16 : Chunk := ⟨320,
      wordBlock 18 58 0xcc0a7302ad9c1434c91640e32f68eb263da2968ce5a8996b465af1976526c1a9b2366cad9b3373712d40cf511bd49d35631d5a2756d1d823760ad0d40835a21611058841940868448f21a3cd69aa1756330ce8858d1948ce5cd19a86b5303d846b6302d8c17668cd9a3464cd8f0aa5284cc2bb32860d6a852f11665232818f0bb5713⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h16 : BetaIrreducible29Modes.m1006.check models[3]! input16=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input17 : Chunk := ⟨321,
      wordBlock 18 59 0x330291610c69021a46a5a33968d25a8996b466c1d9b2b73166cda1b36a9cdc4b3716cdd3b3766d40cf5073d456f5274d4d935689d5b47608dd82b767120d10835021611064421940868448f19a3c869aa17563316344654c973466285cc2a7615cd8a176302d9d303366193363286948d26a1cccd9852f119328695c8ca0652819a8766acd⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h17 : BetaIrreducible29Modes.m1006.check models[3]! input17=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input18 : Chunk := ⟨336,
      wordBlock 18 54 0x36e8ce4cd39e4936764dd3937664f6a95993575916d5c5b5933166cc99b3689cdd9b5073d444f5244d49d35364d82b76364d9c08e41a39468ea8d3ae953c46d48c752f12ee89384659d3330a9d4c0f615cd8c17668dd9d30b429358c4ea1c5a06b33662d0a8b502358cce5024f0b958445a0716844cca075713⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h18 : BetaIrreducible29Modes.m1006.check models[3]! input18=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input19 : Chunk := ⟨337,
      wordBlock 18 60 0x392135243d49cf5363d82b3614cd8c68b62e2d8d8da1b368ccdb9436e90e485396b4e6ca3ae91595b5765166ca5a4096c2c5b1156c625b5933166cc99b3706d41cf515bd49d35364d823760add8d90e4ca39468ea8d4f1195643560d159945a533574b2d0b8b5063ac6b611ad85736285d8c0b668d4e1093c62ccc18b502358cd3c2e4f5995844 ++
      wordBlock 18 1 0x36264⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h19 : BetaIrreducible29Modes.m1006.check models[3]! input19=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input20 : Chunk := ⟨338,
      wordBlock 18 60 0x2d218d483563455d135758f50742d8b8b636350c4d481368c4db1336e90e48539234e4cd3aa30eba44d8d937495656d5d945b0756c455b197302ecda3b36aecdc473749cdd875113d456f5274d8077608dd82b4ea8d3ab35574b5665352f1d4c4756832d0b93d615a0756845d4c0cb4292d404d50135c473286d4a10ea1d4f0b958445a1133361 ++
      wordBlock 18 3 0x360655652d3cd6⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h20 : BetaIrreducible29Modes.m1006.check models[3]! input20=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input21 : Chunk := ⟨339,
      wordBlock 18 59 0x3307656644d481368c4dba439334eba44d8d939024f6a95791575915d945b0756d5ccc0bb3266cdc0b3762d4bd35689d823760add8d9367122d688e4ca39528ea8d4f11958d456651694cd48c752f12d418d7943ac6938464f585674c5a07730a9ccd8b611ad856b6285d8c0b668d2d0a4bba1358c53c624f58956315a10b674a3a8773361⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h21 : BetaIrreducible29Modes.m1006.check models[3]! input21=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input22 : Chunk := ⟨340,
      wordBlock 18 59 0xda895b6556da55b6b73066d422f51634f3595d93cc988b4812de88d481368ccdb0136c0ce51d396b536764dd2537614f6a959035644d599359b296c1a5b0b56c62cc99b3716cdd875113d456f66cad9c08b5a239328eb053ae953c46d5d2cbba24e1193d615a07730a9d4a0f611ad8c1538425a06b3306d5c44b5aa358ccd7933a8773361⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h22 : BetaIrreducible29Modes.m1006.check models[3]! input22=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input23 : Chunk := ⟨341,
      wordBlock 18 54 0xd8530b7923686cda3436e44e7924f6a9581b5765166ca5a5296c2c5b1116d4c5b5733166cc91b3266cdc473766d41cf5113d456f52f4d5a276244d8d90b5a239328e54a5635159945a53352f12ee893846cc2a7615c2d404b5a92ee84d50135e44ea1c4f589674ad5c47674a358cd3c2e4f1995844ccd875281⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h23 : BetaIrreducible29Modes.m1006.check models[3]! input23=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input24 : Chunk := ⟨342,
      wordBlock 18 59 0xb70236e90e7923aa3137614e0a93daa5664d5d945b0b56c445b5696d64cdd273762d40cf5113d49d35364d5d2760add8d9367022d688e41a3aa34eb05563515994d4bc4bba23540d3d6159d316845ccd8b5303d846b615cd8c17668cd9a34b5a92ee84d791394153d625a06b6284d9d28b42a2d408d6333a874eb1d558cd58445a1135713⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h24 : BetaIrreducible29Modes.m1006.check models[3]! input24=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input25 : Chunk := ⟨343,
      wordBlock 18 60 0x3522f535b4f3593d1639a335074d8230b4a92ed84d48136c4cdb1b36e90e48539234ea8c4d9d937495640d59135656d5d9459b2969025a4696c45cc99b36a9cdc473716cdd875113d49d360add9c0b671239328e51a3aa34eba54f119574b561d15994ccaa75311d5a2f5703d4c0f611ad9a34d7114e10b52842d408d713561116844cca073361⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h25 : BetaIrreducible29Modes.m1006.check models[3]! input25=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input26 : Chunk := ⟨344,
      wordBlock 18 60 0x56644b792350c4db0336e90e4cd39e48eba44dd853daa573515d645765166ca5b0756d4a5b5316d5acc0bb368ed444f511bd4bd3608dd82b763642d688e4ca39528ea8d55d2d58d456651694cccaa752f1d4c4756832d0b8bba235e513d6159d3330a9ccd8b5283d856b6285d9d30b4292d404bba135e453d62558c732863a8753c2e5a5733361 ++
      wordBlock 18 1 0x3508b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h26 : BetaIrreducible29Modes.m1006.check models[3]! input26=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input27 : Chunk := ⟨345,
      wordBlock 18 60 0xcc45b31622de44da3336e90e5ad4dd85382a4f6a95791573515d645765166425b0b56d4c5b5716d64cc99b3716cdd273762d444f52f4d4d935749d8d93670239068e4ca3ac14eba54f11958d45665352f12d418d5034e119681dccd8b5303d846b63052d6a4bba135e44e5054e1093c2a4f589674a5a10b3306d9d28b42a358ccea1d558cf5713⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h27 : BetaIrreducible29Modes.m1006.check models[3]! input27=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input28 : Chunk := ⟨346,
      wordBlock 18 60 0x368ccda34396b4e7924d9d937494dd853daa55d255993575916c2d5b5733166cc99b3711cdc4b3766d41cf5113d446f515bd49d35364d5a276244d8d93670239068e51a3ae953c46560d15874d4c44bba24e119674ccc2a7611ad85736302d8c17674c2d404d501394153c2a5610d681ad5c44b5022d6a8d6333a875563356111681c5a1133361 ++
      wordBlock 18 2 0x5b64b5273⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h28 : BetaIrreducible29Modes.m1006.check models[3]! input28=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input29 : Chunk := ⟨347,
      wordBlock 18 58 0x57644e48d39e48ea8c3ae91364655e4558335656d5d64576516d4c5b5696d62cc0bb3166cc91b3266cdd9b5073d456f5234d49d35364d5b475749d823760ad2d688e4ca39528ea8d3ae953c4655d2d58345635159945a53352f1d5d2cbba235e513846558d1674c5a117615ad9a34b5a92ee84d7913a8713d62d8a10d6334f0bb3361⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h29 : BetaIrreducible29Modes.m1006.check models[3]! input29=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

theorem span1006 : BetaIrreducible29Modes.m1006.Ranked models[3]! BetaPrefixes.p331 104 134 :=
  (((((ModeRow.Ranked.leaf (j:=104) (ids:=BetaPrefixes.p331) input0 (by decide +kernel) h0).append ((ModeRow.Ranked.leaf (j:=105) (ids:=BetaPrefixes.p331) input1 (by decide +kernel) h1).append (ModeRow.Ranked.leaf (j:=106) (ids:=BetaPrefixes.p331) input2 (by decide +kernel) h2))).append (((ModeRow.Ranked.leaf (j:=107) (ids:=BetaPrefixes.p331) input3 (by decide +kernel) h3).append (ModeRow.Ranked.leaf (j:=108) (ids:=BetaPrefixes.p331) input4 (by decide +kernel) h4)).append ((ModeRow.Ranked.leaf (j:=109) (ids:=BetaPrefixes.p331) input5 (by decide +kernel) h5).append (ModeRow.Ranked.leaf (j:=110) (ids:=BetaPrefixes.p331) input6 (by decide +kernel) h6)))).append ((((ModeRow.Ranked.leaf (j:=111) (ids:=BetaPrefixes.p331) input7 (by decide +kernel) h7).append (ModeRow.Ranked.leaf (j:=112) (ids:=BetaPrefixes.p331) input8 (by decide +kernel) h8)).append ((ModeRow.Ranked.leaf (j:=113) (ids:=BetaPrefixes.p331) input9 (by decide +kernel) h9).append (ModeRow.Ranked.leaf (j:=114) (ids:=BetaPrefixes.p331) input10 (by decide +kernel) h10))).append (((ModeRow.Ranked.leaf (j:=115) (ids:=BetaPrefixes.p331) input11 (by decide +kernel) h11).append (ModeRow.Ranked.leaf (j:=116) (ids:=BetaPrefixes.p331) input12 (by decide +kernel) h12)).append ((ModeRow.Ranked.leaf (j:=117) (ids:=BetaPrefixes.p331) input13 (by decide +kernel) h13).append (ModeRow.Ranked.leaf (j:=118) (ids:=BetaPrefixes.p331) input14 (by decide +kernel) h14))))).append ((((ModeRow.Ranked.leaf (j:=119) (ids:=BetaPrefixes.p331) input15 (by decide +kernel) h15).append ((ModeRow.Ranked.leaf (j:=120) (ids:=BetaPrefixes.p331) input16 (by decide +kernel) h16).append (ModeRow.Ranked.leaf (j:=121) (ids:=BetaPrefixes.p331) input17 (by decide +kernel) h17))).append (((ModeRow.Ranked.leaf (j:=122) (ids:=BetaPrefixes.p331) input18 (by decide +kernel) h18).append (ModeRow.Ranked.leaf (j:=123) (ids:=BetaPrefixes.p331) input19 (by decide +kernel) h19)).append ((ModeRow.Ranked.leaf (j:=124) (ids:=BetaPrefixes.p331) input20 (by decide +kernel) h20).append (ModeRow.Ranked.leaf (j:=125) (ids:=BetaPrefixes.p331) input21 (by decide +kernel) h21)))).append ((((ModeRow.Ranked.leaf (j:=126) (ids:=BetaPrefixes.p331) input22 (by decide +kernel) h22).append (ModeRow.Ranked.leaf (j:=127) (ids:=BetaPrefixes.p331) input23 (by decide +kernel) h23)).append ((ModeRow.Ranked.leaf (j:=128) (ids:=BetaPrefixes.p331) input24 (by decide +kernel) h24).append (ModeRow.Ranked.leaf (j:=129) (ids:=BetaPrefixes.p331) input25 (by decide +kernel) h25))).append (((ModeRow.Ranked.leaf (j:=130) (ids:=BetaPrefixes.p331) input26 (by decide +kernel) h26).append (ModeRow.Ranked.leaf (j:=131) (ids:=BetaPrefixes.p331) input27 (by decide +kernel) h27)).append ((ModeRow.Ranked.leaf (j:=132) (ids:=BetaPrefixes.p331) input28 (by decide +kernel) h28).append (ModeRow.Ranked.leaf (j:=133) (ids:=BetaPrefixes.p331) input29 (by decide +kernel) h29))))))


end Seven.GateBits.BetaIrreducible29Rows24
