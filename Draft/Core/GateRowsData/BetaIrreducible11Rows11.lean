module

public import Draft.Core.GateRowsData.Suffix21212
public import Draft.Core.GateRowsData.Suffix32111
public import Draft.Core.GateRankedSpan
public import Draft.Core.GateRowsData.BetaIrreducible11Modes
public import Draft.Core.GateRowsData.BetaPrefixLists

@[expose] public section

/-! # Scalar-representative centre-word blocks -/

namespace Seven.GateBits.BetaIrreducible11Rows11

def input0 : Chunk := ⟨22,
      wordBlock 18 60 0xccc8333a2cce935792d5e5032660cb9834a90d30434e90e4083982149d0534414dd054811530459131650c595318d10638419234658d1a468699a8c89a32468cb1a32e68ea863ae18ed863ce28f3aa52749ad333246d40cf5133d45cf5244d5ac756d1d5d475771d82776244d9b2b670a1481868038cc8357b41604c640d9a933619d1600e3d22 ++
      wordBlock 18 29 0x23cad94bda5cd19a86f30add4a03611bd8a17668d9755263449ae326b9ccc1bb3226ccb18342d148da520694c0253039744e620598c026ada9ac6f3169cc6ab31ad⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h0 : BetaIrreducible11Modes.m1560.check models[3]! input0=true := by
  apply ModeRow.check_shared (columns := Suffix21212.fits)
  all_goals decide +kernel

def input1 : Chunk := ⟨24,
      wordBlock 18 60 0x359d938064e2013cad4f5a5588059931668959a3568035a2033169ccc833322cce8b57942d204b4a92ed84d6f139034e48539234e58539634e6ca39c28eb5c3ae3139024f6a956d155bc557715644d5953571515d5457651691acc0bb3246cc99b5033d45cf5274d4d13609dd891366cad9c28e44856240b56935a44ea5c5a36b3206d4e13619d ++
      wordBlock 18 30 0xd4cc0b42e3540ceb1b4f0b556365a075695bd856f62852d304b4e92eb8538c24f3893cea59c29699acc1bb30eecc89b32c6ccb98b4052d118ba662ec88d40335100d674⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h1 : BetaIrreducible11Modes.m1560.check models[3]! input1=true := by
  apply ModeRow.check_shared (columns := Suffix21212.fits)
  all_goals decide +kernel

def input2 : Chunk := ⟨0,
      wordBlock 18 60 0x304cd106e49835417351dc548135254d4c135354e10ee8489a12c684b9a1ae6873aa209d882c622e6246b0979526c6c9ba42a86cab1b2ae90c033306a8c42e459d9195b4856526764b58d4233518d9467651d25495b84bda1cad8734a20358b2b640f2932b4a405306c9116c8481a420325858ca0b32c2d16164595a2c258b2949a1e29ed54d6b ++
      wordBlock 18 16 0x244a9205c902c49912276a922644ad7244899132646f126898a19d29034a58d29e34ab9c⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h2 : BetaIrreducible11Modes.m2532.check models[3]! input2=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input3 : Chunk := ⟨1,
      wordBlock 18 60 0x89a20a40d29634a7082ae71417350dcd4c508489a12e6240b8979226440a918316b5102e4718126364b591423388a0222f68b0b64c2d932b4a4052ac8d2648505ae2ade93240952826e70a73031420c52831c28c73031e28ca0b458591850461591858461791c54471a14c688889622b590ac0971026879181e872a22235908ce4ca8475b14648 ++
      wordBlock 18 2 0x48d92248d⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h3 : BetaIrreducible11Modes.m2532.check models[3]! input3=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input4 : Chunk := ⟨3,
      wordBlock 18 60 0x93244a70829e35106e4983547715214212a084b9a209d25e48991028074a5ad2a460aba431c40cb1a480752260499d92c644b591463551d25484084a02142e88076223690a024a8992b264ca99334894062901526488437a120692b68a73031cc8cb0a32e29161646141185888a8222b0933a8942e25e51181e498d52d61519c242f2475b22ad9 ++
      wordBlock 18 7 0x141713244240ad903c644ad913249b22⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h4 : BetaIrreducible11Modes.m2532.check models[3]! input4=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input5 : Chunk := ⟨7,
      wordBlock 18 54 0x29034a58d5204d49538489a12e625e4926364b591463684bda1a1b88bda2c2d92b264c2d26c80a405499214803888164c90254a096163102cc52b31c20c73031e28cb08460591850461591858461791c684a162222588ad62a988aa8242b0256b0ab18310ad181e499c12959519c21ca82ac80c7b2475b22ad9⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h5 : BetaIrreducible11Modes.m2532.check models[3]! input5=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input6 : Chunk := ⟨8,
      wordBlock 18 60 0x499324c9128674a50829e35260d51dc5481352141495386a80971225e48991028074a5ad2ae90c5ad440b926764a06d463652101495b850ba14a88734a201d910ae448892b24940626c8210de254a0961626e70c40b3142cc52b32c291656461411858471511c6c47551285886a622aa08b2862ce1250b8979426c60ab18310ad26354a564c7b2 ++
      wordBlock 18 2 0x3244e4cd1⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h6 : BetaIrreducible11Modes.m2532.check models[3]! input6=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input7 : Chunk := ⟨10,
      wordBlock 18 60 0x5304d4d53843ba122684b9a1aa0882d64c13240b891ac264409ba42a074aba4300cd102e4656d20354b0b52d63508cd4840840ba12f6852a21c2b8734a201d888ce2a888ab262cad90bda448892b264cad933489b20286d4c1b23100d116c8481a4203254a0c5083142cc52b3282d18504616128588b2964cea26878ab184a07529592ac821ade ++
      wordBlock 18 8 0x276492264489d8a19d29420c133441b94850⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h7 : BetaIrreducible11Modes.m2532.check models[3]! input7=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input8 : Chunk := ⟨14,
      wordBlock 18 60 0x4983547715204d49535282d4c135354daca5702c6a05cb0ccd181d499d92d63500cd42335256d91aa666499a6666e91a8856a999aba4702a69446a734a9d12a744ea074a81daa11ba9326c0f1b1326c4ceb33491d6b4a0154803b11391616459592c25646719a5c66979a09d682d5a89d6a676905ca51ba94eeb03aac12bb04cac0f2535adc1b2 ++
      wordBlock 18 10 0xb1b4512264689923644a9912b6469235c489a8991aa4c⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h8 : BetaIrreducible11Modes.m2532.check models[3]! input8=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input9 : Chunk := ⟨15,
      wordBlock 18 60 0xb0c0d417350dcda2a56ae71c2b0a817aa508498d9281e4b0b52d64508cd4b4b530b594a8656b19ba46a999aba46b695c488a5c42a076a83daa500b1b2ac6f2b34412648505ada3b570ec9c448722429d20458591850461591c504a1612c25641b99a5c66e71a8586a26290eea51a29528b04aec133b11a2c508b14a1181e4b181467066242c448 ++
      wordBlock 18 2 0x468992b5c⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h9 : BetaIrreducible11Modes.m2532.check models[3]! input9=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input10 : Chunk := ⟨16,
      wordBlock 18 58 0x49835481366a81c2b0499d92d645256d4c2d652a19a60709c2a076a89c2a4c9b03c6c270b133acd1052921c1b572242a448458591656461411d5449dc52c25531a1905e66a61a19d6a161a8986aa65aaa06aa86905ea43ba946ca51ba94eea54a29c54a71a2c50bb14aecd28498d529594b181aa6072a229d107292290dea8366ad20⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h10 : BetaIrreducible11Modes.m2532.check models[3]! input10=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input11 : Chunk := ⟨17,
      wordBlock 18 60 0x70ac1c850b0cc2c730b33a52c644b591463551d2548406ae91c0ad706b5c27072201c99272a269710a744ac0f1b0bcac670b1b291806499214d69706d6a320b1921161645959175446059185049dc52858641b9985666161989866e71a09d682c5a19d6a161a8986aa65aaa1a43ba946ea53baace1b33aacd2a4607926704b5851d6c51922a0d9 ++
      wordBlock 18 7 0x192a066e8ac6d2b2442ccd149835a2a0⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h11 : BetaIrreducible11Modes.m2532.check models[3]! input11=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input12 : Chunk := ⟨18,
      wordBlock 18 59 0x11a60a5bd94c136b295c2b0a9422c4e9458d9263652d2d91aa652a19a60a5b5a9710a744a9d13a9326a670b1326c6cab334acd13475ad26485200dc8904585916564617928584b095985666179a0b568675a8586a265a99d6aa61aaa06aa869468a54a2c133b142ec528b34ad181e499c1281d519c1aa60706a9ca8866241c1b272922c448⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h12 : BetaIrreducible11Modes.m2532.check models[3]! input12=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input13 : Chunk := ⟨19,
      wordBlock 18 60 0xb0ccd2b594b591423352d2d94a8662019a66681d9a8816a999aba4701d9c4a8a734a9d12a81d2a0f6a9326a500aa462ac64b1326c6f24b5a5480352921aa4872242a44845d511850471511d5449dc52858641b99850669799b9c6a161a8986a265aa986aa81aaa172e2a905ea41ba90eea54a2c12bb04cec468b14a2ccea72a21ca48a437ac448 ++
      wordBlock 18 8 0x4a8792b5c66e8a971249dd1477166a81cb9a⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h13 : BetaIrreducible11Modes.m2532.check models[3]! input13=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input14 : Chunk := ⟨20,
      wordBlock 18 60 0x5314290eaa94211c604b591427051d25481b646a994a8656b199926a991c27071221c99272a26911ba54029cd2a846ea270a9bc6c270b1402c6cab334acd134a0154803662559c90a4369165445d511c50471b127714b0959a5c68275a0b568675a89d6a675aa996aa869468a54a2c12bb04cac468b1422ccea4a0752c60475b14d6b686d5c1b2 ++
      wordBlock 18 6 0x66e8a9712b334541735204d4c13⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h14 : BetaIrreducible11Modes.m2532.check models[3]! input14=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input15 : Chunk := ⟨21,
      wordBlock 18 60 0x4b0b52d64518d9481b52d2d4c2d652a195ac68e95c2707264a96d6a5c429c64a9326a500a99c2c2f2b1326c670b1b2ac6f2b344126485200da3b570ec9c890a7482a448aa3651616460591856471411c68475512c2566159a8586a261a8996aa61aaa06aa869468a51b29528b1422c52bb34a1181e499c146706a981ca88475b1464872922ad20 ++
      wordBlock 18 8 0x64e89481370ac2c4e9b1cc2c732498d92676⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h15 : BetaIrreducible11Modes.m2532.check models[3]! input15=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input16 : Chunk := ⟨22,
      wordBlock 18 59 0x19ba2a5c49260d51dc5481366a81c0b14b5914b4b652a19a606ae91c1ada744aac64b03c6c6cab1bcacd125200d4a48535a5c1b572242a448458591656461411d5449dc52858641b99a58669719a9866e71a19d6a261aa586aa65aaa06aa85cb8aa417a906ea43ba9528b11a2c508b14a2cceab34a926354b585aa60a83c5ca48a437ac448⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h16 : BetaIrreducible11Modes.m2532.check models[3]! input16=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input17 : Chunk := ⟨23,
      wordBlock 18 60 0x5304d4d5368a81c2b0a43aa912aa73aa9d2aa9cc116364b5914749646a9ca89a5b5a9710a734a9d12a9bc6ac64b19c2cd134601926484a015480372242a320b1921165645d511850461791c54471b127714a1612c2566159989866971a09d682d5a19d6a275a99d6aa85cb8aa71b2c0eab04aac12bb04cd281d519c14c2b475b1464866241c1b2 ++
      wordBlock 18 5 0x112666499a9266a5bd94173⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h17 : BetaIrreducible11Modes.m2532.check models[3]! input17=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input18 : Chunk := ⟨24,
      wordBlock 18 59 0x11a264ad9292f6521414c1366a81aca5a9422c3334606d2a60508cd4b4b646a994a8666499a6666e929cd2a744a9d13a83daa4c9a9402c4c9b33491d6b5200d4a4872242a0de4614128584b0959850669799b9c682d5a19d6a161a99d6aa61aa996aa81aaa1a41b290eea51a29528b04cec4684a075aa6072a214d6b706c9ca48a437ac448⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h18 : BetaIrreducible11Modes.m2532.check models[3]! input18=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input19 : Chunk := ⟨25,
      wordBlock 18 60 0x68671a2a56a971ab9c72e6aa05ca94211a1e4ad652d64508cd427051d254b4b530b594a8656b1aa666ae91ada5709c1c4a872a269cd2a81daa0f6a89c2a500b09c2c500b1b2ac6f2b34414d6968ed5c4487293a9d20a8379165445d511c50475512c25641b99a5c6aa65aaa172e2a90eea51a29528b04aec133b11a2c508b14a2ccea4b1829d10 ++
      wordBlock 18 10 0x64a812b5c66e89a48da5c4accd170ed5417351dc54c50⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h19 : BetaIrreducible11Modes.m2532.check models[3]! input19=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input20 : Chunk := ⟨26,
      wordBlock 18 60 0x70ac2a508b31412d634b591427051d25481b5256d91aa652a1999268981c27071221c992a511a9d13a81daa270a9326a500b03c6c4ceb344d28055200d9895711229d20a91211616459591c50471b11d5449dc52c2564179906e68275a19d6a275a99da417a90eea51b2946ea53ba9528a7152c12bb04cacd2a498d5281dab182c0f2706cac448 ++
      wordBlock 18 3 0x192a05204d4c13⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h20 : BetaIrreducible11Modes.m2532.check models[3]! input20=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input21 : Chunk := ⟨27,
      wordBlock 18 60 0xa4c81260d68a81c2b072142a05eb0ccec4e9b1c292260518d54749521019a6666e91aa646a999aba4702b5c1ad709c1c992a446e9446a5c42a076a8982a4c9b03c6c4ceb19c2c6f2460192648706d5c890a8c811616459411656641b9989866e71a09d68675a8586a262906ca43ba946ea53bac12bb04cd181e498d52670519219890686d6a0d9 ++
      wordBlock 18 4 0x4689992a04ad91a48d⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h21 : BetaIrreducible11Modes.m2532.check models[3]! input21=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input22 : Chunk := ⟨42,
      wordBlock 18 60 0xa899224050963449538689a1ae6882762a269304e9656a74aaa05cb0ccc15ad06648199508d8c236408e9025491132444ce126484b4b872b61cd2880762035888ce22f68b2b640f2908da42f6a744a9d13a81d2a076a846ec0f1b1326ccd2b344c1ade08ed0256909ed448da883664203053b8299d10dce4a0ba41ba90eea51bac12bb04ce1ade ++
      wordBlock 18 13 0x2b4c11b46c6d109e36260d0ad702b64840b610ad8923640ad91a2646f1⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h22 : BetaIrreducible11Modes.m2532.check models[3]! input22=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input23 : Chunk := ⟨43,
      wordBlock 18 58 0x95302b5c89236268809636a858b3140199212d2e102e8a86e468892b3a9710a83daa670aa462c6cab344028de888162ade9080e4c90a7482a0dea912043738889622a58b0962ca090ac24a0ba43ba9468a51b29528a71429c68a71b2c12bb04cec5080635823a510bca1ca8908ce4ca8a7440156c0637823b586b7a1c90ab482c448⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h23 : BetaIrreducible11Modes.m2532.check models[3]! input23=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input24 : Chunk := ⟨44,
      wordBlock 18 60 0xa595aa858b314044c91133a102e85b5a201d908d64a1b92b264c2da5402a270aa462c076b03c6c270b133acd1004ed043b58437a2205a7482a44886a6222258aa622a998aa822aa18b0962ca090ac24a0ba417a90eea51b2946ea54a29c50a71529c68a71b29d28b11a2c50bb14a2cc68b34a023a51152e1ca8a7442a0f1ab180156c08ed4456b ++
      wordBlock 18 6 0x953048d18923646f1096361aa0⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h24 : BetaIrreducible11Modes.m2532.check models[3]! input24=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input25 : Chunk := ⟨45,
      wordBlock 18 60 0xb33464c91a9920258509634498284a82209da615a9d2ab0cc2c70ab1cc2c732b33a415ad06d702b61113244549116b4499212b2a102e84a02201d888da428091a224ca9a5c429918a734a9d12a81daa670aa462ac64b01dac0f1b1b2acd12075b027b58437a1690b192222a08aa662ae1a41ba90eea51ba9c6cb34a818d610bc818de8ab6690de ++
      wordBlock 18 13 0x278d89836c4c10ad702b640ae90474989236268d902b6463591bc6c910⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h25 : BetaIrreducible11Modes.m2532.check models[3]! input25=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input26 : Chunk := ⟨46,
      wordBlock 18 60 0x8489a1aa0873aa46b09304e9856a73aa9d2aa74aea85804bd8195b06648199508bd825491132446ca870ae1cad8807620358b0b6403391b2a4a1b92b269440a64429918a744a9d13a9326a918b344c156b85a4298dea8c82a448aa366ad230a6761a9888ac22a988aa822c2590ac24a0ba51a2c0ea06358454b90bca4a880637828d910ec8456b ++
      wordBlock 18 7 0x2c850123462488aa402c9030a6144953⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h26 : BetaIrreducible11Modes.m2532.check models[3]! input26=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input27 : Chunk := ⟨47,
      wordBlock 18 60 0xb240e4c911254e122684b9a1aa0873aa9850a74aaa05cb0ccc236408e902b61113244aca840ba12f68734a223689bc62a1b8aa222ca991bca4ac99334a9d12a81d2a076a83daa500aa462ac64b3448156b06b7823b411eca12069080ea448aa364437386a622a998aa822ae18b2864a0ba417a906ea43ba9528b04aec133b11a2423392a20456b ++
      wordBlock 18 6 0xad32c8500ad702b640ae922488⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h27 : BetaIrreducible11Modes.m2532.check models[3]! input27=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input28 : Chunk := ⟨48,
      wordBlock 18 60 0x84a821ceab314018d206648199506d7026f11264a201d900ce448891bca4a89a446e9444a734a9d13a89c2a500a9bc6c270b334acd1304ed02ad910ed64c90a436a9d20a9120299d8889622a588ac22a998aa862c258b29642b0a51a29528a71529c68a71b2c12bb04cec468b1422c528b31a015ac872a2223592b2a4c2ba7442ac6008ed61c90 ++
      wordBlock 18 11 0x274c066082544095302b5c11d244ac912d26248db3344258d⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h28 : BetaIrreducible11Modes.m2532.check models[3]! input28=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input29 : Chunk := ⟨49,
      wordBlock 18 56 0x953048d1892361226aa162c730b31401992113261a1b91b2a4a1b92b264c2da5c4298d6a89c2a918b19c2cd10a637a9d20a9122a8d9888962a988aa662aa08aa862c2590ac24a0ba51a29528a71429c68a71b2c468b142ec528b31a015ac0635823a510bc8454b872a22235a7442ac600637823b50a36443b2115ae1c90⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h29 : BetaIrreducible11Modes.m2532.check models[3]! input29=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

theorem span1560 : BetaIrreducible11Modes.m1560.Ranked models[3]! BetaPrefixes.p33 10 12 :=
  ((ModeRow.Ranked.leaf (j:=10) (ids:=BetaPrefixes.p33) input0 (by decide +kernel) h0).append (ModeRow.Ranked.leaf (j:=11) (ids:=BetaPrefixes.p33) input1 (by decide +kernel) h1))

theorem span2532 : BetaIrreducible11Modes.m2532.Ranked models[3]! BetaPrefixes.p331 0 28 :=
  (((((ModeRow.Ranked.leaf (j:=0) (ids:=BetaPrefixes.p331) input2 (by decide +kernel) h2).append ((ModeRow.Ranked.leaf (j:=1) (ids:=BetaPrefixes.p331) input3 (by decide +kernel) h3).append (ModeRow.Ranked.leaf (j:=2) (ids:=BetaPrefixes.p331) input4 (by decide +kernel) h4))).append (((ModeRow.Ranked.leaf (j:=3) (ids:=BetaPrefixes.p331) input5 (by decide +kernel) h5).append (ModeRow.Ranked.leaf (j:=4) (ids:=BetaPrefixes.p331) input6 (by decide +kernel) h6)).append ((ModeRow.Ranked.leaf (j:=5) (ids:=BetaPrefixes.p331) input7 (by decide +kernel) h7).append (ModeRow.Ranked.leaf (j:=6) (ids:=BetaPrefixes.p331) input8 (by decide +kernel) h8)))).append (((ModeRow.Ranked.leaf (j:=7) (ids:=BetaPrefixes.p331) input9 (by decide +kernel) h9).append ((ModeRow.Ranked.leaf (j:=8) (ids:=BetaPrefixes.p331) input10 (by decide +kernel) h10).append (ModeRow.Ranked.leaf (j:=9) (ids:=BetaPrefixes.p331) input11 (by decide +kernel) h11))).append (((ModeRow.Ranked.leaf (j:=10) (ids:=BetaPrefixes.p331) input12 (by decide +kernel) h12).append (ModeRow.Ranked.leaf (j:=11) (ids:=BetaPrefixes.p331) input13 (by decide +kernel) h13)).append ((ModeRow.Ranked.leaf (j:=12) (ids:=BetaPrefixes.p331) input14 (by decide +kernel) h14).append (ModeRow.Ranked.leaf (j:=13) (ids:=BetaPrefixes.p331) input15 (by decide +kernel) h15))))).append ((((ModeRow.Ranked.leaf (j:=14) (ids:=BetaPrefixes.p331) input16 (by decide +kernel) h16).append ((ModeRow.Ranked.leaf (j:=15) (ids:=BetaPrefixes.p331) input17 (by decide +kernel) h17).append (ModeRow.Ranked.leaf (j:=16) (ids:=BetaPrefixes.p331) input18 (by decide +kernel) h18))).append (((ModeRow.Ranked.leaf (j:=17) (ids:=BetaPrefixes.p331) input19 (by decide +kernel) h19).append (ModeRow.Ranked.leaf (j:=18) (ids:=BetaPrefixes.p331) input20 (by decide +kernel) h20)).append ((ModeRow.Ranked.leaf (j:=19) (ids:=BetaPrefixes.p331) input21 (by decide +kernel) h21).append (ModeRow.Ranked.leaf (j:=20) (ids:=BetaPrefixes.p331) input22 (by decide +kernel) h22)))).append (((ModeRow.Ranked.leaf (j:=21) (ids:=BetaPrefixes.p331) input23 (by decide +kernel) h23).append ((ModeRow.Ranked.leaf (j:=22) (ids:=BetaPrefixes.p331) input24 (by decide +kernel) h24).append (ModeRow.Ranked.leaf (j:=23) (ids:=BetaPrefixes.p331) input25 (by decide +kernel) h25))).append (((ModeRow.Ranked.leaf (j:=24) (ids:=BetaPrefixes.p331) input26 (by decide +kernel) h26).append (ModeRow.Ranked.leaf (j:=25) (ids:=BetaPrefixes.p331) input27 (by decide +kernel) h27)).append ((ModeRow.Ranked.leaf (j:=26) (ids:=BetaPrefixes.p331) input28 (by decide +kernel) h28).append (ModeRow.Ranked.leaf (j:=27) (ids:=BetaPrefixes.p331) input29 (by decide +kernel) h29))))))


end Seven.GateBits.BetaIrreducible11Rows11
