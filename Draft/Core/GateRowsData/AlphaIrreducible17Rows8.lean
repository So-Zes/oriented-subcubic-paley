module

public import Draft.Core.GateRowsData.Suffix21112
public import Draft.Core.GateRowsData.Suffix31112
public import Draft.Core.GateRankedSpan
public import Draft.Core.GateRowsData.AlphaIrreducible17Modes
public import Draft.Core.GateRowsData.AlphaPrefixLists

@[expose] public section

/-! # Scalar-representative centre-word blocks -/

namespace Seven.GateBits.AlphaIrreducible17Rows8

def input0 : Chunk := ⟨22,
      wordBlock 15 60 0x448910d6222c4a82b4056a0bcb17a2343868d0d8e29485320b4556b2ad95843d08b2130428486c1287251a4c1a991848789d62428486a94164194888203c40d48d59d153b2a80ad01aa2345699007a015c035891058c8dd1a6325034b0b211a4a8c985932b091a1306274091152a4481a ++
      wordBlock 15 6 0x10d1a796906125608d1a15d⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h0 : AlphaIrreducible17Modes.m1811.check models[1]! input0=true := by
  apply ModeRow.check_shared (columns := Suffix21112.fits)
  all_goals decide +kernel

def input1 : Chunk := ⟨23,
      wordBlock 15 60 0x28325214ad016292c626d8d318a94852b0b4556a62d655b2b08b21304a3496c73216646121e27204eb121aa4754a0a95652b048189057210c80f102b206a6640e8a9dac403c80ad01aa07542bc88d112323605699007a015c42989105414d0ca74e585908d250cca8c985848d09d02429 ++
      wordBlock 15 9 0x1888829c58b894248303056a90e0af4445⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h1 : AlphaIrreducible17Modes.m1811.check models[1]! input1=true := by
  apply ModeRow.check_shared (columns := Suffix21112.fits)
  all_goals decide +kernel

def input2 : Chunk := ⟨24,
      wordBlock 15 60 0x2b4058a4bd11a8c369898a532329105320b0a9622ad5a843d08c2123428496b3306a615121e24604c789c824354a9a9566419488292b5264080f1035223c6068c881da2406a81d50af22465432ad3200f4035885312a631914292c645c44d0ca6324e9ca0696b14a1999584e81214c81a ++
      wordBlock 15 9 0x4266272d20c1183402e886b11163a71419⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h2 : AlphaIrreducible17Modes.m1811.check models[1]! input2=true := by
  apply ModeRow.check_shared (columns := Suffix21112.fits)
  all_goals decide +kernel

def input3 : Chunk := ⟨25,
      wordBlock 15 60 0x28325214ad017962f446c0d314a74a4ec4a4414c82c2a5a2b087a1304a6395172d665b1cc1a985532166b1121e24604e41220a5054ab29582415c8329087256880f102b223c6068c819d153b448079015a2605432ad6600f402b815718c8a1496323432a0696b14a19260c4e81214c81a ++
      wordBlock 15 11 0x8e42220c460272d20c0819911544e08c1a019c68a⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h3 : AlphaIrreducible17Modes.m1811.check models[1]! input3=true := by
  apply ModeRow.check_shared (columns := Suffix21112.fits)
  all_goals decide +kernel

def input4 : Chunk := ⟨26,
      wordBlock 15 60 0x303066aceca230689031520a0c96292c625e59314a6714e949d89481a9485ab4b6b210f422c84c10a121b04a3494c72d8e6464d62274c4eb1220a5599031210e441101e223c46acc819dac403c80ad11a2a1954c6ad3200f402b885250a4d0c9b195858b58a11a4a19985848d1214a548 ++
      wordBlock 15 6 0xc4144412831356a41811a3⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h4 : AlphaIrreducible17Modes.m1811.check models[1]! input4=true := by
  apply ModeRow.check_shared (columns := Suffix21112.fits)
  all_goals decide +kernel

def input5 : Chunk := ⟨27,
      wordBlock 15 60 0x42ba891150e401d885110d6222948529105680d0e1a8c36229d29481a9485320b19568aad4c5ab4b65611642608509287251a4a8396b32d8e6b1131026c04eb121424354a0a956640c495a932040d4c8199903858745501aa2345698ad8e01ac4882e22a56a11a4c2c24684e81222a548 ++
      wordBlock 15 15 0x12910c55a115432a5a28b54a76152970912414483021564654c41a01d⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h5 : AlphaIrreducible17Modes.m1811.check models[1]! input5=true := by
  apply ModeRow.check_shared (columns := Suffix21112.fits)
  all_goals decide +kernel

def input6 : Chunk := ⟨49,
      wordBlock 15 60 0x74e8ee4686750f3a8eb56a6e665d05ba35857717a631ecd0d9aa73b136466ce2daa5bd4da74b5e96c0ed8e6c85d955b5699233274650cd115a42b4a97b2b491a93a5306ad9d610ec81d91ac90b92a7282e883d207a46b5b1b0756156e10dd31d11eaa0b7457055e286cd1cde46d666d62 ++
      wordBlock 15 4 0x635ce2adcad3a43⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h6 : AlphaIrreducible17Modes.m1811.check models[1]! input6=true := by
  apply ModeRow.check_shared (columns := Suffix21112.fits)
  all_goals decide +kernel

def input7 : Chunk := ⟨50,
      wordBlock 15 60 0xd291ad71831b1ae70e4e209d3a3b4ca0c743cee665cd4ba0b768b047615dc5598bd334367166f2cde8ad21daf4b6076c736466d6564e8ca199d034856910f2b1ed15260a5e94c1ab675843b22192172446505d207a4435463a63a23d5416e315d15c50d8c1b3473672b4c76b336566d15 ++
      wordBlock 15 17 0x35657abbabcf469eaf4cd059b59bd75af3dabace41aa435a0a74161cac8c6882⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h7 : AlphaIrreducible17Modes.m1811.check models[1]! input7=true := by
  apply ModeRow.check_shared (columns := Suffix21112.fits)
  all_goals decide +kernel

def input8 : Chunk := ⟨52,
      wordBlock 15 60 0xd104c6b9c2138727104ed31dacbba1a8eb5466e665d1abb2b768b04762f4c6099aa7368e6f2ce94d919b4337a2b4c369d2d68daf4d90bb4536a66d5a64c0c9d19433445690ad221ecad260a4e94bd2b795711b2359217244691ad2b4c1d5cc85075ce22d9c9b473791b5996c676566d62 ++
      wordBlock 15 9 0x5390d1e54657046ecd467214c129d06501⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h8 : AlphaIrreducible17Modes.m1811.check models[1]! input8=true := by
  apply ModeRow.check_shared (columns := Suffix21112.fits)
  all_goals decide +kernel

def input9 : Chunk := ⟨56,
      wordBlock 15 60 0x6346e2adcad3a8b7698ed66815d0aba22b44768d5d4f5ab537332e82dd1abb4576b308ee2f4c6cd98cb34566d1cde59d89b19374e6f44dea6d68daf4b6076e8f642ecaad9abb4176ad34856b52f68a97a56ceb207646b242e505d107a469855b88377477457055e15ece9cde4768aed62 ++
      wordBlock 15 23 0xcd79aa6b5a5a5ad4e9b27adcaacec2da09b555a8bb627b229a46d913c91b9567455e913d516c0d58af3195⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h9 : AlphaIrreducible17Modes.m1811.check models[1]! input9=true := by
  apply ModeRow.check_shared (columns := Suffix21112.fits)
  all_goals decide +kernel

def input10 : Chunk := ⟨57,
      wordBlock 15 60 0x7b294c1298858f2b23192a3468694862bce069c4138887326ed3280f50f3a23b46aee665cd4bb59823b0b1e2acc6218d7b31966f26c64dd3ad465af4b6396e8f642ec8cda0bb59594334856910f6b297a56ceade564432446910d699ad8d8d5bba3a99154171b0668e6d1d6b336566d15 ++
      wordBlock 15 13 0x33186acacc41ab03d65a630e561dae631c6d54ceb1a543548⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h10 : AlphaIrreducible17Modes.m1811.check models[1]! input10=true := by
  apply ModeRow.check_shared (columns := Suffix21112.fits)
  all_goals decide +kernel

def input11 : Chunk := ⟨58,
      wordBlock 15 60 0xd291ad858cab1ae7110e2add41bb4c76b2ee45dd0d0cea1ab4456a7ad5a9ba0b84770a76304c6218d7b354e6d16d52dd39bd4da19b5196b2ed8e6c85d9abb5336b2b4856952d6a5e563d95ad9d5b46c685910c91192a7282e883d220c2adc41d0f5aa0b7357055e15ece9cde476566d15 ++
      wordBlock 15 21 0x331066bcd581ad2d31ca74ce562e825d1cc5518c731ae36816f4d6e859563548a621620ec8c68d0⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h11 : AlphaIrreducible17Modes.m1811.check models[1]! input11=true := by
  apply ModeRow.check_shared (columns := Suffix21112.fits)
  all_goals decide +kernel

def input12 : Chunk := ⟨59,
      wordBlock 15 60 0xd204c5798d738827110e569da63b597722ee8680f50cea1ab52a6a7ad501aa3372b2e8a5d1ac11d83d71af6366cc659aa7368e6f2cec4d8c9b4337116e9cdea6d88ec8cd9abb45368d6d4cdab4ca19a4435a9ad9d5c46c68591ac91192a748d6b4c751953230af668e6d1cde46d8cecac ++
      wordBlock 15 19 0xe0c1954335e6a9ad6969d35d04bb4b8c51bb15b04b628cab1a40bd62a5a14c132ace8d0⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h12 : AlphaIrreducible17Modes.m1811.check models[1]! input12=true := by
  apply ModeRow.check_shared (columns := Suffix21112.fits)
  all_goals decide +kernel

def input13 : Chunk := ⟨60,
      wordBlock 15 60 0xd1a1a44f581b1a37110e2adcad3a8ba19d445688ed1aba9eb7416e8d5da2c03d823b07ae632cd0d9aa7368e6f26c64da19b54b7a2b4336b2ed68db03b747b2ab66aed05da34d221a54bd957b455b3ab68d8d0b207646b242e4a9ca0ba20f48d695ad6c6c6addd1d505c50d9a39b476d15 ++
      wordBlock 15 24 0x6abb4aa311732a86a9ad695ead52d6c832c575da5d419a9e376ab10f6230c5e198a5ba537aa7b554b429785913⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h13 : AlphaIrreducible17Modes.m1811.check models[1]! input13=true := by
  apply ModeRow.check_shared (columns := Suffix21112.fits)
  all_goals decide +kernel

def input14 : Chunk := ⟨61,
      wordBlock 15 60 0xd1a1a4098af31a37156e569cd5ba837632ed31dacd0cea1e746aea14d501b9597332e8a5dacc5598bd3182635ec6cd9a2b354b68a6e9cde5ad465ad1b5e96c46dd1ec8cdab4d221a54bdaca5e95c46c686488c953a20f48d6b19d6b2c2ad8d5b88377475323055e15ece236b336566d62 ++
      wordBlock 15 17 0x35616550cd79aacbd5aba058c53314b762d915b4099d63d627b294b4298256f1⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h14 : AlphaIrreducible17Modes.m1811.check models[1]! input14=true := by
  apply ModeRow.check_shared (columns := Suffix21112.fits)
  all_goals decide +kernel

def input15 : Chunk := ⟨62,
      wordBlock 15 60 0xd157ac458d1b8887156e569cd5bb4c76b340ae88ed4f5aa33746aed160f5c23b85771426304cc659a2b354e6f2cec4d8c9b4536a96f456a32d65db11b747b21766aed05da35b5336ad34a97b2af68ab88d903c911a20f48831ab7106ea31dd1d0f5aa0b73571b06711b633b2b368aed62 ++
      wordBlock 15 13 0x35606b4af56a98e501d6e94cab19b03548a6094c42b65581a⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h15 : AlphaIrreducible17Modes.m1811.check models[1]! input15=true := by
  apply ModeRow.check_shared (columns := Suffix21112.fits)
  all_goals decide +kernel

def input16 : Chunk := ⟨70,
      wordBlock 15 60 0xa469499ab83648dca9b9567455eb4b6346e2adcad39937506ea2ddacd02ba22b46aea3adc2cba0b746aed6631ec6bd8d9b3456716cec4d9c5ba73796b4336986d8e5ba3d859b2176556d05da35b5699233445a60d640ec8d6883d235a56b5acb075a23d5416e8ae0abc2bd8c1b3a76d62 ++
      wordBlock 15 20 0x68e2d535ead531ca74ce2a9da5bb94a8e38c733b0b6296cc368d191a32666852d235eb13d94⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h16 : AlphaIrreducible17Modes.m1811.check models[1]! input16=true := by
  apply ModeRow.check_shared (columns := Suffix21112.fits)
  all_goals decide +kernel

def input17 : Chunk := ⟨71,
      wordBlock 15 60 0xd291a5635ae31a37034e221cd5ba74769940ae88ad1aba8c151d6e82dd1abb45857714262acc63d98cb38b37966f4569d2d8e5ba3d90bb46b6a66d6564e8d221ecabda27b5949d29835903b221646b2446505ca91a40f488691ad518c1d58d5b9907518ee8e83ad11eba2b8c1b1b06cac ++
      wordBlock 15 17 0x5832d150e6aa8d1d5a8c29b85971ae37aedabad521ad05310a74158cab8364a8⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h17 : AlphaIrreducible17Modes.m1811.check models[1]! input17=true := by
  apply ModeRow.check_shared (columns := Suffix21112.fits)
  all_goals decide +kernel

def input18 : Chunk := ⟨72,
      wordBlock 15 60 0xb628d521ed2d304a6214e82c8c6948603cc18dc443a197486ed32815d115a8535182a3adc2cba0b76b308ee14ec2c788d314262acc6098d79b2336716e9d69d2d8e6c85d919b595923326064e8d115a42b4887b2b491ac21d910c90b95235466b637086e641d31ba8cba2b9d3ad31ecac ++
      wordBlock 15 10 0x1a0ce8a87030e562ad45da5c6b99d85b18db04⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h18 : AlphaIrreducible17Modes.m1811.check models[1]! input18=true := by
  apply ModeRow.check_shared (columns := Suffix21112.fits)
  all_goals decide +kernel

def input19 : Chunk := ⟨73,
      wordBlock 15 60 0xc853a2098af31ae7104e569d30bb4c76b3407aa3ad501aa337196e8a5d1abb45853b1566310c63d8d7b1b36632cd539d89b23368a6d52dd39bcb37a2b4336986d88ed14da35b5336ad3246688ad2a5e565246a60d5c46c88691ad2b5aa335acb9907519447aa22e15ece9d6c676566d62 ++
      wordBlock 15 15 0x15eb9a38bd5ac29b9a073b0db04b628d6a1e22d310a63d4e82b83581a⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h19 : AlphaIrreducible17Modes.m1811.check models[1]! input19=true := by
  apply ModeRow.check_shared (columns := Suffix21112.fits)
  all_goals decide +kernel

def input20 : Chunk := ⟨74,
      wordBlock 15 60 0xc91b9567455e948d696c18d839b1ae7034e569d0cba437516ed6680f5073a22b50a6a20d460ba0b746aed1615dc63d9c1b38b674acec4d9c5b4537966f456866d81ecaadab4c981a42bda2a4c14c1ac21d91ac90ba20f488695ad6b3ad8dc21b99074c7447ae8ae0abc23d8c1b1b06d62 ++
      wordBlock 15 23 0xf576bd733ae7ab5487ab815471ab519d85bd75b13d915b57593834296882d235aa435a07b554c429d05706⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h20 : AlphaIrreducible17Modes.m1811.check models[1]! input20=true := by
  apply ModeRow.check_shared (columns := Suffix21112.fits)
  all_goals decide +kernel

def input21 : Chunk := ⟨75,
      wordBlock 15 60 0x6a90f589eca5706d105a52180f30736346e209cad39937356e90ddacd1aba8535106a305501aa3370b2e8a5d1abb59858f142631ecd539d2b3b136716d14daa5bcb5a43b747b2336ad34a9a60d5c46c21d903b23592a72a4691ad2b5ad658d5ba637519847b1836360b4c76c676566d62 ++
      wordBlock 15 13 0x531ca74d4eb1c555d02c2979d85bb137ae6468c9c19833460⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h21 : AlphaIrreducible17Modes.m1811.check models[1]! input21=true := by
  apply ModeRow.check_shared (columns := Suffix21112.fits)
  all_goals decide +kernel

def input22 : Chunk := ⟨76,
      wordBlock 15 60 0xd290c0d58cab8ab72b4e9d1d41bb4c76b2ed8e88ad11da8eb5466e165c45ba3576b30aee284cd539d2b3b1368a6d5369d2d81db11d859b21768d6d4cdab4c9d1a22b4856952f65693a5711b2219223254e505d107a40f488691ad519ad675b1b0757106e64283add15c1578d82d8ced62 ++
      wordBlock 15 16 0x6ec2d565ead581862c77695bb133ac6a90d681ed2d244a6094c429d068ab⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h22 : AlphaIrreducible17Modes.m1811.check models[1]! input22=true := by
  apply ModeRow.check_shared (columns := Suffix21112.fits)
  all_goals decide +kernel

def input23 : Chunk := ⟨0,
      wordBlock 15 45 0x102c206840d488d11ab30347688ed5a02c406881d10af2234448cad8e00f402c806b02a607ac429890d133a36714292a0a58d4bca9a1e374698d540d28435856b58e11a4a1e959d30ac91a13a34852953a40d48d5⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h23 : AlphaIrreducible17Modes.m1813.check models[1]! input23=true := by
  apply ModeRow.check_shared (columns := Suffix31112.fits)
  all_goals decide +kernel

def input24 : Chunk := ⟨1,
      wordBlock 15 50 0xa4694855a984e5521aa505919d235881a11ab30346078c8d1d15405680b103a215e446888d5131aa1e569d007a015c02c806910b2242942c2c646878dd1a6324e9ca0794232c2c850b0bd650f4ace9859335491a13032744953240d4886⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h24 : AlphaIrreducible17Modes.m1813.check models[1]! input24=true := by
  apply ModeRow.check_shared (columns := Suffix31112.fits)
  all_goals decide +kernel

def input25 : Chunk := ⟨3,
      wordBlock 15 49 0x168e5a992b45282c84691ac406480f102930346078e161da2405280d50af2232803d00a607ac429890b12a634746d52a0a58d0b1a979534326c68dd126744e9ca1194af2c2c84650a1a50cca1a985332a49d12429488c953a40d4886⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h25 : AlphaIrreducible17Modes.m1813.check models[1]! input25=true := by
  apply ModeRow.check_shared (columns := Suffix31112.fits)
  all_goals decide +kernel

def input26 : Chunk := ⟨7,
      wordBlock 15 60 0x2d0ca44d682c26694865064a42968e3606991941929035a2b08b21234a63990a48b09431395483294152b1c832908d2338c0d181e3234745511a223544e8a98e21644a98d1c50aca81963234326e8d319274e503ca1196164235850b28666164cd5246a4c149d1242b4886953244348d1 ++
      wordBlock 15 1 0x148d⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h26 : AlphaIrreducible17Modes.m1813.check models[1]! input26=true := by
  apply ModeRow.check_shared (columns := Suffix31112.fits)
  all_goals decide +kernel

def input27 : Chunk := ⟨8,
      wordBlock 15 55 0x1290ccd594352d1c6d316a64ad1486a94152b1c843203c40a4c0c990338587689014a03542bcad8e00f402981eb10a6215c485890d12a631a468e8daa540ca8296342c6a5e54d0c9a1a36346e88dd1a6744e9ca065614ac2c9433286a6164ca999a290a52a748d1⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h27 : AlphaIrreducible17Modes.m1813.check models[1]! input27=true := by
  apply ModeRow.check_shared (columns := Suffix31112.fits)
  all_goals decide +kernel

def input28 : Chunk := ⟨10,
      wordBlock 15 51 0x6214ad19233250c4ead2a5a563203c40b081a103522346068c8299953b2a7688ed19dab405880d103a215e446889191b1aa1e569cad8e00f402c806903d6254942928566864d0f1ba35034a10d615ad6394332a3a5674cd548532066468c8d5⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h28 : AlphaIrreducible17Modes.m1813.check models[1]! input28=true := by
  apply ModeRow.check_shared (columns := Suffix31112.fits)
  all_goals decide +kernel

def input29 : Chunk := ⟨14,
      wordBlock 15 53 0x162e310b1116223142e290a6d8d48d4a639ac648ac91993632758941a422c8f2932a40788159034223c46b0c8d19953b2a80b101a215e4468898d13a2a1e54c7007a01640348159121626746ce2a0c5e54d0f26755856b58e11a4ace985648d1222a54e⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h29 : AlphaIrreducible17Modes.m1813.check models[1]! input29=true := by
  apply ModeRow.check_shared (columns := Suffix31112.fits)
  all_goals decide +kernel

theorem span1811 : AlphaIrreducible17Modes.m1811.Ranked models[1]! AlphaPrefixes.p32 11 34 :=
  (((((ModeRow.Ranked.leaf (j:=11) (ids:=AlphaPrefixes.p32) input0 (by decide +kernel) h0).append (ModeRow.Ranked.leaf (j:=12) (ids:=AlphaPrefixes.p32) input1 (by decide +kernel) h1)).append ((ModeRow.Ranked.leaf (j:=13) (ids:=AlphaPrefixes.p32) input2 (by decide +kernel) h2).append ((ModeRow.Ranked.leaf (j:=14) (ids:=AlphaPrefixes.p32) input3 (by decide +kernel) h3).append (ModeRow.Ranked.leaf (j:=15) (ids:=AlphaPrefixes.p32) input4 (by decide +kernel) h4)))).append (((ModeRow.Ranked.leaf (j:=16) (ids:=AlphaPrefixes.p32) input5 (by decide +kernel) h5).append ((ModeRow.Ranked.leaf (j:=17) (ids:=AlphaPrefixes.p32) input6 (by decide +kernel) h6).append (ModeRow.Ranked.leaf (j:=18) (ids:=AlphaPrefixes.p32) input7 (by decide +kernel) h7))).append ((ModeRow.Ranked.leaf (j:=19) (ids:=AlphaPrefixes.p32) input8 (by decide +kernel) h8).append ((ModeRow.Ranked.leaf (j:=20) (ids:=AlphaPrefixes.p32) input9 (by decide +kernel) h9).append (ModeRow.Ranked.leaf (j:=21) (ids:=AlphaPrefixes.p32) input10 (by decide +kernel) h10))))).append ((((ModeRow.Ranked.leaf (j:=22) (ids:=AlphaPrefixes.p32) input11 (by decide +kernel) h11).append ((ModeRow.Ranked.leaf (j:=23) (ids:=AlphaPrefixes.p32) input12 (by decide +kernel) h12).append (ModeRow.Ranked.leaf (j:=24) (ids:=AlphaPrefixes.p32) input13 (by decide +kernel) h13))).append ((ModeRow.Ranked.leaf (j:=25) (ids:=AlphaPrefixes.p32) input14 (by decide +kernel) h14).append ((ModeRow.Ranked.leaf (j:=26) (ids:=AlphaPrefixes.p32) input15 (by decide +kernel) h15).append (ModeRow.Ranked.leaf (j:=27) (ids:=AlphaPrefixes.p32) input16 (by decide +kernel) h16)))).append (((ModeRow.Ranked.leaf (j:=28) (ids:=AlphaPrefixes.p32) input17 (by decide +kernel) h17).append ((ModeRow.Ranked.leaf (j:=29) (ids:=AlphaPrefixes.p32) input18 (by decide +kernel) h18).append (ModeRow.Ranked.leaf (j:=30) (ids:=AlphaPrefixes.p32) input19 (by decide +kernel) h19))).append ((ModeRow.Ranked.leaf (j:=31) (ids:=AlphaPrefixes.p32) input20 (by decide +kernel) h20).append ((ModeRow.Ranked.leaf (j:=32) (ids:=AlphaPrefixes.p32) input21 (by decide +kernel) h21).append (ModeRow.Ranked.leaf (j:=33) (ids:=AlphaPrefixes.p32) input22 (by decide +kernel) h22))))))

theorem span1813 : AlphaIrreducible17Modes.m1813.Ranked models[1]! AlphaPrefixes.p311 0 7 :=
  (((ModeRow.Ranked.leaf (j:=0) (ids:=AlphaPrefixes.p311) input23 (by decide +kernel) h23).append ((ModeRow.Ranked.leaf (j:=1) (ids:=AlphaPrefixes.p311) input24 (by decide +kernel) h24).append (ModeRow.Ranked.leaf (j:=2) (ids:=AlphaPrefixes.p311) input25 (by decide +kernel) h25))).append (((ModeRow.Ranked.leaf (j:=3) (ids:=AlphaPrefixes.p311) input26 (by decide +kernel) h26).append (ModeRow.Ranked.leaf (j:=4) (ids:=AlphaPrefixes.p311) input27 (by decide +kernel) h27)).append ((ModeRow.Ranked.leaf (j:=5) (ids:=AlphaPrefixes.p311) input28 (by decide +kernel) h28).append (ModeRow.Ranked.leaf (j:=6) (ids:=AlphaPrefixes.p311) input29 (by decide +kernel) h29))))


end Seven.GateBits.AlphaIrreducible17Rows8
