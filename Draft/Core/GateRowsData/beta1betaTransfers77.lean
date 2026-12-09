module

public import Draft.Core.GateRowsData.alpha1betaModesPart6
public import Draft.Core.GateRowsData.beta1betaModesPart2
public import Draft.Core.GateTransferReceipt

@[expose] public section

/-! # Rule maps and permuted exception indices on the printed elementary gate -/

namespace Seven.GateSheet.beta1betaTransfers77

open GateBits

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def row2962_addresses : Array Nat := (wordBlock 11 60 0x6d8b3dfc2d46d6eb5f40971763882a328564be17bb326e6fdc3d09a21e17da23896bceb967300686e88400df26610de0ae26e4fd84c85e598d757aad375838429ab15ecd05b4aff6841fc212e1756b35fab6a ++
      wordBlock 11 60 0x1dc3b5dfba674ad25d9bed17c391c2b825a0c05a43a110238099046746d183084577c0042bba468ee7984bec764b55b6bb17ce2605e0e30acca9f5b457c8280823de77aebc2ab29000181f48447d4ec1cfbd2 ++
      wordBlock 11 60 0x27a1949b1202321205e8b95224088091a7e4e1d983a81084f190b2667cbe598b717e21ec4d90e0c8cf431b86004cedf78470b2fc19e3087a63c077ba778029df734a0c44ec96a951682cd79b6821a1608a8ff ++
      wordBlock 11 60 0x56a3a86f0dd568ee5dc3221e4170513b718821804ad857016ddb07c010415dab837caf508437420e3948e8a5754299fa34071040c7e29a24648965b6419a124650ab1481685191c1e2ea48dbf364ecfd62af4 ++
      wordBlock 11 60 0x608bc8253351380606030354ebc149bbb54cde9788bf604a94882ee524400418740e6ed15207d18abbd9a323670cdddd379184f58542d91822156baa3538ad95bbe6544f55fcaa11ce4496b1065404f94d921 ++
      wordBlock 11 60 0x61ac318501e1d234d85837632f64450f8590c601b31662ef60448f76f6b0d6f3157141e06b92403a0718a3d71103e9612945f6c4d60add624e343b8d624e06d5fafa620b7188876034b00258e866c4fc0c8d2 ++
      wordBlock 11 60 0x60a4e85084c58edd86403b04eacc0183a57c330648aa174af56db0f6a4e31ed29e0ea21c568d51f2498132bc6a22b0128247400e5c20c704632d6337518c0e15d8a9588b698738b0f2350928220420800fb24 ++
      wordBlock 11 60 0x7c4230578db052b49ce2ad734368143585a2e65acbfe7fa19c3f3fc2221a403b706c6199fd8e600c4e59cb1a270ce955b1b6deaa94bb616c4ccd5489d280db89baa8186a58593606be27c4808f6f8459fd3db ++
      wordBlock 11 60 0x53e1a8470b11b03f8940310bac1db310b09e0c1a80042184507d8ec5bed4c7e82f05c4241684e7c6ef18336521413489b541d6e45c837d71c2784882c71eabdae39d7be234580dc056f701535b53aab9ad39b ++
      wordBlock 11 60 0x784208373c36f0f4575a985d4cb5a7bd00de2507b00b69cf3c4980a5d0ba5bbbce558d5dcc3e11162b86c8350680cc1905263ce5c3692b72cd9c28b9463ae543612a638e4c359290a0d59582e063ed55c93e0 ++
      wordBlock 11 60 0x574b9d9634d6fef254c8721242d4670f523e05897015572b948f014026cbc1eb25268b257e12f078b908bb205dacada63c80e22587a012022bb19734b78e1c04a8f302003c0700d6fcf185c0d178af11ee80c ++
      wordBlock 11 60 0x9fc820a09bf9fb296664fc8165ccd91ee4e489108536a6b05907a5049e93a544a93b0764d8c4348519ced4db4da105c0bcd16e3417f3cc080f29c03cb16c33c1fae60d0b297e93107c05d7180526a4c096118 ++
      wordBlock 11 60 0x3d6819232702872aeba9c44c2734d11bb3872813126548695a5557438297e4e9d593d4ccdca4538508202a6037129a644f58185d0db9ef4de6da6e1b53693ce7a28e4dd3ca789b39fe7022350041250a56445 ++
      wordBlock 11 60 0x3ee86e1cc8caa506cd4a194a69eeacd584648c4c31789dd3b6079773e27c0f92188893ed0394490275e51ccb9f3038bb1b03da9c6344a449b39a7d4a19cb3de654f835e7b2514478e727e64cf6a69034ba9ba ++
      wordBlock 11 60 0x9250ee49a114f1536a74904551b24896b29b5cd14c8e8d723cb514c8751aa46cdea195320e1693547990e2544ee52d1454ba3f5c8fd227478875051f93fa76cf522ea17528f2a1a44d0860851eae27e112d49 ++
      wordBlock 11 60 0x4048e8ff1e73b915a5dd6084a73d1ca5850b2f219c119732ea4ba384091221c48baa3078d42174a49e90b2154291a64516c29d3b11848891321931a4790e84ea843c92953e0e9ab4249453c9f39bb1724ac5b ++
      wordBlock 11 60 0x8288d6afc5898357a131d046895d4244b9cf346614132bf2fe2bcc0466a0e2555cabb2fa294e89a5146909e087f43e884509c87ecb3c4f457480af43e44143a869e83bd2f6091df2cc558a7ccd37c7768955b ++
      wordBlock 11 60 0xa734e29b9fc3d25f63050aa8d05cbe1e341a930e8c8490b07cd627f4fc9f4de514a26628c597b8932e0b0a378f12dcc49578db1ca1bc3646d0565ac3551a67ce71a32e12da915112c12ce1a25e33c5be5a496 ++
      wordBlock 11 60 0xa8069ca4d3fa2f3529f1a62906469ecd3a78694a3c593186428244e8c320e6b503a77060c09a43c88392427528c66e6251631ea20b6980512a3d39a67987454c6a87a04682415012fe9d14317e31d089ffd3a ++
      wordBlock 11 60 0xaa95da701d22b1338ded534ab2ca75d3084661ce4a015054c613c06a5f3c2971c834313284c5fa115120d17a3c483125a7c8f75162f5432f292a8347aa8541cc246e8bb416a0c1930a78505a49306608c94d5 ++
      wordBlock 11 60 0x38a7fe6c4afa510251fa402ba8f4a81458de5ca56d5a3989993224447d49e6b95a3974960422d3390a50196e43f49abc5574590a14521ea493be03959a4672a9947d9c318eab5779c533d20d558f337d2c95c ++
      wordBlock 11 60 0x3a88ed029ae98f272b1547ac254a179f63a66b600997ae12028ed6f858658faa234b90ba0056ea915b4ca9688a74b51795189b10215c2a38f2c27552b848620e32005033663e4629634b2054ae2b74a674d2a ++
      wordBlock 11 60 0xad346a325682a866a3b4558851de634714d926ab3c9b93116a3aa8c2cb1d0cecc52a71c0b8c9950138eb31d62c736a6843286266535a6aacb00d341642c452a1ea2194f460cc28b5209d934c02ac958e1825d ++
      wordBlock 11 21 0x4548834723fd1bad70b4ca1f444496e3356c8085563f56a32696a32d19).toArray

theorem row2962_length : List.length alpha1betaModes.m1067.bad = 1401 := by decide +kernel

theorem row2962_window0 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[4,0,3,1,2,5,6],[1,3,4,2,0,5,6]⟩ (stencil GateBits.models[1]! 1067).kinds (stencil GateBits.models[3]! 2962).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1067.bad beta1betaModes.m2962.bad row2962_addresses 0 100 = true := by decide +kernel

theorem row2962_window1 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[4,0,3,1,2,5,6],[1,3,4,2,0,5,6]⟩ (stencil GateBits.models[1]! 1067).kinds (stencil GateBits.models[3]! 2962).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1067.bad beta1betaModes.m2962.bad row2962_addresses 100 100 = true := by decide +kernel

theorem row2962_window2 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[4,0,3,1,2,5,6],[1,3,4,2,0,5,6]⟩ (stencil GateBits.models[1]! 1067).kinds (stencil GateBits.models[3]! 2962).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1067.bad beta1betaModes.m2962.bad row2962_addresses 200 87 = true := by decide +kernel

theorem row2962_window3 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[4,0,3,1,2,5,6],[1,3,4,2,0,5,6]⟩ (stencil GateBits.models[1]! 1067).kinds (stencil GateBits.models[3]! 2962).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1067.bad beta1betaModes.m2962.bad row2962_addresses 287 70 = true := by decide +kernel

theorem row2962_window4 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[4,0,3,1,2,5,6],[1,3,4,2,0,5,6]⟩ (stencil GateBits.models[1]! 1067).kinds (stencil GateBits.models[3]! 2962).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1067.bad beta1betaModes.m2962.bad row2962_addresses 357 59 = true := by decide +kernel

theorem row2962_window5 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[4,0,3,1,2,5,6],[1,3,4,2,0,5,6]⟩ (stencil GateBits.models[1]! 1067).kinds (stencil GateBits.models[3]! 2962).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1067.bad beta1betaModes.m2962.bad row2962_addresses 416 53 = true := by decide +kernel

theorem row2962_window6 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[4,0,3,1,2,5,6],[1,3,4,2,0,5,6]⟩ (stencil GateBits.models[1]! 1067).kinds (stencil GateBits.models[3]! 2962).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1067.bad beta1betaModes.m2962.bad row2962_addresses 469 48 = true := by decide +kernel

theorem row2962_window7 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[4,0,3,1,2,5,6],[1,3,4,2,0,5,6]⟩ (stencil GateBits.models[1]! 1067).kinds (stencil GateBits.models[3]! 2962).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1067.bad beta1betaModes.m2962.bad row2962_addresses 517 44 = true := by decide +kernel

theorem row2962_window8 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[4,0,3,1,2,5,6],[1,3,4,2,0,5,6]⟩ (stencil GateBits.models[1]! 1067).kinds (stencil GateBits.models[3]! 2962).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1067.bad beta1betaModes.m2962.bad row2962_addresses 561 41 = true := by decide +kernel

theorem row2962_window9 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[4,0,3,1,2,5,6],[1,3,4,2,0,5,6]⟩ (stencil GateBits.models[1]! 1067).kinds (stencil GateBits.models[3]! 2962).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1067.bad beta1betaModes.m2962.bad row2962_addresses 602 39 = true := by decide +kernel

theorem row2962_window10 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[4,0,3,1,2,5,6],[1,3,4,2,0,5,6]⟩ (stencil GateBits.models[1]! 1067).kinds (stencil GateBits.models[3]! 2962).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1067.bad beta1betaModes.m2962.bad row2962_addresses 641 36 = true := by decide +kernel

theorem row2962_window11 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[4,0,3,1,2,5,6],[1,3,4,2,0,5,6]⟩ (stencil GateBits.models[1]! 1067).kinds (stencil GateBits.models[3]! 2962).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1067.bad beta1betaModes.m2962.bad row2962_addresses 677 35 = true := by decide +kernel

theorem row2962_window12 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[4,0,3,1,2,5,6],[1,3,4,2,0,5,6]⟩ (stencil GateBits.models[1]! 1067).kinds (stencil GateBits.models[3]! 2962).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1067.bad beta1betaModes.m2962.bad row2962_addresses 712 33 = true := by decide +kernel

theorem row2962_window13 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[4,0,3,1,2,5,6],[1,3,4,2,0,5,6]⟩ (stencil GateBits.models[1]! 1067).kinds (stencil GateBits.models[3]! 2962).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1067.bad beta1betaModes.m2962.bad row2962_addresses 745 32 = true := by decide +kernel

theorem row2962_window14 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[4,0,3,1,2,5,6],[1,3,4,2,0,5,6]⟩ (stencil GateBits.models[1]! 1067).kinds (stencil GateBits.models[3]! 2962).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1067.bad beta1betaModes.m2962.bad row2962_addresses 777 30 = true := by decide +kernel

theorem row2962_window15 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[4,0,3,1,2,5,6],[1,3,4,2,0,5,6]⟩ (stencil GateBits.models[1]! 1067).kinds (stencil GateBits.models[3]! 2962).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1067.bad beta1betaModes.m2962.bad row2962_addresses 807 29 = true := by decide +kernel

theorem row2962_window16 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[4,0,3,1,2,5,6],[1,3,4,2,0,5,6]⟩ (stencil GateBits.models[1]! 1067).kinds (stencil GateBits.models[3]! 2962).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1067.bad beta1betaModes.m2962.bad row2962_addresses 836 28 = true := by decide +kernel

theorem row2962_window17 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[4,0,3,1,2,5,6],[1,3,4,2,0,5,6]⟩ (stencil GateBits.models[1]! 1067).kinds (stencil GateBits.models[3]! 2962).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1067.bad beta1betaModes.m2962.bad row2962_addresses 864 28 = true := by decide +kernel

theorem row2962_window18 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[4,0,3,1,2,5,6],[1,3,4,2,0,5,6]⟩ (stencil GateBits.models[1]! 1067).kinds (stencil GateBits.models[3]! 2962).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1067.bad beta1betaModes.m2962.bad row2962_addresses 892 27 = true := by decide +kernel

theorem row2962_window19 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[4,0,3,1,2,5,6],[1,3,4,2,0,5,6]⟩ (stencil GateBits.models[1]! 1067).kinds (stencil GateBits.models[3]! 2962).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1067.bad beta1betaModes.m2962.bad row2962_addresses 919 26 = true := by decide +kernel

theorem row2962_window20 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[4,0,3,1,2,5,6],[1,3,4,2,0,5,6]⟩ (stencil GateBits.models[1]! 1067).kinds (stencil GateBits.models[3]! 2962).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1067.bad beta1betaModes.m2962.bad row2962_addresses 945 25 = true := by decide +kernel

theorem row2962_window21 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[4,0,3,1,2,5,6],[1,3,4,2,0,5,6]⟩ (stencil GateBits.models[1]! 1067).kinds (stencil GateBits.models[3]! 2962).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1067.bad beta1betaModes.m2962.bad row2962_addresses 970 25 = true := by decide +kernel

theorem row2962_window22 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[4,0,3,1,2,5,6],[1,3,4,2,0,5,6]⟩ (stencil GateBits.models[1]! 1067).kinds (stencil GateBits.models[3]! 2962).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1067.bad beta1betaModes.m2962.bad row2962_addresses 995 24 = true := by decide +kernel

theorem row2962_window23 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[4,0,3,1,2,5,6],[1,3,4,2,0,5,6]⟩ (stencil GateBits.models[1]! 1067).kinds (stencil GateBits.models[3]! 2962).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1067.bad beta1betaModes.m2962.bad row2962_addresses 1019 23 = true := by decide +kernel

theorem row2962_window24 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[4,0,3,1,2,5,6],[1,3,4,2,0,5,6]⟩ (stencil GateBits.models[1]! 1067).kinds (stencil GateBits.models[3]! 2962).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1067.bad beta1betaModes.m2962.bad row2962_addresses 1042 23 = true := by decide +kernel

theorem row2962_window25 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[4,0,3,1,2,5,6],[1,3,4,2,0,5,6]⟩ (stencil GateBits.models[1]! 1067).kinds (stencil GateBits.models[3]! 2962).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1067.bad beta1betaModes.m2962.bad row2962_addresses 1065 22 = true := by decide +kernel

theorem row2962_window26 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[4,0,3,1,2,5,6],[1,3,4,2,0,5,6]⟩ (stencil GateBits.models[1]! 1067).kinds (stencil GateBits.models[3]! 2962).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1067.bad beta1betaModes.m2962.bad row2962_addresses 1087 22 = true := by decide +kernel

theorem row2962_window27 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[4,0,3,1,2,5,6],[1,3,4,2,0,5,6]⟩ (stencil GateBits.models[1]! 1067).kinds (stencil GateBits.models[3]! 2962).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1067.bad beta1betaModes.m2962.bad row2962_addresses 1109 22 = true := by decide +kernel

theorem row2962_window28 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[4,0,3,1,2,5,6],[1,3,4,2,0,5,6]⟩ (stencil GateBits.models[1]! 1067).kinds (stencil GateBits.models[3]! 2962).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1067.bad beta1betaModes.m2962.bad row2962_addresses 1131 21 = true := by decide +kernel

theorem row2962_window29 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[4,0,3,1,2,5,6],[1,3,4,2,0,5,6]⟩ (stencil GateBits.models[1]! 1067).kinds (stencil GateBits.models[3]! 2962).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1067.bad beta1betaModes.m2962.bad row2962_addresses 1152 21 = true := by decide +kernel

theorem row2962_window30 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[4,0,3,1,2,5,6],[1,3,4,2,0,5,6]⟩ (stencil GateBits.models[1]! 1067).kinds (stencil GateBits.models[3]! 2962).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1067.bad beta1betaModes.m2962.bad row2962_addresses 1173 20 = true := by decide +kernel

theorem row2962_window31 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[4,0,3,1,2,5,6],[1,3,4,2,0,5,6]⟩ (stencil GateBits.models[1]! 1067).kinds (stencil GateBits.models[3]! 2962).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1067.bad beta1betaModes.m2962.bad row2962_addresses 1193 20 = true := by decide +kernel

theorem row2962_window32 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[4,0,3,1,2,5,6],[1,3,4,2,0,5,6]⟩ (stencil GateBits.models[1]! 1067).kinds (stencil GateBits.models[3]! 2962).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1067.bad beta1betaModes.m2962.bad row2962_addresses 1213 20 = true := by decide +kernel

theorem row2962_window33 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[4,0,3,1,2,5,6],[1,3,4,2,0,5,6]⟩ (stencil GateBits.models[1]! 1067).kinds (stencil GateBits.models[3]! 2962).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1067.bad beta1betaModes.m2962.bad row2962_addresses 1233 19 = true := by decide +kernel

theorem row2962_window34 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[4,0,3,1,2,5,6],[1,3,4,2,0,5,6]⟩ (stencil GateBits.models[1]! 1067).kinds (stencil GateBits.models[3]! 2962).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1067.bad beta1betaModes.m2962.bad row2962_addresses 1252 19 = true := by decide +kernel

theorem row2962_window35 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[4,0,3,1,2,5,6],[1,3,4,2,0,5,6]⟩ (stencil GateBits.models[1]! 1067).kinds (stencil GateBits.models[3]! 2962).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1067.bad beta1betaModes.m2962.bad row2962_addresses 1271 19 = true := by decide +kernel

theorem row2962_window36 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[4,0,3,1,2,5,6],[1,3,4,2,0,5,6]⟩ (stencil GateBits.models[1]! 1067).kinds (stencil GateBits.models[3]! 2962).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1067.bad beta1betaModes.m2962.bad row2962_addresses 1290 19 = true := by decide +kernel

theorem row2962_window37 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[4,0,3,1,2,5,6],[1,3,4,2,0,5,6]⟩ (stencil GateBits.models[1]! 1067).kinds (stencil GateBits.models[3]! 2962).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1067.bad beta1betaModes.m2962.bad row2962_addresses 1309 18 = true := by decide +kernel

theorem row2962_window38 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[4,0,3,1,2,5,6],[1,3,4,2,0,5,6]⟩ (stencil GateBits.models[1]! 1067).kinds (stencil GateBits.models[3]! 2962).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1067.bad beta1betaModes.m2962.bad row2962_addresses 1327 18 = true := by decide +kernel

theorem row2962_window39 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[4,0,3,1,2,5,6],[1,3,4,2,0,5,6]⟩ (stencil GateBits.models[1]! 1067).kinds (stencil GateBits.models[3]! 2962).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1067.bad beta1betaModes.m2962.bad row2962_addresses 1345 18 = true := by decide +kernel

theorem row2962_window40 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[4,0,3,1,2,5,6],[1,3,4,2,0,5,6]⟩ (stencil GateBits.models[1]! 1067).kinds (stencil GateBits.models[3]! 2962).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1067.bad beta1betaModes.m2962.bad row2962_addresses 1363 18 = true := by decide +kernel

theorem row2962_window41 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[4,0,3,1,2,5,6],[1,3,4,2,0,5,6]⟩ (stencil GateBits.models[1]! 1067).kinds (stencil GateBits.models[3]! 2962).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1067.bad beta1betaModes.m2962.bad row2962_addresses 1381 17 = true := by decide +kernel

theorem row2962_window42 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[4,0,3,1,2,5,6],[1,3,4,2,0,5,6]⟩ (stencil GateBits.models[1]! 1067).kinds (stencil GateBits.models[3]! 2962).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1067.bad beta1betaModes.m2962.bad row2962_addresses 1398 3 = true := by decide +kernel

theorem row2962 : Transfer.Receipt (stencil GateBits.models[1]! 1067) (stencil GateBits.models[3]! 2962)
    alpha1betaModes.m1067.bad beta1betaModes.m2962.bad := by
  refine ⟨.restore ⟨0,4,1,0⟩,⟨[1,0,2,3,0,4],[4,0,3,1,2,5,6],[1,3,4,2,0,5,6]⟩,row2962_addresses,by decide +kernel,by decide +kernel,Transfer.checked_windows ?_⟩
  have h := (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join row2962_window0 row2962_window1) row2962_window2) row2962_window3) row2962_window4) row2962_window5) row2962_window6) row2962_window7) row2962_window8) row2962_window9) row2962_window10) row2962_window11) row2962_window12) row2962_window13) row2962_window14) row2962_window15) row2962_window16) row2962_window17) row2962_window18) row2962_window19) row2962_window20) row2962_window21) row2962_window22) row2962_window23) row2962_window24) row2962_window25) row2962_window26) row2962_window27) row2962_window28) row2962_window29) row2962_window30) row2962_window31) row2962_window32) row2962_window33) row2962_window34) row2962_window35) row2962_window36) row2962_window37) row2962_window38) row2962_window39) row2962_window40) row2962_window41) row2962_window42)
  rw [row2962_length]
  exact h

end Seven.GateSheet.beta1betaTransfers77
