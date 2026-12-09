module

public import Draft.Core.GateRowsData.alpha1betaModesPart0
public import Draft.Core.GateRowsData.alpha1betaModesPart1
public import Draft.Core.GateRowsData.alpha1betaModesPart3
public import Draft.Core.GateRowsData.beta1betaModesPart1
public import Draft.Core.GateRowsData.beta1betaModesPart2
public import Draft.Core.GateRowsData.beta1betaModesPart4
public import Draft.Core.GateTransferReceipt

@[expose] public section

/-! # Rule maps and permuted exception indices on the printed elementary gate -/

namespace Seven.GateSheet.beta1betaTransfers43

open GateBits

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def row622_addresses : Array Nat := (wordBlock 9 60 0x824160f0884c1b17daedbb9def1785027b3c9f4ff69b2d9f7323909349f1d8fc663683428742e150c86d1287b5e672b9797cb572bb94cae4b279cd1eeadd6faad5a3f20 ++
      wordBlock 9 60 0x9d4ee7183e371dc2e271b91cce77439708d16956eaf58ad5673d9deb6c362fe7fbb1d4e975bb60300e4767afd8c5626eb76c2e1b0f8869b524b219149247a5d27260503 ++
      wordBlock 9 60 0xc0e0aff80a4d2aa352a9d51f8fdb3d9a9f50b25975baedc6e596cc66b39bee0b55aed96d8f476371cb45a743a2e27177bcdd333da174b85c6e772d7ef377349acda6f39 ++
      wordBlock 9 60 0x7d58f33c37a3d9eafb7bbe25129df6fefb7ebddf2bd5f64b2a552b8bc6291478cc6a2b16a2d1b359bea756634bcfea6674ea653741acd56ae5d2d964c9bade97cc34fa8 ++
      wordBlock 9 60 0x5fb00ca63321e4f4a050aa152b55b1108a433319d1e905bae18ac66d44e2312db74ba1d16dc536fd36ab5dacdc6c365e4f3e773eef78bcdea1f107cd8ac161cc70b81c1 ++
      wordBlock 9 60 0x7b1d907d3e1eca8531188824130804582c2349a0d4bb5e0984a245cae82c170a05554ab23918903218a914aa251958aa5749a5122921a8d06641211e0ec7746a393c9f ++
      wordBlock 9 60 0x41944a46d3702012a6539c4e05f302c5646f570bc60613122d18af58080427239a713ab35a02816bd5f1007e9a4d9d0ea3e4c80002190c008064a248a04e04028301a0e ++
      wordBlock 9 57 0x2a14960b21a0d968b6ac569f8fe1c0e93096361b8ac58381ca110a80408b45c3a1d9349c89452552c0603b0d885e2ea1d103c1e9710c1f0f13ca06b3625d3082).toArray

theorem row622_length : List.length (alpha1betaModes.m1317.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1317).kinds)) = 477 := by decide +kernel

theorem row622_window0 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,3,1,2,5,4],[0,2,3,1,5,4]⟩ (stencil GateBits.models[10]! 1317).kinds (stencil GateBits.models[3]! 622).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1317.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1317).kinds)) beta1betaModes.m622.bad row622_addresses 0 100 = true := by decide +kernel

theorem row622_window1 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,3,1,2,5,4],[0,2,3,1,5,4]⟩ (stencil GateBits.models[10]! 1317).kinds (stencil GateBits.models[3]! 622).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1317.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1317).kinds)) beta1betaModes.m622.bad row622_addresses 100 100 = true := by decide +kernel

theorem row622_window2 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,3,1,2,5,4],[0,2,3,1,5,4]⟩ (stencil GateBits.models[10]! 1317).kinds (stencil GateBits.models[3]! 622).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1317.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1317).kinds)) beta1betaModes.m622.bad row622_addresses 200 87 = true := by decide +kernel

theorem row622_window3 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,3,1,2,5,4],[0,2,3,1,5,4]⟩ (stencil GateBits.models[10]! 1317).kinds (stencil GateBits.models[3]! 622).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1317.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1317).kinds)) beta1betaModes.m622.bad row622_addresses 287 70 = true := by decide +kernel

theorem row622_window4 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,3,1,2,5,4],[0,2,3,1,5,4]⟩ (stencil GateBits.models[10]! 1317).kinds (stencil GateBits.models[3]! 622).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1317.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1317).kinds)) beta1betaModes.m622.bad row622_addresses 357 59 = true := by decide +kernel

theorem row622_window5 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,3,1,2,5,4],[0,2,3,1,5,4]⟩ (stencil GateBits.models[10]! 1317).kinds (stencil GateBits.models[3]! 622).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1317.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1317).kinds)) beta1betaModes.m622.bad row622_addresses 416 53 = true := by decide +kernel

theorem row622_window6 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,3,1,2,5,4],[0,2,3,1,5,4]⟩ (stencil GateBits.models[10]! 1317).kinds (stencil GateBits.models[3]! 622).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1317.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1317).kinds)) beta1betaModes.m622.bad row622_addresses 469 8 = true := by decide +kernel

theorem row622 : Transfer.Receipt (stencil GateBits.models[10]! 1317) (stencil GateBits.models[3]! 622)
    (alpha1betaModes.m1317.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1317).kinds)) beta1betaModes.m622.bad := by
  refine ⟨.restore ⟨2,5,3,1⟩,⟨[3,2,0,1,4,0],[0,3,1,2,5,4],[0,2,3,1,5,4]⟩,row622_addresses,by decide +kernel,by decide +kernel,Transfer.checked_windows ?_⟩
  have h := (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join row622_window0 row622_window1) row622_window2) row622_window3) row622_window4) row622_window5) row622_window6)
  rw [row622_length]
  exact h

def row624_addresses : Array Nat := (wordBlock 11 60 0x6b8d76144298689198931379cf3daf35f6c0d85c038173ce7d92b2667ccfda03ca796f81f0bb8772ee9ddc88748e9646c8e492b1d643c2787305c33879a3349263c0782a4949cb5690d263fb686d30c1c4389 ++
      wordBlock 11 60 0x98731262cc65e0bc5883119b336966ace7a4f4e70ce27b8f75a83516e4dcdb83715a6b51c839163cc7d903d47aaf79efbaa756ea1d4b566aede1bcada5b2b6dcc39972ce5d9a335790f25eb3d7764ecdd83b1 ++
      wordBlock 11 60 0x6b4d6dbe37d5b8b7658cb076cede5f4bf558aa955cc9994ad55a2d059ef61ecce857aaf1c23859973326bcd8510a25df3bf6ccd9d582b15c0b8648c92594b255f2bf99b33a5b4b769cd3d51aa45a2b49f73ef ++
      wordBlock 11 60 0x918c017f2ff93f2818db1a798f365930d6189b136c80902db9b7aee5decc999c0f8212564b49793128651318632f19e3a905232ae563d07a32e65d4bb6a8d55542a754aa996bad898f3226dcdc9cd39d5daba ++
      wordBlock 11 60 0x51d2a94c299728e564cc9a94d29d5c2b975cebe42485906de9bdaf45eabcd7933867326e4e4a39492ba57b0660adf9bfc2c85abe57d33c67ac558a307610e09c1ba2746d05a14568aaef1dec9d93cba173c8b ++
      wordBlock 11 60 0x8d69de2fc5e980b7d6f2e44aa95a54c788ed1dd3e29d53918230cc2566b8971a524a31b236c9492735a6aa4e5ccb952d2584b31ee3e4798f5375612c05831c238a6b4d29a9a5b4c69ad2a334678fb1ca39a8f ++
      wordBlock 11 60 0x518a3533a68542a8a18c3271ce3d8e31d87d0fe204418c919562ac689512e28451788f154b2977b4f6e2e45d970b556b4688d32a23a47556eada3746f9790160347e95a9be5eaf75f09212f3636c8d95b146a ++
      wordBlock 11 60 0x9c8eb1d6b586b310a21c588b2c0d823b476b11222a714e09c939c378710e5d03a1652caa2344789b13a29c5450ea193b2744ea9f93ec3b87912224c57536a69f13e3516a293d27b74ce9d96b2e9a73514aa94 ++
      wordBlock 11 60 0x50505e0c4098150d993b2882b05a0fc209bca1542419834ab957afc87492d332fd81902e1eb2c656cc611c2184497d304df5dabad7638b718e35c540d81d2cd87b0e62cc5e124259c0d49a9b92726c85914e5 ++
      wordBlock 11 60 0x49a95d5029e53edadb636d6d4fb1f6c26588b0e01c0489eb2d663e47cb0ce5a4e3736e71ceb9a8230493742b854a013faf680f0221ab2364895129c1382934267a47660cbe0dc1c83b07a2625d4b697141a81 ++
      wordBlock 11 60 0x8b4c0980bf67eeaa5f4be890cced9d3fe7f8ff5a2a614c516e43c628c709e292ad5d4ba5f53eb91294127bf47eb0be172fb92123da1b44495006013ff801295a3b464ca98d3230b612c29fc3f94f09e55948a ++
      wordBlock 11 60 0x3ea1ac361402820680d832066404811c538c3046112c25a344691af36035c6c1fc3fa0700e84b0981ec3e1c93945ccba05d0bc18c3218530c80901a22446dd5bb3776e8fc1f8be67cf209f93f366ccddfd3fb ++
      wordBlock 11 60 0x881cc3a08a1162584b8530a8280509f23e62b8578dd1bc63cc802e05e3f47f0770f02304696e2de2604c92624e5f4bf0b01629092181602e0c0188f51ec124250510a42e85e0bd17616c2e0c9194288519f4 ++
      wordBlock 11 60 0xb28fd1f23746c244482314602011ea3c48a910e11c118a318b01612c458d19a324508a43e82a0562c8598710e4590b2886108214418b416a31c640a614e36c6e18d31c19c3413a2760500a9b536c10822843 ++
      wordBlock 11 60 0x1a033d13a263c478cf21e54268482804f4368690aa1404a87d0f225448829058221de3c03787046a8d0448880500a515a2c45a8a8738e80fc1fd1da3a1542ac560ad0780f520a40090530a694e29e8bd1705a ++
      wordBlock 11 60 0x3ee7d8ff9fe402800df1bd3967a4f40110207bcf7205408410828e61ca3b87694428a11c230200428650c06d0dc8350720f4183a4750570b01542b08110408c1221d4388851008e11e300ed1db3b877508a10 ++
      wordBlock 11 60 0x218434e21c33a0744e99d2000004308623e27c0991333f07e4fd9fa3706dc891131702e46a8d61c037d04a0834868cea9d413626903a063746e4ec9d83786ec1a83423c47ce41c73be778f09e001a030f69ec ++
      wordBlock 11 60 0x1522a0da1b32865088c11923446cce19b37e7001b03734c6945f8be02404ccf19f340674758ec0720e8d51a919a338658cc35c6b41302735069c620c33446841d9ac3566c8d884d09c65ccc03805a0b020041 ++
      wordBlock 11 60 0x2ac2504a9722e2758eb8080122784f983308608c09ea3d6648c895b2b485d0b0da1b2658ca81f03c57caf15d2b85b4b61762ea798f380f01c5f0bd98a312620c3994326730e68e41c621c8410921442ccd199 ++
      wordBlock 11 60 0x13a294521392703e87c90323a4700580a25e4b89b9362424811ca380cc1949893028c51c710e107c0fcb396639c73c2f86031862c35069296528b49682a6548b596a2e001c0317a2f2600bf819030560ac957 ++
      wordBlock 11 57 0xf21e241c830fc1f6520a48760ea4448810e21e2d85b802006494921222465dcbc0d31a84f49e0f41e64007f9502a21e83c91722c4548a0050084ac951292504d49a13f27c3e07b9542aa2484989c).toArray

theorem row624_length : List.length (alpha1betaModes.m1341.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1341).kinds)) = 1257 := by decide +kernel

theorem row624_window0 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,3,2,1,5,4],[0,3,2,1,5,4]⟩ (stencil GateBits.models[10]! 1341).kinds (stencil GateBits.models[3]! 624).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1341.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1341).kinds)) beta1betaModes.m624.bad row624_addresses 0 100 = true := by decide +kernel

theorem row624_window1 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,3,2,1,5,4],[0,3,2,1,5,4]⟩ (stencil GateBits.models[10]! 1341).kinds (stencil GateBits.models[3]! 624).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1341.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1341).kinds)) beta1betaModes.m624.bad row624_addresses 100 100 = true := by decide +kernel

theorem row624_window2 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,3,2,1,5,4],[0,3,2,1,5,4]⟩ (stencil GateBits.models[10]! 1341).kinds (stencil GateBits.models[3]! 624).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1341.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1341).kinds)) beta1betaModes.m624.bad row624_addresses 200 87 = true := by decide +kernel

theorem row624_window3 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,3,2,1,5,4],[0,3,2,1,5,4]⟩ (stencil GateBits.models[10]! 1341).kinds (stencil GateBits.models[3]! 624).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1341.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1341).kinds)) beta1betaModes.m624.bad row624_addresses 287 70 = true := by decide +kernel

theorem row624_window4 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,3,2,1,5,4],[0,3,2,1,5,4]⟩ (stencil GateBits.models[10]! 1341).kinds (stencil GateBits.models[3]! 624).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1341.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1341).kinds)) beta1betaModes.m624.bad row624_addresses 357 59 = true := by decide +kernel

theorem row624_window5 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,3,2,1,5,4],[0,3,2,1,5,4]⟩ (stencil GateBits.models[10]! 1341).kinds (stencil GateBits.models[3]! 624).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1341.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1341).kinds)) beta1betaModes.m624.bad row624_addresses 416 53 = true := by decide +kernel

theorem row624_window6 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,3,2,1,5,4],[0,3,2,1,5,4]⟩ (stencil GateBits.models[10]! 1341).kinds (stencil GateBits.models[3]! 624).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1341.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1341).kinds)) beta1betaModes.m624.bad row624_addresses 469 48 = true := by decide +kernel

theorem row624_window7 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,3,2,1,5,4],[0,3,2,1,5,4]⟩ (stencil GateBits.models[10]! 1341).kinds (stencil GateBits.models[3]! 624).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1341.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1341).kinds)) beta1betaModes.m624.bad row624_addresses 517 44 = true := by decide +kernel

theorem row624_window8 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,3,2,1,5,4],[0,3,2,1,5,4]⟩ (stencil GateBits.models[10]! 1341).kinds (stencil GateBits.models[3]! 624).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1341.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1341).kinds)) beta1betaModes.m624.bad row624_addresses 561 41 = true := by decide +kernel

theorem row624_window9 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,3,2,1,5,4],[0,3,2,1,5,4]⟩ (stencil GateBits.models[10]! 1341).kinds (stencil GateBits.models[3]! 624).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1341.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1341).kinds)) beta1betaModes.m624.bad row624_addresses 602 39 = true := by decide +kernel

theorem row624_window10 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,3,2,1,5,4],[0,3,2,1,5,4]⟩ (stencil GateBits.models[10]! 1341).kinds (stencil GateBits.models[3]! 624).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1341.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1341).kinds)) beta1betaModes.m624.bad row624_addresses 641 36 = true := by decide +kernel

theorem row624_window11 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,3,2,1,5,4],[0,3,2,1,5,4]⟩ (stencil GateBits.models[10]! 1341).kinds (stencil GateBits.models[3]! 624).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1341.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1341).kinds)) beta1betaModes.m624.bad row624_addresses 677 35 = true := by decide +kernel

theorem row624_window12 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,3,2,1,5,4],[0,3,2,1,5,4]⟩ (stencil GateBits.models[10]! 1341).kinds (stencil GateBits.models[3]! 624).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1341.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1341).kinds)) beta1betaModes.m624.bad row624_addresses 712 33 = true := by decide +kernel

theorem row624_window13 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,3,2,1,5,4],[0,3,2,1,5,4]⟩ (stencil GateBits.models[10]! 1341).kinds (stencil GateBits.models[3]! 624).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1341.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1341).kinds)) beta1betaModes.m624.bad row624_addresses 745 32 = true := by decide +kernel

theorem row624_window14 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,3,2,1,5,4],[0,3,2,1,5,4]⟩ (stencil GateBits.models[10]! 1341).kinds (stencil GateBits.models[3]! 624).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1341.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1341).kinds)) beta1betaModes.m624.bad row624_addresses 777 30 = true := by decide +kernel

theorem row624_window15 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,3,2,1,5,4],[0,3,2,1,5,4]⟩ (stencil GateBits.models[10]! 1341).kinds (stencil GateBits.models[3]! 624).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1341.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1341).kinds)) beta1betaModes.m624.bad row624_addresses 807 29 = true := by decide +kernel

theorem row624_window16 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,3,2,1,5,4],[0,3,2,1,5,4]⟩ (stencil GateBits.models[10]! 1341).kinds (stencil GateBits.models[3]! 624).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1341.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1341).kinds)) beta1betaModes.m624.bad row624_addresses 836 28 = true := by decide +kernel

theorem row624_window17 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,3,2,1,5,4],[0,3,2,1,5,4]⟩ (stencil GateBits.models[10]! 1341).kinds (stencil GateBits.models[3]! 624).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1341.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1341).kinds)) beta1betaModes.m624.bad row624_addresses 864 28 = true := by decide +kernel

theorem row624_window18 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,3,2,1,5,4],[0,3,2,1,5,4]⟩ (stencil GateBits.models[10]! 1341).kinds (stencil GateBits.models[3]! 624).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1341.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1341).kinds)) beta1betaModes.m624.bad row624_addresses 892 27 = true := by decide +kernel

theorem row624_window19 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,3,2,1,5,4],[0,3,2,1,5,4]⟩ (stencil GateBits.models[10]! 1341).kinds (stencil GateBits.models[3]! 624).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1341.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1341).kinds)) beta1betaModes.m624.bad row624_addresses 919 26 = true := by decide +kernel

theorem row624_window20 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,3,2,1,5,4],[0,3,2,1,5,4]⟩ (stencil GateBits.models[10]! 1341).kinds (stencil GateBits.models[3]! 624).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1341.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1341).kinds)) beta1betaModes.m624.bad row624_addresses 945 25 = true := by decide +kernel

theorem row624_window21 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,3,2,1,5,4],[0,3,2,1,5,4]⟩ (stencil GateBits.models[10]! 1341).kinds (stencil GateBits.models[3]! 624).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1341.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1341).kinds)) beta1betaModes.m624.bad row624_addresses 970 25 = true := by decide +kernel

theorem row624_window22 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,3,2,1,5,4],[0,3,2,1,5,4]⟩ (stencil GateBits.models[10]! 1341).kinds (stencil GateBits.models[3]! 624).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1341.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1341).kinds)) beta1betaModes.m624.bad row624_addresses 995 24 = true := by decide +kernel

theorem row624_window23 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,3,2,1,5,4],[0,3,2,1,5,4]⟩ (stencil GateBits.models[10]! 1341).kinds (stencil GateBits.models[3]! 624).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1341.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1341).kinds)) beta1betaModes.m624.bad row624_addresses 1019 23 = true := by decide +kernel

theorem row624_window24 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,3,2,1,5,4],[0,3,2,1,5,4]⟩ (stencil GateBits.models[10]! 1341).kinds (stencil GateBits.models[3]! 624).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1341.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1341).kinds)) beta1betaModes.m624.bad row624_addresses 1042 23 = true := by decide +kernel

theorem row624_window25 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,3,2,1,5,4],[0,3,2,1,5,4]⟩ (stencil GateBits.models[10]! 1341).kinds (stencil GateBits.models[3]! 624).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1341.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1341).kinds)) beta1betaModes.m624.bad row624_addresses 1065 22 = true := by decide +kernel

theorem row624_window26 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,3,2,1,5,4],[0,3,2,1,5,4]⟩ (stencil GateBits.models[10]! 1341).kinds (stencil GateBits.models[3]! 624).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1341.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1341).kinds)) beta1betaModes.m624.bad row624_addresses 1087 22 = true := by decide +kernel

theorem row624_window27 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,3,2,1,5,4],[0,3,2,1,5,4]⟩ (stencil GateBits.models[10]! 1341).kinds (stencil GateBits.models[3]! 624).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1341.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1341).kinds)) beta1betaModes.m624.bad row624_addresses 1109 22 = true := by decide +kernel

theorem row624_window28 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,3,2,1,5,4],[0,3,2,1,5,4]⟩ (stencil GateBits.models[10]! 1341).kinds (stencil GateBits.models[3]! 624).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1341.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1341).kinds)) beta1betaModes.m624.bad row624_addresses 1131 21 = true := by decide +kernel

theorem row624_window29 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,3,2,1,5,4],[0,3,2,1,5,4]⟩ (stencil GateBits.models[10]! 1341).kinds (stencil GateBits.models[3]! 624).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1341.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1341).kinds)) beta1betaModes.m624.bad row624_addresses 1152 21 = true := by decide +kernel

theorem row624_window30 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,3,2,1,5,4],[0,3,2,1,5,4]⟩ (stencil GateBits.models[10]! 1341).kinds (stencil GateBits.models[3]! 624).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1341.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1341).kinds)) beta1betaModes.m624.bad row624_addresses 1173 20 = true := by decide +kernel

theorem row624_window31 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,3,2,1,5,4],[0,3,2,1,5,4]⟩ (stencil GateBits.models[10]! 1341).kinds (stencil GateBits.models[3]! 624).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1341.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1341).kinds)) beta1betaModes.m624.bad row624_addresses 1193 20 = true := by decide +kernel

theorem row624_window32 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,3,2,1,5,4],[0,3,2,1,5,4]⟩ (stencil GateBits.models[10]! 1341).kinds (stencil GateBits.models[3]! 624).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1341.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1341).kinds)) beta1betaModes.m624.bad row624_addresses 1213 20 = true := by decide +kernel

theorem row624_window33 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,3,2,1,5,4],[0,3,2,1,5,4]⟩ (stencil GateBits.models[10]! 1341).kinds (stencil GateBits.models[3]! 624).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1341.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1341).kinds)) beta1betaModes.m624.bad row624_addresses 1233 19 = true := by decide +kernel

theorem row624_window34 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,3,2,1,5,4],[0,3,2,1,5,4]⟩ (stencil GateBits.models[10]! 1341).kinds (stencil GateBits.models[3]! 624).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1341.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1341).kinds)) beta1betaModes.m624.bad row624_addresses 1252 5 = true := by decide +kernel

theorem row624 : Transfer.Receipt (stencil GateBits.models[10]! 1341) (stencil GateBits.models[3]! 624)
    (alpha1betaModes.m1341.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1341).kinds)) beta1betaModes.m624.bad := by
  refine ⟨.restore ⟨2,5,3,1⟩,⟨[3,2,0,1,4,0],[0,3,2,1,5,4],[0,3,2,1,5,4]⟩,row624_addresses,by decide +kernel,by decide +kernel,Transfer.checked_windows ?_⟩
  have h := (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join row624_window0 row624_window1) row624_window2) row624_window3) row624_window4) row624_window5) row624_window6) row624_window7) row624_window8) row624_window9) row624_window10) row624_window11) row624_window12) row624_window13) row624_window14) row624_window15) row624_window16) row624_window17) row624_window18) row624_window19) row624_window20) row624_window21) row624_window22) row624_window23) row624_window24) row624_window25) row624_window26) row624_window27) row624_window28) row624_window29) row624_window30) row624_window31) row624_window32) row624_window33) row624_window34)
  rw [row624_length]
  exact h

theorem row746 : Transfer.Receipt (stencil GateBits.models[1]! 397) (stencil GateBits.models[3]! 746)
    alpha1betaModes.m397.bad beta1betaModes.m746.bad :=
  ⟨.restore ⟨0,4,1,0⟩,⟨[1,0,2,3,0,4],[4,0,2,3,1,5],[1,4,2,3,0,5]⟩,(wordBlock 4 15 0x23a9874510ed6bc).toArray,
    by decide +kernel,by decide +kernel,by decide +kernel⟩

end Seven.GateSheet.beta1betaTransfers43
