module

public import Draft.Core.GateRowsData.beta1betaModesPart0
public import Draft.Core.GateRowsData.beta1betaModesPart2
public import Draft.Core.GateRowsData.beta1betaModesPart3
public import Draft.Core.GateTransferReceipt

@[expose] public section

/-! # Rule maps and permuted exception indices on the printed elementary gate -/

namespace Seven.GateSheet.beta1betaTransfers146

open GateBits

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def row3918_addresses : Array Nat := (wordBlock 10 60 0xc1f04c1af2bc6d6b5eedbb2eeb6eddb6adcb82e1b9ee2b8ee4b7ae6b7ee5ba6ebba2eab62d9b1ac7b3acfafabfae6b8b32cdaeebab12c5af6bcb52d5b02c2b06c3b22cab26cbb42d2b46d3 ++
      wordBlock 10 60 0xcc732cd73ccfb3dcff29cab0dc3311c430ac2f15c6714c6317c5b1bc6b1cc7709c2312c4f22c931fc8f20c871ec9b25c3f0ebbef0be6fabeefcbfef6bfaf7be2fdbcef4bd701c0f00c0b05 ++
      wordBlock 10 60 0xdf37dd9b6ad9f68daf69d976cdb76edbf44d1750d3f5bd7340d0751d4b42d0f58d5f53d5754d5b59d6b5dd7b46d2f47d3348d274ad3b4dcaf2ccb738ceb39cef27ca333cdf34cbb36cbf30 ++
      wordBlock 10 60 0x4350e4250a4210b4311444d1043d2248515459124451e4751945d1b47d1a4611c4812349127495294ad284992a4b12e4b50641d05d8f64dc371d7f60d8762dcb76dcf77dd375de379deb7b ++
      wordBlock 10 60 0x5695b5a9695795f5815d5716c5ad6d5b963585675956458968599314c9334bd304f53c4d1354d937509405194850d4151d49515444e538555544f93f5314a539505354b53d5154d524e93b ++
      wordBlock 10 60 0x6b19c675ad6b9a0689a4699a168da569da86a5aa6ad735c9715bd705f97f5d5745d9775e17960d8561d8b609846198a621896318d6058063d9164d9563990649945ed7a5f57c5655855957 ++
      wordBlock 10 60 0x791e6725cb721ca765da77de178de0789ce73ddc779db775e8731cd745d3741d2761af6c1b16c9b36d1b56d9c671db76e1bb6e5ba6f1be701c26f5bf705c3711c565998665976699b6799f ++
      wordBlock 10 60 0x85a17892238aa2984a1184e1482a0b87e208320d886228a227842037b5ee7e9f97edfc801ff7adec7f9fd81a077bdf27cdf47d5f67e1f07ddf18260880a017a5ea81205755d7751d6795e7 ++
      wordBlock 10 60 0x986689a6529466b9aa5598e629b26d912438be3090a418f23d8ea3e8ee3f8da338d2358e6388de318ca4091a48916478b22b92a498ba2d92e4d9324e87a0e83e26896188661a8761b8561c ++
      wordBlock 10 60 0xa8aa3ade88a267a9de7b9e2799f27d9fa8aa328ba36719c28ea428fa46749d676a1a859fe80a1281a0a83a1e729ce92a4e5f94e5499e669ba6f96e5c95a5d95e589665e96a649964f94260 ++
      wordBlock 10 60 0x4412098270ac2a0240a0701b0bc130501d0782007c0b03016054210340e0a4280b2a5a9aa7aa6a8aaa98a6694a56abab29aa6eb1ad6b2aceb4ada96a5eadabeaeac29ca769ea7ea0a86a4 ++
      wordBlock 10 60 0x15c591745f184631705e18062144520c0310c8330d434128490f03a0f8400f43b0fc4110c420e03911c4411446120360dc0601c080100500001008030400f0601708c220641a090250b82d ++
      wordBlock 10 60 0x29c741a86b1b06619c681a4711c8731b46e1bc701d87522c8d23c912288c238901ec7c1dc781f880208841f47f204832248821c7a214861e44d1384c12c4f140641945b168531505815456 ++
      wordBlock 10 60 0x2d4b62dcb82e4bd2f0c1308d7360d6330ce348d032ccd344cf2fcbe310c6328c830cc5324c7300d434cd524c9425492258972709e288a02749f28ca12a4aa260992acac26c9a298a4294a8 ++
      wordBlock 10 54 0x368d936cdc374de37ce0384e238ce4394e639ce83a4fa3f0fe400fb3f4ff404f74090440cf83e4f43d4f63a8eb3b0ee3c0f23b4ef3c4f32ccad2b8bb2bcb02c4b22e8b4).toArray

theorem row3918_length : List.length beta1betaModes.m1300.bad = 894 := by decide +kernel

theorem row3918_window0 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 1300).kinds (stencil GateBits.models[3]! 3918).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1300.bad beta1betaModes.m3918.bad row3918_addresses 0 100 = true := by decide +kernel

theorem row3918_window1 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 1300).kinds (stencil GateBits.models[3]! 3918).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1300.bad beta1betaModes.m3918.bad row3918_addresses 100 100 = true := by decide +kernel

theorem row3918_window2 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 1300).kinds (stencil GateBits.models[3]! 3918).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1300.bad beta1betaModes.m3918.bad row3918_addresses 200 87 = true := by decide +kernel

theorem row3918_window3 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 1300).kinds (stencil GateBits.models[3]! 3918).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1300.bad beta1betaModes.m3918.bad row3918_addresses 287 70 = true := by decide +kernel

theorem row3918_window4 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 1300).kinds (stencil GateBits.models[3]! 3918).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1300.bad beta1betaModes.m3918.bad row3918_addresses 357 59 = true := by decide +kernel

theorem row3918_window5 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 1300).kinds (stencil GateBits.models[3]! 3918).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1300.bad beta1betaModes.m3918.bad row3918_addresses 416 53 = true := by decide +kernel

theorem row3918_window6 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 1300).kinds (stencil GateBits.models[3]! 3918).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1300.bad beta1betaModes.m3918.bad row3918_addresses 469 48 = true := by decide +kernel

theorem row3918_window7 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 1300).kinds (stencil GateBits.models[3]! 3918).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1300.bad beta1betaModes.m3918.bad row3918_addresses 517 44 = true := by decide +kernel

theorem row3918_window8 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 1300).kinds (stencil GateBits.models[3]! 3918).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1300.bad beta1betaModes.m3918.bad row3918_addresses 561 41 = true := by decide +kernel

theorem row3918_window9 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 1300).kinds (stencil GateBits.models[3]! 3918).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1300.bad beta1betaModes.m3918.bad row3918_addresses 602 39 = true := by decide +kernel

theorem row3918_window10 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 1300).kinds (stencil GateBits.models[3]! 3918).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1300.bad beta1betaModes.m3918.bad row3918_addresses 641 36 = true := by decide +kernel

theorem row3918_window11 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 1300).kinds (stencil GateBits.models[3]! 3918).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1300.bad beta1betaModes.m3918.bad row3918_addresses 677 35 = true := by decide +kernel

theorem row3918_window12 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 1300).kinds (stencil GateBits.models[3]! 3918).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1300.bad beta1betaModes.m3918.bad row3918_addresses 712 33 = true := by decide +kernel

theorem row3918_window13 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 1300).kinds (stencil GateBits.models[3]! 3918).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1300.bad beta1betaModes.m3918.bad row3918_addresses 745 32 = true := by decide +kernel

theorem row3918_window14 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 1300).kinds (stencil GateBits.models[3]! 3918).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1300.bad beta1betaModes.m3918.bad row3918_addresses 777 30 = true := by decide +kernel

theorem row3918_window15 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 1300).kinds (stencil GateBits.models[3]! 3918).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1300.bad beta1betaModes.m3918.bad row3918_addresses 807 29 = true := by decide +kernel

theorem row3918_window16 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 1300).kinds (stencil GateBits.models[3]! 3918).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1300.bad beta1betaModes.m3918.bad row3918_addresses 836 28 = true := by decide +kernel

theorem row3918_window17 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 1300).kinds (stencil GateBits.models[3]! 3918).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1300.bad beta1betaModes.m3918.bad row3918_addresses 864 28 = true := by decide +kernel

theorem row3918_window18 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 1300).kinds (stencil GateBits.models[3]! 3918).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1300.bad beta1betaModes.m3918.bad row3918_addresses 892 2 = true := by decide +kernel

theorem row3918 : Transfer.Receipt (stencil GateBits.models[3]! 1300) (stencil GateBits.models[3]! 3918)
    beta1betaModes.m1300.bad beta1betaModes.m3918.bad := by
  refine ⟨.reverse,⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩,row3918_addresses,by decide +kernel,by decide +kernel,Transfer.checked_windows ?_⟩
  have h := (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join row3918_window0 row3918_window1) row3918_window2) row3918_window3) row3918_window4) row3918_window5) row3918_window6) row3918_window7) row3918_window8) row3918_window9) row3918_window10) row3918_window11) row3918_window12) row3918_window13) row3918_window14) row3918_window15) row3918_window16) row3918_window17) row3918_window18)
  rw [row3918_length]
  exact h

def row3924_addresses : Array Nat := (wordBlock 10 60 0x96e348d6409064992255951f77e21c86df97ea0f83a0180a0481a038161e875f57da0881e0a8261284e11856108521785a208921f88e21889fb7f1fd7f9ff802258620c82e0d86a1989e26 ++
      wordBlock 10 60 0xa2686a1e6f9ba6b9aa82a0e6c9b6779da85a126098645912288a63a8f23b8f651942308c65394a328ce2a8ae3e8fe4791a4390a4d9324e93e2c8ba2d8be368de5795a388e64b92a599625a ++
      wordBlock 10 60 0xa4a91a42a3a96a4a9a9ba7297a629fa829da7aa7aa296a5699a6aa9aaa94a4e5e97e8aa2e739ca759d25c97680a068ca3a8da3e689a67a9ee6398a719c27e9fe7c9f6679926599a799e288 ++
      wordBlock 10 60 0xbcef2bbaefbd2f5abaadb3ed1b42d2adeb8b22c7ab2abb4ed4b56d6ac6b2b06c2b5ed8b66daad6b6aceb4b1ac3b12c5b36ceb76deb26caae6bab32cbaf6beaeebcb6edcac2afb02bfa86a2 ++
      wordBlock 10 60 0x160571805f1705b1645a1745e18462bff00c0702c3f10beefcbeb03c1704c1b09c2b07c230bc3311c4afdbfb0dc3b13c52f1bc2f6bdee0b86dfb8ae4b8ee5b9ae7baaebba2e9be2f9bb2ed ++
      wordBlock 10 60 0x27ca026c9c284a228ca42248a22c8c2348e23c902449224c942549621c8820c8421486204821f87d1fc801d0731e0771d4761ec7c1e47a1c06f1b46e1c4721b06b194661a0671a86918c64 ++
      wordBlock 10 60 0x30cc433cd02ccb4314c629ca8344d22d4b634cd42a4aa2dcb8294a631cc82bcb02fcc0324ca2acac2e4ba304c22f0bd2f8bb2b4ae2c4b2354d632ccc338cd360da364d725c982649a2749e ++
      wordBlock 10 60 0x4290d42d0e4310f440ff44d144010641d03425084751e4451247d204091c46cdb374de3acef3c0f53d8df380ec384e2390e33dcfa3e0fb3e4dc394e63c8f139ce83a8e93b8f33d0fc3f4ed ++
      wordBlock 10 60 0x4d126495465154c5414b53d4e535354d9384dd525452849d575593f5012b4b1234912e4c12d4bd49529535515556d5a51d48561594a9294e53a4f13b4f53e45516461173f9044151946901 ++
      wordBlock 10 60 0x6499364191669aa6a59765987661996b9ad6adac5a1675c16f5c9715755c5b16b5e9795796e5b55f5916658d65589785dd7e5f561581745cd7b5f1765d5695a922485445054250d324c533 ++
      wordBlock 10 60 0x769dd779cc735d7761d9739ef7c1df781f17c9f37d1805fdb36d1b16d5b26d98f639a6695a869d85619886259c66d816098b6318d629a067d9d679af6c19565183611a2691a168db76e1b9 ++
      wordBlock 10 60 0x540a02c1204c170581802400004030100601c0502002701c16e9bb709c470dc5785e278de476ddc6f9bf719c773dd0745d3749d479de8795e6721c97a5ea755d66f1bd7aded7b1ee729cb ++
      wordBlock 10 60 0x1384a124451184c12c47120431103e0f43c0ec340d4360dc390e8411083f100330e0320c42c0ac2f0c0290a82e0b42208c250981e07c1a06c1c0742809c20084240640e03c100440c03414 ++
      wordBlock 10 9 0x4f1405114855158531504d).toArray

theorem row3924_length : List.length beta1betaModes.m1306.bad = 789 := by decide +kernel

theorem row3924_window0 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 1306).kinds (stencil GateBits.models[3]! 3924).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1306.bad beta1betaModes.m3924.bad row3924_addresses 0 100 = true := by decide +kernel

theorem row3924_window1 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 1306).kinds (stencil GateBits.models[3]! 3924).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1306.bad beta1betaModes.m3924.bad row3924_addresses 100 100 = true := by decide +kernel

theorem row3924_window2 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 1306).kinds (stencil GateBits.models[3]! 3924).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1306.bad beta1betaModes.m3924.bad row3924_addresses 200 87 = true := by decide +kernel

theorem row3924_window3 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 1306).kinds (stencil GateBits.models[3]! 3924).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1306.bad beta1betaModes.m3924.bad row3924_addresses 287 70 = true := by decide +kernel

theorem row3924_window4 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 1306).kinds (stencil GateBits.models[3]! 3924).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1306.bad beta1betaModes.m3924.bad row3924_addresses 357 59 = true := by decide +kernel

theorem row3924_window5 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 1306).kinds (stencil GateBits.models[3]! 3924).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1306.bad beta1betaModes.m3924.bad row3924_addresses 416 53 = true := by decide +kernel

theorem row3924_window6 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 1306).kinds (stencil GateBits.models[3]! 3924).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1306.bad beta1betaModes.m3924.bad row3924_addresses 469 48 = true := by decide +kernel

theorem row3924_window7 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 1306).kinds (stencil GateBits.models[3]! 3924).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1306.bad beta1betaModes.m3924.bad row3924_addresses 517 44 = true := by decide +kernel

theorem row3924_window8 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 1306).kinds (stencil GateBits.models[3]! 3924).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1306.bad beta1betaModes.m3924.bad row3924_addresses 561 41 = true := by decide +kernel

theorem row3924_window9 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 1306).kinds (stencil GateBits.models[3]! 3924).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1306.bad beta1betaModes.m3924.bad row3924_addresses 602 39 = true := by decide +kernel

theorem row3924_window10 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 1306).kinds (stencil GateBits.models[3]! 3924).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1306.bad beta1betaModes.m3924.bad row3924_addresses 641 36 = true := by decide +kernel

theorem row3924_window11 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 1306).kinds (stencil GateBits.models[3]! 3924).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1306.bad beta1betaModes.m3924.bad row3924_addresses 677 35 = true := by decide +kernel

theorem row3924_window12 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 1306).kinds (stencil GateBits.models[3]! 3924).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1306.bad beta1betaModes.m3924.bad row3924_addresses 712 33 = true := by decide +kernel

theorem row3924_window13 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 1306).kinds (stencil GateBits.models[3]! 3924).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1306.bad beta1betaModes.m3924.bad row3924_addresses 745 32 = true := by decide +kernel

theorem row3924_window14 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 1306).kinds (stencil GateBits.models[3]! 3924).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1306.bad beta1betaModes.m3924.bad row3924_addresses 777 12 = true := by decide +kernel

theorem row3924 : Transfer.Receipt (stencil GateBits.models[3]! 1306) (stencil GateBits.models[3]! 3924)
    beta1betaModes.m1306.bad beta1betaModes.m3924.bad := by
  refine ⟨.reverse,⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩,row3924_addresses,by decide +kernel,by decide +kernel,Transfer.checked_windows ?_⟩
  have h := (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join row3924_window0 row3924_window1) row3924_window2) row3924_window3) row3924_window4) row3924_window5) row3924_window6) row3924_window7) row3924_window8) row3924_window9) row3924_window10) row3924_window11) row3924_window12) row3924_window13) row3924_window14)
  rw [row3924_length]
  exact h

end Seven.GateSheet.beta1betaTransfers146
