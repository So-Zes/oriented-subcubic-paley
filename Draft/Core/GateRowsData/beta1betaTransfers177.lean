module

public import Draft.Core.GateRowsData.alpha1betaModesPart1
public import Draft.Core.GateRowsData.alpha1betaModesPart5
public import Draft.Core.GateRowsData.alpha1betaModesPart6
public import Draft.Core.GateRowsData.beta1betaModesPart0
public import Draft.Core.GateRowsData.beta1betaModesPart2
public import Draft.Core.GateTransferReceipt

@[expose] public section

/-! # Rule maps and permuted exception indices on the printed elementary gate -/

namespace Seven.GateSheet.beta1betaTransfers177

open GateBits

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def row5148_addresses : Array Nat := (wordBlock 8 60 0x87866d6c85840100919021205d5c757428298f8e5b5a9a9b1f1e6968737267668c8d0d0c98992425808176777e7f13128a8b1a1b96975f5e82836b6a ++
      wordBlock 8 60 0x3736d7d648497d7c0b0a94951d1c59582223656409088889101157561819636271700706929317166f6e05047b7a1415555426276160030279780f0e ++
      wordBlock 8 60 0xa1a04f4eaaab4342b6b73031dfde3c3ddcddb4b5c2c32e2f9f9e4041dadbb2b3d8d94d4cc0c13a3b9d9ca9a84b4abebf2c2dcbca3839b1b02a2bc9c8 ++
      wordBlock 8 48 0xd4d5c5c4e3e23534a7a65352d2d3c7c6d0d13e3fe1e04746a5a4bdbcbbbaaeafb9b85150cdcc3233a3a2adaccfce4544).toArray

theorem row5148_length : List.length alpha1betaModes.m1787.bad = 228 := by decide +kernel

theorem row5148_window0 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[3,0,1,2,4,5],[1,2,3,0,4,5]⟩ (stencil GateBits.models[1]! 1787).kinds (stencil GateBits.models[3]! 5148).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1787.bad beta1betaModes.m5148.bad row5148_addresses 0 100 = true := by decide +kernel

theorem row5148_window1 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[3,0,1,2,4,5],[1,2,3,0,4,5]⟩ (stencil GateBits.models[1]! 1787).kinds (stencil GateBits.models[3]! 5148).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1787.bad beta1betaModes.m5148.bad row5148_addresses 100 100 = true := by decide +kernel

theorem row5148_window2 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[3,0,1,2,4,5],[1,2,3,0,4,5]⟩ (stencil GateBits.models[1]! 1787).kinds (stencil GateBits.models[3]! 5148).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1787.bad beta1betaModes.m5148.bad row5148_addresses 200 28 = true := by decide +kernel

theorem row5148 : Transfer.Receipt (stencil GateBits.models[1]! 1787) (stencil GateBits.models[3]! 5148)
    alpha1betaModes.m1787.bad beta1betaModes.m5148.bad := by
  refine ⟨.restore ⟨0,4,1,0⟩,⟨[1,0,2,3,0,4],[3,0,1,2,4,5],[1,2,3,0,4,5]⟩,row5148_addresses,by decide +kernel,by decide +kernel,Transfer.checked_windows ?_⟩
  have h := (Transfer.window_join (Transfer.window_join row5148_window0 row5148_window1) row5148_window2)
  rw [row5148_length]
  exact h

def row5158_addresses : Array Nat := (wordBlock 11 60 0x5f621042b15628bb176b00606c0980933264bdd7b2c5588318640c724c495752eb59cb3d9c33905c0bd99b3266acd05d8ba5d0ba5662cd636c69aab541e63d1a734d698d3c92123594b2c5c8b82444849a934 ++
      wordBlock 11 60 0x60ecf19e801000ce99d83206621c43030062bc57830460aae55c30d618d69ad8a915029c5312d2584bc9709712cc9d932c95902fc5f13b2744f18cb185ccb9d70ae058eb18951292564e09cb1762cb4168afa ++
      wordBlock 11 60 0x57814c2911923445c8c0fb1f810420107210cf99fb5c6ba300618c218244c8a11622a4148311122442c860f71f040c820030043d47b2ef5dcaed5d0b716c424850ab154224440991304048132b654c758e306 ++
      wordBlock 11 60 0x15a2b0628c41222404e89c1c23887008f11c3706d8da1b237c6f0dd1b0b7d6f348692b4d690610c01542a03706c10c2131362401c032fd5f8230468f91f401402035068c7d8f2bf57c22845b21640d19a3abd ++
      wordBlock 11 60 0x616d01a084f09c1342613f27c4f4a004508828c510bd17826c4d0d51a835c6b0d35b6b68680cf1a43446730f61cbfd7f0cc19a32d84b085b2b60648ca1ce398728e41d43a4740e314a29194b2868ad10578ae ++
      wordBlock 11 60 0xd41c03786e0da1b03480b01424c492c3584b556a2f55e8cb997af35e4cb196ac15803ac762d75ac2d45a0b31642544a0a114015c2b0b11601442803b07411c2309f13cd61ac8090100e41c3506a23b47730a ++
      wordBlock 11 60 0x6481a0338660ca19191b220c61897caf86acd5c2f85e0ba170939280b61681f83e096128418821021642c0490902003f87e0fa1f09011f686d099b3370f61e83cb316601cc390780ee1d83a8740e20f41e06b ++
      wordBlock 11 60 0x540a47e8fe2624c01102804e0981282404608572ae404007c0f01d03843c882dd5b8c458811b2384788e93626e06c0d0191fe400788f26bcd7c0c01702cd49a9b4a69603c0a8140260480881001c3bc78325 ++
      wordBlock 11 60 0x2ae558aa9542a6548a8bfd7f8fb9f6a91520f81ef95029e538a694c296528a4c0c81702a049c738cea1d494828e518a2944286508a0bf17e4ffdff3c678adf9bfba674ef79eeae35c40340610d21c0b41602b ++
      wordBlock 11 60 0x3b0a7d4f1702de5b8b696c2d65a8b4a534a4ac55824d4988d51a243484a754e1682ce598b29642c6588b0bc7790efde0233464e01c09602be578ae95c2b6568ac9ef3dc7ecfd24b494724e41db3b490520158 ++
      wordBlock 11 60 0x7565ccd1a394709c938a704de9b936a733caf49e899946e8d935a6a4d29a133a664d85c9f83ef720e45322634c4994cc38e71e985301714b29612da5a3f88ed1d24748c9ed3d1ed3d8ad55a2b3564a4d491d9 ++
      wordBlock 11 60 0x41a83107be67caa8105a0a7c4f84ba9fe75eeb904a082e881ce71cf4428810fa1e43a88d111eb3d47c4f818c39a730ef9de43886e0740d6f6de9032054ae9592aa5448a9113c2774ec9e4f23b676e9d53a3aa ++
      wordBlock 11 60 0x70e7ccf91e13c0e11c299031ede5bc36f6dcdb5b61d23a6d9db322644e9f53e382706a84e59ca726e48fea1842e8590aa14434864bb3f97f0dddbb19732c79cf31e83d2774ee21242284109bc1784ec5d820e ++
      wordBlock 11 60 0x3626d0d9aab554add5b19a3606bd4ba96506a09f23e382103ccf9a0316628c4988324644e89d0758eb5e1bc4807009c438977c758ebc0180089112b95728fa9f49f73ec7e0fc97d2f87d4fa1d53a878cf1386 ++
      wordBlock 11 60 0x7ace6dcd24935c6b5c5b8a2f2921ce39d31c6a0d39a63586acd51a9502a00bc18d79cf34d29a42eef25e53736e4684d12a9550a9d531bd3786fcdf29552864cdb9b636a6ecdd1b93709fd3f40680af41e79b2 ++
      wordBlock 11 60 0x450a154224f49c8f51e3d37a8ed1dabcb798654ca1813005fcbf3bc77afadf63d97b4945283b3764fa1f3a5f4bc9752e17b2f48fd1f22f45cf5dec37d6f8805011c0382dadb53696d08b5163616c0a1d433d5 ++
      wordBlock 11 60 0x55eab956aac30660952aa4536a6945a8a748e94cf19d512a21ee3db546a894ca98744e8dfbbf680f021d03a133866dbab746e2dc0e21c54608c5b2b646c6d8947a8e73ce7cffa004568a9c6b8c7e6ee9dda29 ++
      wordBlock 11 21 0x3f57e8708e1c0451aa31cc3997f6fe90220330e618c298472ce5ddc3b9).toArray

theorem row5158_length : List.length alpha1betaModes.m1797.bad = 1041 := by decide +kernel

theorem row5158_window0 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[3,0,2,1,4,5],[1,3,2,0,4,5]⟩ (stencil GateBits.models[1]! 1797).kinds (stencil GateBits.models[3]! 5158).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1797.bad beta1betaModes.m5158.bad row5158_addresses 0 100 = true := by decide +kernel

theorem row5158_window1 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[3,0,2,1,4,5],[1,3,2,0,4,5]⟩ (stencil GateBits.models[1]! 1797).kinds (stencil GateBits.models[3]! 5158).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1797.bad beta1betaModes.m5158.bad row5158_addresses 100 100 = true := by decide +kernel

theorem row5158_window2 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[3,0,2,1,4,5],[1,3,2,0,4,5]⟩ (stencil GateBits.models[1]! 1797).kinds (stencil GateBits.models[3]! 5158).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1797.bad beta1betaModes.m5158.bad row5158_addresses 200 87 = true := by decide +kernel

theorem row5158_window3 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[3,0,2,1,4,5],[1,3,2,0,4,5]⟩ (stencil GateBits.models[1]! 1797).kinds (stencil GateBits.models[3]! 5158).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1797.bad beta1betaModes.m5158.bad row5158_addresses 287 70 = true := by decide +kernel

theorem row5158_window4 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[3,0,2,1,4,5],[1,3,2,0,4,5]⟩ (stencil GateBits.models[1]! 1797).kinds (stencil GateBits.models[3]! 5158).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1797.bad beta1betaModes.m5158.bad row5158_addresses 357 59 = true := by decide +kernel

theorem row5158_window5 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[3,0,2,1,4,5],[1,3,2,0,4,5]⟩ (stencil GateBits.models[1]! 1797).kinds (stencil GateBits.models[3]! 5158).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1797.bad beta1betaModes.m5158.bad row5158_addresses 416 53 = true := by decide +kernel

theorem row5158_window6 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[3,0,2,1,4,5],[1,3,2,0,4,5]⟩ (stencil GateBits.models[1]! 1797).kinds (stencil GateBits.models[3]! 5158).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1797.bad beta1betaModes.m5158.bad row5158_addresses 469 48 = true := by decide +kernel

theorem row5158_window7 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[3,0,2,1,4,5],[1,3,2,0,4,5]⟩ (stencil GateBits.models[1]! 1797).kinds (stencil GateBits.models[3]! 5158).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1797.bad beta1betaModes.m5158.bad row5158_addresses 517 44 = true := by decide +kernel

theorem row5158_window8 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[3,0,2,1,4,5],[1,3,2,0,4,5]⟩ (stencil GateBits.models[1]! 1797).kinds (stencil GateBits.models[3]! 5158).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1797.bad beta1betaModes.m5158.bad row5158_addresses 561 41 = true := by decide +kernel

theorem row5158_window9 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[3,0,2,1,4,5],[1,3,2,0,4,5]⟩ (stencil GateBits.models[1]! 1797).kinds (stencil GateBits.models[3]! 5158).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1797.bad beta1betaModes.m5158.bad row5158_addresses 602 39 = true := by decide +kernel

theorem row5158_window10 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[3,0,2,1,4,5],[1,3,2,0,4,5]⟩ (stencil GateBits.models[1]! 1797).kinds (stencil GateBits.models[3]! 5158).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1797.bad beta1betaModes.m5158.bad row5158_addresses 641 36 = true := by decide +kernel

theorem row5158_window11 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[3,0,2,1,4,5],[1,3,2,0,4,5]⟩ (stencil GateBits.models[1]! 1797).kinds (stencil GateBits.models[3]! 5158).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1797.bad beta1betaModes.m5158.bad row5158_addresses 677 35 = true := by decide +kernel

theorem row5158_window12 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[3,0,2,1,4,5],[1,3,2,0,4,5]⟩ (stencil GateBits.models[1]! 1797).kinds (stencil GateBits.models[3]! 5158).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1797.bad beta1betaModes.m5158.bad row5158_addresses 712 33 = true := by decide +kernel

theorem row5158_window13 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[3,0,2,1,4,5],[1,3,2,0,4,5]⟩ (stencil GateBits.models[1]! 1797).kinds (stencil GateBits.models[3]! 5158).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1797.bad beta1betaModes.m5158.bad row5158_addresses 745 32 = true := by decide +kernel

theorem row5158_window14 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[3,0,2,1,4,5],[1,3,2,0,4,5]⟩ (stencil GateBits.models[1]! 1797).kinds (stencil GateBits.models[3]! 5158).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1797.bad beta1betaModes.m5158.bad row5158_addresses 777 30 = true := by decide +kernel

theorem row5158_window15 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[3,0,2,1,4,5],[1,3,2,0,4,5]⟩ (stencil GateBits.models[1]! 1797).kinds (stencil GateBits.models[3]! 5158).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1797.bad beta1betaModes.m5158.bad row5158_addresses 807 29 = true := by decide +kernel

theorem row5158_window16 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[3,0,2,1,4,5],[1,3,2,0,4,5]⟩ (stencil GateBits.models[1]! 1797).kinds (stencil GateBits.models[3]! 5158).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1797.bad beta1betaModes.m5158.bad row5158_addresses 836 28 = true := by decide +kernel

theorem row5158_window17 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[3,0,2,1,4,5],[1,3,2,0,4,5]⟩ (stencil GateBits.models[1]! 1797).kinds (stencil GateBits.models[3]! 5158).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1797.bad beta1betaModes.m5158.bad row5158_addresses 864 28 = true := by decide +kernel

theorem row5158_window18 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[3,0,2,1,4,5],[1,3,2,0,4,5]⟩ (stencil GateBits.models[1]! 1797).kinds (stencil GateBits.models[3]! 5158).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1797.bad beta1betaModes.m5158.bad row5158_addresses 892 27 = true := by decide +kernel

theorem row5158_window19 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[3,0,2,1,4,5],[1,3,2,0,4,5]⟩ (stencil GateBits.models[1]! 1797).kinds (stencil GateBits.models[3]! 5158).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1797.bad beta1betaModes.m5158.bad row5158_addresses 919 26 = true := by decide +kernel

theorem row5158_window20 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[3,0,2,1,4,5],[1,3,2,0,4,5]⟩ (stencil GateBits.models[1]! 1797).kinds (stencil GateBits.models[3]! 5158).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1797.bad beta1betaModes.m5158.bad row5158_addresses 945 25 = true := by decide +kernel

theorem row5158_window21 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[3,0,2,1,4,5],[1,3,2,0,4,5]⟩ (stencil GateBits.models[1]! 1797).kinds (stencil GateBits.models[3]! 5158).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1797.bad beta1betaModes.m5158.bad row5158_addresses 970 25 = true := by decide +kernel

theorem row5158_window22 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[3,0,2,1,4,5],[1,3,2,0,4,5]⟩ (stencil GateBits.models[1]! 1797).kinds (stencil GateBits.models[3]! 5158).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1797.bad beta1betaModes.m5158.bad row5158_addresses 995 24 = true := by decide +kernel

theorem row5158_window23 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[3,0,2,1,4,5],[1,3,2,0,4,5]⟩ (stencil GateBits.models[1]! 1797).kinds (stencil GateBits.models[3]! 5158).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1797.bad beta1betaModes.m5158.bad row5158_addresses 1019 22 = true := by decide +kernel

theorem row5158 : Transfer.Receipt (stencil GateBits.models[1]! 1797) (stencil GateBits.models[3]! 5158)
    alpha1betaModes.m1797.bad beta1betaModes.m5158.bad := by
  refine ⟨.restore ⟨0,4,1,0⟩,⟨[1,0,2,3,0,4],[3,0,2,1,4,5],[1,3,2,0,4,5]⟩,row5158_addresses,by decide +kernel,by decide +kernel,Transfer.checked_windows ?_⟩
  have h := (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join row5158_window0 row5158_window1) row5158_window2) row5158_window3) row5158_window4) row5158_window5) row5158_window6) row5158_window7) row5158_window8) row5158_window9) row5158_window10) row5158_window11) row5158_window12) row5158_window13) row5158_window14) row5158_window15) row5158_window16) row5158_window17) row5158_window18) row5158_window19) row5158_window20) row5158_window21) row5158_window22) row5158_window23)
  rw [row5158_length]
  exact h

def row5166_addresses : Array Nat := (wordBlock 7 60 0x7ef840952a183122413a672e1b371e392a45eba2c45ab15aa6ad19b274f5e3b0814307850e04100063c69320103992e54d162868c ++
      wordBlock 7 60 0xcfc796fe078f9c3bebcd2ab529e1c17ef2247bb6a04372e972d428f8b16ed593064d1bc793a75eddf14e9e54a6cd7a7513255eb73 ++
      wordBlock 7 3 0x19b2e8).toArray

theorem row5166_length : List.length alpha1betaModes.m1789.bad = 123 := by decide +kernel

theorem row5166_window0 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[3,0,1,2,4,5],[1,2,3,0,4,5]⟩ (stencil GateBits.models[1]! 1789).kinds (stencil GateBits.models[3]! 5166).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1789.bad beta1betaModes.m5166.bad row5166_addresses 0 100 = true := by decide +kernel

theorem row5166_window1 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[3,0,1,2,4,5],[1,2,3,0,4,5]⟩ (stencil GateBits.models[1]! 1789).kinds (stencil GateBits.models[3]! 5166).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1789.bad beta1betaModes.m5166.bad row5166_addresses 100 23 = true := by decide +kernel

theorem row5166 : Transfer.Receipt (stencil GateBits.models[1]! 1789) (stencil GateBits.models[3]! 5166)
    alpha1betaModes.m1789.bad beta1betaModes.m5166.bad := by
  refine ⟨.restore ⟨0,4,1,0⟩,⟨[1,0,2,3,0,4],[3,0,1,2,4,5],[1,2,3,0,4,5]⟩,row5166_addresses,by decide +kernel,by decide +kernel,Transfer.checked_windows ?_⟩
  have h := (Transfer.window_join row5166_window0 row5166_window1)
  rw [row5166_length]
  exact h

end Seven.GateSheet.beta1betaTransfers177
