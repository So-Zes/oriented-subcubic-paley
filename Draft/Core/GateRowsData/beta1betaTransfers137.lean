module

public import Draft.Core.GateRowsData.beta1betaModesPart0
public import Draft.Core.GateTransferReceipt

@[expose] public section

/-! # Rule maps and permuted exception indices on the printed elementary gate -/

namespace Seven.GateSheet.beta1betaTransfers137

open GateBits

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def row3744_addresses : Array Nat := (wordBlock 10 60 0xbbaefb2ecab22c9b36cca9aa7aaeaaad2b5ae6b7aeebdae2b6aeabcafebeab6acb02c2b1ac4b06c3b1ec5aa6a8abaafac2b1aceb2a86a0a96a4a8aa3a6a9ba729da7a9fa5295a5a97a6299 ++
      wordBlock 10 60 0xbcaf3c0b03bd2f5be2fabf2febe6fbbf6ffc1305c1b08c2b0cc1f09c2f0dc4311c3b0fb52d6b62dab56d7b66dbb72ddb7adfb3acfb42d1b82e1b8ae4b9ae8b8ee5b9ee9b4ad3baaebbb2ed ++
      wordBlock 10 60 0x519445214a5154351d494a92c4a52b501424fd414b92f4c12d4d1364cd354f13b4e53a4751e4891f48d204912145915449114611742d0c469194711b4350e4511343d10bc2f1bdaf7c0301 ++
      wordBlock 10 60 0x5f98b6358c5415253d515796057d5d595665cd74591635856259d695a16a5d5765e1775314b5b96c5c9705b56b5c56f5394d5515654d555615c5695955d5b4c9314dd384952649d284f93d ++
      wordBlock 10 60 0x6f59665dab6a9ad6b19c675a3695a969da2691a8699ae6c1af6c5be6fdc070594655986699966db56cdb76d1b26d9906459264d7a5f1795ed7f605806098f639846198a621836158961d7d ++
      wordBlock 10 60 0x7b5ef7c5ec7b9f07c9e97a9e1789f47cdf5775df779e078de5791e67d9f7729cb709c3741d1749c8725c4719c571dcd73dcc739d474dd575dd976dd6761da7719e6819f685b96edb86e9bc ++
      wordBlock 10 60 0x8d2328b62f8ce318621b872368d61e876388de22882268922187e2588e278a22a8a5ff802028060883df880e098421184e127e6048160a82e0d832147ea0e855fb7f1fd7fa0681de77a1eb ++
      wordBlock 10 60 0x9d2729be719d6739ea7b9aa6b9866297e5e9825c976449165394a4691e398ea3e8fe4b9264f9364a9224e9323b906409425190a439525696a589565796e598f23d8b22b85e168661a8ba30 ++
      wordBlock 10 60 0x980902c080281204c200842209023094290a0140581505c1906291a368ea4a93a3e90a2e8ca2289a2a86a1e7c9fa82a027d9fe83a0665a12859a6689da7798e649b26d9e27999a679ba70 ++
      wordBlock 10 60 0x15c5514850158541284b0c8360d0330c4350e03a0e4370a82d0bc2e0c03c0ec4511847120400f8441083f0f4431042b0b0000040d03c0c0381a06c0200c100441d07c1c078040180501c27 ++
      wordBlock 10 60 0x2389023c912487424c6b1a8731d4761e8792007f204821b06d1b8781dc7c1f87b1f48420c86214681a46f1c4701c86619c5d16c5f1705a1786118c60188491304e1344f164581906514c51 ++
      wordBlock 10 60 0x334d9368d7360c430cc5374de36cdc2ccb42e8bc2ecbd31cc9318c8250a02749e27ca82a8a72a4a428c9626897260952649c26ca2284ad2acb12bcae2b0b22c0a62948921c8b2348a2208c ++
      wordBlock 10 60 0x3d0f63fd0240d04414e73a0e93dcf83e4fa37ce03a9004050641d084250a384e238ce5390e63aced3b0ee3ecfc3f4fe2d4b62e0b9308ca330cb344cf34cd5348d0350d62dcbe2fcc1300ce ++
      wordBlock 10 6 0x3bcf13ccf53c0f2).toArray

theorem row3744_length : List.length beta1betaModes.m2772.bad = 786 := by decide +kernel

theorem row3744_window0 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩ (stencil GateBits.models[3]! 2772).kinds (stencil GateBits.models[3]! 3744).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m2772.bad beta1betaModes.m3744.bad row3744_addresses 0 100 = true := by decide +kernel

theorem row3744_window1 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩ (stencil GateBits.models[3]! 2772).kinds (stencil GateBits.models[3]! 3744).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m2772.bad beta1betaModes.m3744.bad row3744_addresses 100 100 = true := by decide +kernel

theorem row3744_window2 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩ (stencil GateBits.models[3]! 2772).kinds (stencil GateBits.models[3]! 3744).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m2772.bad beta1betaModes.m3744.bad row3744_addresses 200 87 = true := by decide +kernel

theorem row3744_window3 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩ (stencil GateBits.models[3]! 2772).kinds (stencil GateBits.models[3]! 3744).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m2772.bad beta1betaModes.m3744.bad row3744_addresses 287 70 = true := by decide +kernel

theorem row3744_window4 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩ (stencil GateBits.models[3]! 2772).kinds (stencil GateBits.models[3]! 3744).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m2772.bad beta1betaModes.m3744.bad row3744_addresses 357 59 = true := by decide +kernel

theorem row3744_window5 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩ (stencil GateBits.models[3]! 2772).kinds (stencil GateBits.models[3]! 3744).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m2772.bad beta1betaModes.m3744.bad row3744_addresses 416 53 = true := by decide +kernel

theorem row3744_window6 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩ (stencil GateBits.models[3]! 2772).kinds (stencil GateBits.models[3]! 3744).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m2772.bad beta1betaModes.m3744.bad row3744_addresses 469 48 = true := by decide +kernel

theorem row3744_window7 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩ (stencil GateBits.models[3]! 2772).kinds (stencil GateBits.models[3]! 3744).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m2772.bad beta1betaModes.m3744.bad row3744_addresses 517 44 = true := by decide +kernel

theorem row3744_window8 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩ (stencil GateBits.models[3]! 2772).kinds (stencil GateBits.models[3]! 3744).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m2772.bad beta1betaModes.m3744.bad row3744_addresses 561 41 = true := by decide +kernel

theorem row3744_window9 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩ (stencil GateBits.models[3]! 2772).kinds (stencil GateBits.models[3]! 3744).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m2772.bad beta1betaModes.m3744.bad row3744_addresses 602 39 = true := by decide +kernel

theorem row3744_window10 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩ (stencil GateBits.models[3]! 2772).kinds (stencil GateBits.models[3]! 3744).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m2772.bad beta1betaModes.m3744.bad row3744_addresses 641 36 = true := by decide +kernel

theorem row3744_window11 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩ (stencil GateBits.models[3]! 2772).kinds (stencil GateBits.models[3]! 3744).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m2772.bad beta1betaModes.m3744.bad row3744_addresses 677 35 = true := by decide +kernel

theorem row3744_window12 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩ (stencil GateBits.models[3]! 2772).kinds (stencil GateBits.models[3]! 3744).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m2772.bad beta1betaModes.m3744.bad row3744_addresses 712 33 = true := by decide +kernel

theorem row3744_window13 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩ (stencil GateBits.models[3]! 2772).kinds (stencil GateBits.models[3]! 3744).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m2772.bad beta1betaModes.m3744.bad row3744_addresses 745 32 = true := by decide +kernel

theorem row3744_window14 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩ (stencil GateBits.models[3]! 2772).kinds (stencil GateBits.models[3]! 3744).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m2772.bad beta1betaModes.m3744.bad row3744_addresses 777 9 = true := by decide +kernel

theorem row3744 : Transfer.Receipt (stencil GateBits.models[3]! 2772) (stencil GateBits.models[3]! 3744)
    beta1betaModes.m2772.bad beta1betaModes.m3744.bad := by
  refine ⟨.reverse,⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩,row3744_addresses,by decide +kernel,by decide +kernel,Transfer.checked_windows ?_⟩
  have h := (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join row3744_window0 row3744_window1) row3744_window2) row3744_window3) row3744_window4) row3744_window5) row3744_window6) row3744_window7) row3744_window8) row3744_window9) row3744_window10) row3744_window11) row3744_window12) row3744_window13) row3744_window14)
  rw [row3744_length]
  exact h

end Seven.GateSheet.beta1betaTransfers137
