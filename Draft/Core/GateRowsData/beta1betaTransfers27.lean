module

public import Draft.Core.GateRowsData.alpha1betaModesPart1
public import Draft.Core.GateRowsData.beta1betaModesPart4
public import Draft.Core.GateTransferReceipt

@[expose] public section

/-! # Rule maps and permuted exception indices on the printed elementary gate -/

namespace Seven.GateSheet.beta1betaTransfers27

open GateBits

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def row434_addresses : Array Nat := (wordBlock 11 60 0x4ded3da828e51e9712ea714e49cd3840d81c98530233464e49ca3937f6fe931263490925522a5630c6553aa8552a99cab964cc99d2624d530a65602c17c0f8561ac458ab09ff3ff4a0945c43897defc200401 ++
      wordBlock 11 60 0x4fcac5582d85b2acd5932564cdd5ba3306629a134a835048e51c26d4d8ae55c33d678cfd9f3f27e6fd1f8b41680a1542229450e3dc740880f019432874a494d20a4045a8b1fbbf57ed02a04a8a51690921a6e ++
      wordBlock 11 60 0x46ccb5963ea7d2fa1f3bec7d6cbd973ee7daa7d4f2b756ce2dc638d714e99d2ba4746ea1d3baf75cec5d83b3764ed5da2d25a6f01dfa5b4b48bd173596b0f25e43576acd6dad35d6b8f2de5293524a554a27f ++
      wordBlock 11 60 0x706e09cc39770ae11c3b867ccf95f233b674e75cf39f740e85d139c7368f51e2bb5748fd1f2f45e6bd97aaf85eebe97ca7b4f4b516aa7d4f8d51aabc778cb596bb1762ca4548235468dc9b9a9652eafd5f237 ++
      wordBlock 11 60 0x4d4a754e2e95d0b9d73403809016012eb5d4d29a4b90722d31a5bab758eb5d53a948a911de3bd77ceeddd2754e89dd3b3c5788f0d3ca78496929e6bcc7b4f6dee3dd7bcf7decbd86fedf94da9a56aad1c0b80 ++
      wordBlock 11 60 0x668cd59b337670cc99cad05a2d21a3a2b4548ed1d2574aca85502594b0a8d51231460f05e124648ed91b1b666cada1b3b6a6d2c818fb6f6dcc798eb22642c9191b716e0b35662da5b6cad952cf59cf89f1a6b ++
      wordBlock 11 60 0x510d0da2345684d1946a8c69cd352fa5e57aaf183305608c0dfcbf8610c1d85309618c2da93516a6c4d89315628d7db03616bcd89fe3fd556aa956aac6d8dadb6aaf55cdddbc3796f4dedbe3766fab9572333 ++
      wordBlock 11 60 0x5dcbc9dcbb88170317e2fd5fcbfd803015f6c0932a6461cc3d8830d622f3de724f49ca05403d37a4f45e841081ec6d8d31c7aaf51ebbd658eb1994327652b25642cb594b756f2df5c0b85712dc5c6e69cca89 ++
      wordBlock 11 60 0x1b436c6c0dc1ba3786f89412a2584ba1a4361fc400e71d03a4730ea1d63b0768a91542ac561602c21502a8f11e43cc7a0f61ee3e07a88b1182784f85a0b60780f83c07a1b4372554a8bb5763b776cbbd782f1 ++
      wordBlock 11 60 0x24e790f28b11642d05a8b61662dc5c1983327bcf819a336678cf99c33a7c4f90bf180304610c418a3186185e0be180309a73500b0168cd19c340688d219e34c6a140282508a19b3368518a394428a6d4db0d9 ++
      wordBlock 11 60 0x8e330869b136481102a0640e82104a0329c1f43f1123766f10a21542c85d0c2194263944d09b06c0dd11a2444a8888983a076899138fb30460cc01812dc610c298630e778ef92424a780f09e23c6798f3926 ++
      wordBlock 11 60 0x35e6c0d68790f4848dc9ba0f61f0721760a414cde9be1e05dcb516b39472ce61cd39c73ce491e23e4708e8fe240484911232fc5fc518a4030064b9173328654c919332c65cf61ed3dc7ac9e84408a7dcfc046 ++
      wordBlock 11 60 0x68598b39682d20e41c0fc1fa040088130280540911a2360580b97c2fa770ee8210407a89612d0500a4b898c31a638c799032262c5f0921260680d9022064dc9c1392744ec9e1a434a698d18640ca130269ae ++
      wordBlock 11 60 0x2c8594b11d63ae750ea90a230464ec1d93b476c388721422888590c1742ec5e0bd2004049a93608410c3186214a298188300d4530a68a71506dcdc03206620c421562ae560ac8ee1de568ad95c2ba578af835 ++
      wordBlock 11 60 0xde0901298a2544ac13027172688200411fe4bc981312644cc9a12e3ea7d8659040ea1d89f13f1ae1a03481c03a44088a0e41e8310694929452ca421042241ca81512a454caa15529e881108af16022445163 ++
      wordBlock 11 60 0x3427ccfa1a93546acd60740e6138278660ce414830e01c23887186b0d82644c0821026fce00580b2214431c3388704e10f91f4714e31c7390220438080125b0b691622e02c0600d0145e8bd80e01e748e9870 ++
      wordBlock 11 60 0x3f67f0fc9fa1aa358fe9fe3fe80100a020961288710f41482c3b8784388750f21f0a21404e09d15c2b42b8562104240000100400c8a1152f05e40280600e010e81d107e0f8b7970310624110231221702e9a0 ++
      wordBlock 11 21 0x8d11c4a0948a03d07a41502b11e240ba17518e320648ca05c0bc24049).toArray

theorem row434_length : List.length (alpha1betaModes.m1797.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1797).kinds)) = 1041 := by decide +kernel

theorem row434_window0 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,3,1,2,5,4],[0,2,3,1,5,4]⟩ (stencil GateBits.models[10]! 1797).kinds (stencil GateBits.models[3]! 434).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1797.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1797).kinds)) beta1betaModes.m434.bad row434_addresses 0 100 = true := by decide +kernel

theorem row434_window1 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,3,1,2,5,4],[0,2,3,1,5,4]⟩ (stencil GateBits.models[10]! 1797).kinds (stencil GateBits.models[3]! 434).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1797.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1797).kinds)) beta1betaModes.m434.bad row434_addresses 100 100 = true := by decide +kernel

theorem row434_window2 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,3,1,2,5,4],[0,2,3,1,5,4]⟩ (stencil GateBits.models[10]! 1797).kinds (stencil GateBits.models[3]! 434).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1797.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1797).kinds)) beta1betaModes.m434.bad row434_addresses 200 87 = true := by decide +kernel

theorem row434_window3 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,3,1,2,5,4],[0,2,3,1,5,4]⟩ (stencil GateBits.models[10]! 1797).kinds (stencil GateBits.models[3]! 434).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1797.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1797).kinds)) beta1betaModes.m434.bad row434_addresses 287 70 = true := by decide +kernel

theorem row434_window4 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,3,1,2,5,4],[0,2,3,1,5,4]⟩ (stencil GateBits.models[10]! 1797).kinds (stencil GateBits.models[3]! 434).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1797.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1797).kinds)) beta1betaModes.m434.bad row434_addresses 357 59 = true := by decide +kernel

theorem row434_window5 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,3,1,2,5,4],[0,2,3,1,5,4]⟩ (stencil GateBits.models[10]! 1797).kinds (stencil GateBits.models[3]! 434).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1797.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1797).kinds)) beta1betaModes.m434.bad row434_addresses 416 53 = true := by decide +kernel

theorem row434_window6 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,3,1,2,5,4],[0,2,3,1,5,4]⟩ (stencil GateBits.models[10]! 1797).kinds (stencil GateBits.models[3]! 434).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1797.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1797).kinds)) beta1betaModes.m434.bad row434_addresses 469 48 = true := by decide +kernel

theorem row434_window7 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,3,1,2,5,4],[0,2,3,1,5,4]⟩ (stencil GateBits.models[10]! 1797).kinds (stencil GateBits.models[3]! 434).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1797.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1797).kinds)) beta1betaModes.m434.bad row434_addresses 517 44 = true := by decide +kernel

theorem row434_window8 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,3,1,2,5,4],[0,2,3,1,5,4]⟩ (stencil GateBits.models[10]! 1797).kinds (stencil GateBits.models[3]! 434).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1797.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1797).kinds)) beta1betaModes.m434.bad row434_addresses 561 41 = true := by decide +kernel

theorem row434_window9 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,3,1,2,5,4],[0,2,3,1,5,4]⟩ (stencil GateBits.models[10]! 1797).kinds (stencil GateBits.models[3]! 434).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1797.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1797).kinds)) beta1betaModes.m434.bad row434_addresses 602 39 = true := by decide +kernel

theorem row434_window10 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,3,1,2,5,4],[0,2,3,1,5,4]⟩ (stencil GateBits.models[10]! 1797).kinds (stencil GateBits.models[3]! 434).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1797.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1797).kinds)) beta1betaModes.m434.bad row434_addresses 641 36 = true := by decide +kernel

theorem row434_window11 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,3,1,2,5,4],[0,2,3,1,5,4]⟩ (stencil GateBits.models[10]! 1797).kinds (stencil GateBits.models[3]! 434).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1797.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1797).kinds)) beta1betaModes.m434.bad row434_addresses 677 35 = true := by decide +kernel

theorem row434_window12 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,3,1,2,5,4],[0,2,3,1,5,4]⟩ (stencil GateBits.models[10]! 1797).kinds (stencil GateBits.models[3]! 434).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1797.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1797).kinds)) beta1betaModes.m434.bad row434_addresses 712 33 = true := by decide +kernel

theorem row434_window13 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,3,1,2,5,4],[0,2,3,1,5,4]⟩ (stencil GateBits.models[10]! 1797).kinds (stencil GateBits.models[3]! 434).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1797.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1797).kinds)) beta1betaModes.m434.bad row434_addresses 745 32 = true := by decide +kernel

theorem row434_window14 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,3,1,2,5,4],[0,2,3,1,5,4]⟩ (stencil GateBits.models[10]! 1797).kinds (stencil GateBits.models[3]! 434).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1797.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1797).kinds)) beta1betaModes.m434.bad row434_addresses 777 30 = true := by decide +kernel

theorem row434_window15 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,3,1,2,5,4],[0,2,3,1,5,4]⟩ (stencil GateBits.models[10]! 1797).kinds (stencil GateBits.models[3]! 434).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1797.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1797).kinds)) beta1betaModes.m434.bad row434_addresses 807 29 = true := by decide +kernel

theorem row434_window16 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,3,1,2,5,4],[0,2,3,1,5,4]⟩ (stencil GateBits.models[10]! 1797).kinds (stencil GateBits.models[3]! 434).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1797.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1797).kinds)) beta1betaModes.m434.bad row434_addresses 836 28 = true := by decide +kernel

theorem row434_window17 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,3,1,2,5,4],[0,2,3,1,5,4]⟩ (stencil GateBits.models[10]! 1797).kinds (stencil GateBits.models[3]! 434).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1797.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1797).kinds)) beta1betaModes.m434.bad row434_addresses 864 28 = true := by decide +kernel

theorem row434_window18 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,3,1,2,5,4],[0,2,3,1,5,4]⟩ (stencil GateBits.models[10]! 1797).kinds (stencil GateBits.models[3]! 434).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1797.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1797).kinds)) beta1betaModes.m434.bad row434_addresses 892 27 = true := by decide +kernel

theorem row434_window19 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,3,1,2,5,4],[0,2,3,1,5,4]⟩ (stencil GateBits.models[10]! 1797).kinds (stencil GateBits.models[3]! 434).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1797.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1797).kinds)) beta1betaModes.m434.bad row434_addresses 919 26 = true := by decide +kernel

theorem row434_window20 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,3,1,2,5,4],[0,2,3,1,5,4]⟩ (stencil GateBits.models[10]! 1797).kinds (stencil GateBits.models[3]! 434).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1797.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1797).kinds)) beta1betaModes.m434.bad row434_addresses 945 25 = true := by decide +kernel

theorem row434_window21 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,3,1,2,5,4],[0,2,3,1,5,4]⟩ (stencil GateBits.models[10]! 1797).kinds (stencil GateBits.models[3]! 434).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1797.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1797).kinds)) beta1betaModes.m434.bad row434_addresses 970 25 = true := by decide +kernel

theorem row434_window22 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,3,1,2,5,4],[0,2,3,1,5,4]⟩ (stencil GateBits.models[10]! 1797).kinds (stencil GateBits.models[3]! 434).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1797.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1797).kinds)) beta1betaModes.m434.bad row434_addresses 995 24 = true := by decide +kernel

theorem row434_window23 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,3,1,2,5,4],[0,2,3,1,5,4]⟩ (stencil GateBits.models[10]! 1797).kinds (stencil GateBits.models[3]! 434).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1797.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1797).kinds)) beta1betaModes.m434.bad row434_addresses 1019 22 = true := by decide +kernel

theorem row434 : Transfer.Receipt (stencil GateBits.models[10]! 1797) (stencil GateBits.models[3]! 434)
    (alpha1betaModes.m1797.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1797).kinds)) beta1betaModes.m434.bad := by
  refine ⟨.restore ⟨2,5,3,1⟩,⟨[3,2,0,1,4,0],[0,3,1,2,5,4],[0,2,3,1,5,4]⟩,row434_addresses,by decide +kernel,by decide +kernel,Transfer.checked_windows ?_⟩
  have h := (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join row434_window0 row434_window1) row434_window2) row434_window3) row434_window4) row434_window5) row434_window6) row434_window7) row434_window8) row434_window9) row434_window10) row434_window11) row434_window12) row434_window13) row434_window14) row434_window15) row434_window16) row434_window17) row434_window18) row434_window19) row434_window20) row434_window21) row434_window22) row434_window23)
  rw [row434_length]
  exact h

end Seven.GateSheet.beta1betaTransfers27
