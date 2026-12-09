module

public import Draft.Core.GateRowsData.alpha1betaModesPart0
public import Draft.Core.GateRowsData.alpha1betaModesPart1
public import Draft.Core.GateRowsData.alpha1betaModesPart3
public import Draft.Core.GateRowsData.alpha1betaModesPart5
public import Draft.Core.GateRowsData.alpha1betaModesPart6
public import Draft.Core.GateRowsData.beta1betaModesPart2
public import Draft.Core.GateRowsData.beta1betaModesPart3
public import Draft.Core.GateRowsData.beta1betaModesPart4
public import Draft.Core.GateTransferReceipt

@[expose] public section

/-! # Rule maps and permuted exception indices on the printed elementary gate -/

namespace Seven.GateSheet.beta1betaTransfers33

open GateBits

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem row508 : Transfer.Receipt (stencil GateBits.models[10]! 599) (stencil GateBits.models[3]! 508)
    (alpha1betaModes.m599.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 599).kinds)) beta1betaModes.m508.bad :=
  ⟨.restore ⟨2,5,3,1⟩,⟨[3,2,0,1,4,0],[0,4,2,3,1,5],[0,4,2,3,1,5]⟩,(wordBlock 7 60 0x630a464d342fa8a23d518534995a6c46067a6cdb9483a0beebd99f3f6b753388cd26e0e5b35ef58b63ea611252773b7bf3c4795bd ++
      wordBlock 7 60 0xe182051220103140008b2ceaa0c77561dc9c350f5795a2cf208bb15366aba39239770396091db296dcb26bf8993e832e3e9330a4).toArray,
    by decide +kernel,by decide +kernel,by decide +kernel⟩

def row518_addresses : Array Nat := (wordBlock 8 60 0x954c2b51872c2d882e5e896b555f7565562f9d9c48491c1d9e8f9f92933c668a6820979698679a3d993ea2a3264372451ea4a6a544a827a728244d3a ++
      wordBlock 8 60 0x21228d18198e32366e4a6071696140374b7b627c595aa9aa52735354743b78773031791a1b7a9b7d7e4e5b707f81805d834f825c1f50a057a1414294 ++
      wordBlock 8 51 0xa070c0d050b0e0f1002110908121314011516001704060323903f91336c34356d252938466f6a4786582a39636484858c8b76).toArray

theorem row518_length : List.length (alpha1betaModes.m609.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 609).kinds)) = 171 := by decide +kernel

theorem row518_window0 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,4,1,3,2,5],[0,2,4,3,1,5]⟩ (stencil GateBits.models[10]! 609).kinds (stencil GateBits.models[3]! 518).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m609.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 609).kinds)) beta1betaModes.m518.bad row518_addresses 0 100 = true := by decide +kernel

theorem row518_window1 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,4,1,3,2,5],[0,2,4,3,1,5]⟩ (stencil GateBits.models[10]! 609).kinds (stencil GateBits.models[3]! 518).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m609.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 609).kinds)) beta1betaModes.m518.bad row518_addresses 100 71 = true := by decide +kernel

theorem row518 : Transfer.Receipt (stencil GateBits.models[10]! 609) (stencil GateBits.models[3]! 518)
    (alpha1betaModes.m609.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 609).kinds)) beta1betaModes.m518.bad := by
  refine ⟨.restore ⟨2,5,3,1⟩,⟨[3,2,0,1,4,0],[0,4,1,3,2,5],[0,2,4,3,1,5]⟩,row518_addresses,by decide +kernel,by decide +kernel,Transfer.checked_windows ?_⟩
  have h := (Transfer.window_join row518_window0 row518_window1)
  rw [row518_length]
  exact h

def row520_addresses : Array Nat := (wordBlock 8 60 0x8c873246526667822733687b7c28537d4748426176130d1b414344457778797a80151a1c1d811862636465190e858610110c148a160f8b1712512631 ++
      wordBlock 8 60 0x577e5654552009834a4c2a21232b696e3f2c406a6d6f3e707f0a6b6c3d883c4e22242e2d4f595f5a5b747550735c5d5e607284710b892f25301e2949 ++
      wordBlock 8 21 0x306000107040208051f35394b4d3458363a3b3738).toArray

theorem row520_length : List.length (alpha1betaModes.m633.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 633).kinds)) = 141 := by decide +kernel

theorem row520_window0 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,4,1,3,2,5],[0,2,4,3,1,5]⟩ (stencil GateBits.models[10]! 633).kinds (stencil GateBits.models[3]! 520).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m633.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 633).kinds)) beta1betaModes.m520.bad row520_addresses 0 100 = true := by decide +kernel

theorem row520_window1 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,4,1,3,2,5],[0,2,4,3,1,5]⟩ (stencil GateBits.models[10]! 633).kinds (stencil GateBits.models[3]! 520).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m633.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 633).kinds)) beta1betaModes.m520.bad row520_addresses 100 41 = true := by decide +kernel

theorem row520 : Transfer.Receipt (stencil GateBits.models[10]! 633) (stencil GateBits.models[3]! 520)
    (alpha1betaModes.m633.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 633).kinds)) beta1betaModes.m520.bad := by
  refine ⟨.restore ⟨2,5,3,1⟩,⟨[3,2,0,1,4,0],[0,4,1,3,2,5],[0,2,4,3,1,5]⟩,row520_addresses,by decide +kernel,by decide +kernel,Transfer.checked_windows ?_⟩
  have h := (Transfer.window_join row520_window0 row520_window1)
  rw [row520_length]
  exact h

def row524_addresses : Array Nat := (wordBlock 8 60 0x5b7a244c272a2d1b585a5c5d826b5e5f56671f602225286d8a2b2e1c6320232646292c49902f1d323a4f333b50343c51353d52363e53373f5431394e ++
      wordBlock 8 60 0x4a7f808d81618c6f7085724b62848e4d777b7d7e7374797555647886887c3883878f9189308b9241715742444547484066436876696a6c6e651e5921 ++
      wordBlock 8 27 0x18131512070616140d0c100f04080a110b17010e0519021a000309).toArray

theorem row524_length : List.length (alpha1betaModes.m583.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 583).kinds)) = 147 := by decide +kernel

theorem row524_window0 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,4,2,1,3,5],[0,3,2,4,1,5]⟩ (stencil GateBits.models[10]! 583).kinds (stencil GateBits.models[3]! 524).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m583.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 583).kinds)) beta1betaModes.m524.bad row524_addresses 0 100 = true := by decide +kernel

theorem row524_window1 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,4,2,1,3,5],[0,3,2,4,1,5]⟩ (stencil GateBits.models[10]! 583).kinds (stencil GateBits.models[3]! 524).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m583.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 583).kinds)) beta1betaModes.m524.bad row524_addresses 100 47 = true := by decide +kernel

theorem row524 : Transfer.Receipt (stencil GateBits.models[10]! 583) (stencil GateBits.models[3]! 524)
    (alpha1betaModes.m583.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 583).kinds)) beta1betaModes.m524.bad := by
  refine ⟨.restore ⟨2,5,3,1⟩,⟨[3,2,0,1,4,0],[0,4,2,1,3,5],[0,3,2,4,1,5]⟩,row524_addresses,by decide +kernel,by decide +kernel,Transfer.checked_windows ?_⟩
  have h := (Transfer.window_join row524_window0 row524_window1)
  rw [row524_length]
  exact h

def row526_addresses : Array Nat := (wordBlock 10 60 0x4a1294ad24ef182b7b8c60d7c5f57e5fd806057b6158661d886298c611b463d8e6359164b438478f84ae282e0c8360e83e1082a14856178661a86e134c23f4bd2e4c5339aa1f87a1d88622 ++
      wordBlock 10 60 0xb9eec72684711c3731cd3969bc330a390df39ce9c95e077dde789e3d5d55acb525414f561595737c56d5a5795f3f3a93ecfa3f4ffc0ee5d3922b6bb948f424711d4791f4812146d2549927 ++
      wordBlock 10 60 0x6a6038d25f2a6f8c5b3fd8789eded7aeebc8b08bbbb31af48f2392c31209936f0bcafbbf4c15e78a810952609b278a1290922b4b02d4b82f4c24697a6aa058d6602aaf9c5f40d8b8bee2d8 ++
      wordBlock 10 60 0x7ff87b51705d2005d6d545d766a2018ce5e2a2f7c573dd8388edad65ddeca368e66c85c17a4a3c8d2318b700cb4df0ec4319c6cbb80b3e4609425c9a274a028c912b0af2d0b72f0c046578 ++
      wordBlock 10 60 0xd7f86ed6d250fa3511cadba8c51546722a689f4fad7a63b0ed3e4f53dcf63e22aadab8ae6b7aeb30821be91e48926398ea3b8f23d8fa3890a4491a4a92e4c9027535f987f9715cad3eb973 ++
      wordBlock 10 60 0x7f231970a6bd713cef5ee17b3b411244ed145161a8ea495087d437aa9489220c3861969cf59d6f64d98b2457b45b893258992709f288902acae2ccb62e8bf4596f69dfd8ca5d29ef6c533c ++
      wordBlock 10 60 0xc89ce745dd765db769dc94a9fa7aa1a82a2de4f1cbcf255ba7ad0f33d1546eccaf119590e6e9be709926599a679a26998e6d9c6729d2779e26b43b3643d6aecace5ad10b3d0d5b1115b5a6 ++
      wordBlock 10 60 0x38eb3682ed6d9b76e1ae6bdb06c5b26cdad6e5ba6f1bd6fdc26d6413474d4da6c425f5b29f6e050a7df39b2df442d69695f88c25b296f4c4b3ad7784ec6cc7e5fa431fbb3501a2e4fc129d ++
      wordBlock 10 60 0xdacd6e5d00ea965b1d66ead64b1bac59ec868bad68dab421a4d73b05a2c936549794be7b7372c562e08b940bafa176d4e93b51d3f5014150999a1a87a2289a2ba275778399d6c8e9c75dd8 ++
      wordBlock 10 60 0xe49f05837ddf9f1b0defb0a58dfe599856396af3e0f807cac47cec5360dee6b9f4fa80a0679e7a7f93ba0a0a7ae86833899d741d4a699ee9553ef935da8d2e4790e4cd4e54d3e527635796 ++
      wordBlock 10 60 0xd45e9dee374b6e3e3ae1c7b1fc834485ae464e20d635ad8f65db1c7a594853a90dc37574e97dd295a4776a6226dde993ad52958f0ac6576530133346d174833b4a33749c08cfd2e453434c ++
      wordBlock 10 60 0xef4c7f07c581f1c31bc07071d323c2327c3d1f32412bf415ebccd03afa2d8bb348d9ee8bf11ce33541ac041ec13767d4e5c6891cb4f67ea53068a30753308dbf719448694f7353772c25e1 ++
      wordBlock 10 60 0x66b9d3739cbaf0b52eaa7a0ea5465555ceeaad5dea3bbb76ffb7efec038db81896426287134c370fc631a4e1c588d3c9f225c84e1ca32c3beadab9e47aaa7caeac67ea8cb6afcbab0317bf ++
      wordBlock 10 60 0x2c0c0380d12832b98daa494a3819c73ce874a93c92a968753d51e6d5756c9b278a48a8af2a79f293fadbd06d9d9f69da3bab712a6b2064c997bbef1beafcba27bba65036eeae679b66084 ++
      wordBlock 10 60 0x164071986d1c8781f48218424094460dc40104431085a144471bc70014740e0390e83b1580f07c2f0f83f12458018651a8711dc7c204600f03d1705b1745f0685406c1c0781d15c350282b ++
      wordBlock 10 60 0xd8011ac6c064090a848154291fc80010631304b1344e0441204c1414017060280d0451485e020681b8731e47e20c620541614c7a1ec021a42d0b02e0c0200842208c310402609c331104f ++
      wordBlock 10 6 0xc751d80019067).toArray

theorem row526_length : List.length (alpha1betaModes.m607.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 607).kinds)) = 966 := by decide +kernel

theorem row526_window0 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,5,2,4,1,3,6],[0,4,2,5,3,1,6]⟩ (stencil GateBits.models[10]! 607).kinds (stencil GateBits.models[3]! 526).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m607.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 607).kinds)) beta1betaModes.m526.bad row526_addresses 0 100 = true := by decide +kernel

theorem row526_window1 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,5,2,4,1,3,6],[0,4,2,5,3,1,6]⟩ (stencil GateBits.models[10]! 607).kinds (stencil GateBits.models[3]! 526).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m607.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 607).kinds)) beta1betaModes.m526.bad row526_addresses 100 100 = true := by decide +kernel

theorem row526_window2 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,5,2,4,1,3,6],[0,4,2,5,3,1,6]⟩ (stencil GateBits.models[10]! 607).kinds (stencil GateBits.models[3]! 526).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m607.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 607).kinds)) beta1betaModes.m526.bad row526_addresses 200 87 = true := by decide +kernel

theorem row526_window3 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,5,2,4,1,3,6],[0,4,2,5,3,1,6]⟩ (stencil GateBits.models[10]! 607).kinds (stencil GateBits.models[3]! 526).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m607.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 607).kinds)) beta1betaModes.m526.bad row526_addresses 287 70 = true := by decide +kernel

theorem row526_window4 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,5,2,4,1,3,6],[0,4,2,5,3,1,6]⟩ (stencil GateBits.models[10]! 607).kinds (stencil GateBits.models[3]! 526).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m607.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 607).kinds)) beta1betaModes.m526.bad row526_addresses 357 59 = true := by decide +kernel

theorem row526_window5 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,5,2,4,1,3,6],[0,4,2,5,3,1,6]⟩ (stencil GateBits.models[10]! 607).kinds (stencil GateBits.models[3]! 526).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m607.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 607).kinds)) beta1betaModes.m526.bad row526_addresses 416 53 = true := by decide +kernel

theorem row526_window6 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,5,2,4,1,3,6],[0,4,2,5,3,1,6]⟩ (stencil GateBits.models[10]! 607).kinds (stencil GateBits.models[3]! 526).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m607.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 607).kinds)) beta1betaModes.m526.bad row526_addresses 469 48 = true := by decide +kernel

theorem row526_window7 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,5,2,4,1,3,6],[0,4,2,5,3,1,6]⟩ (stencil GateBits.models[10]! 607).kinds (stencil GateBits.models[3]! 526).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m607.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 607).kinds)) beta1betaModes.m526.bad row526_addresses 517 44 = true := by decide +kernel

theorem row526_window8 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,5,2,4,1,3,6],[0,4,2,5,3,1,6]⟩ (stencil GateBits.models[10]! 607).kinds (stencil GateBits.models[3]! 526).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m607.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 607).kinds)) beta1betaModes.m526.bad row526_addresses 561 41 = true := by decide +kernel

theorem row526_window9 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,5,2,4,1,3,6],[0,4,2,5,3,1,6]⟩ (stencil GateBits.models[10]! 607).kinds (stencil GateBits.models[3]! 526).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m607.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 607).kinds)) beta1betaModes.m526.bad row526_addresses 602 39 = true := by decide +kernel

theorem row526_window10 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,5,2,4,1,3,6],[0,4,2,5,3,1,6]⟩ (stencil GateBits.models[10]! 607).kinds (stencil GateBits.models[3]! 526).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m607.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 607).kinds)) beta1betaModes.m526.bad row526_addresses 641 36 = true := by decide +kernel

theorem row526_window11 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,5,2,4,1,3,6],[0,4,2,5,3,1,6]⟩ (stencil GateBits.models[10]! 607).kinds (stencil GateBits.models[3]! 526).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m607.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 607).kinds)) beta1betaModes.m526.bad row526_addresses 677 35 = true := by decide +kernel

theorem row526_window12 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,5,2,4,1,3,6],[0,4,2,5,3,1,6]⟩ (stencil GateBits.models[10]! 607).kinds (stencil GateBits.models[3]! 526).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m607.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 607).kinds)) beta1betaModes.m526.bad row526_addresses 712 33 = true := by decide +kernel

theorem row526_window13 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,5,2,4,1,3,6],[0,4,2,5,3,1,6]⟩ (stencil GateBits.models[10]! 607).kinds (stencil GateBits.models[3]! 526).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m607.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 607).kinds)) beta1betaModes.m526.bad row526_addresses 745 32 = true := by decide +kernel

theorem row526_window14 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,5,2,4,1,3,6],[0,4,2,5,3,1,6]⟩ (stencil GateBits.models[10]! 607).kinds (stencil GateBits.models[3]! 526).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m607.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 607).kinds)) beta1betaModes.m526.bad row526_addresses 777 30 = true := by decide +kernel

theorem row526_window15 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,5,2,4,1,3,6],[0,4,2,5,3,1,6]⟩ (stencil GateBits.models[10]! 607).kinds (stencil GateBits.models[3]! 526).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m607.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 607).kinds)) beta1betaModes.m526.bad row526_addresses 807 29 = true := by decide +kernel

theorem row526_window16 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,5,2,4,1,3,6],[0,4,2,5,3,1,6]⟩ (stencil GateBits.models[10]! 607).kinds (stencil GateBits.models[3]! 526).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m607.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 607).kinds)) beta1betaModes.m526.bad row526_addresses 836 28 = true := by decide +kernel

theorem row526_window17 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,5,2,4,1,3,6],[0,4,2,5,3,1,6]⟩ (stencil GateBits.models[10]! 607).kinds (stencil GateBits.models[3]! 526).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m607.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 607).kinds)) beta1betaModes.m526.bad row526_addresses 864 28 = true := by decide +kernel

theorem row526_window18 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,5,2,4,1,3,6],[0,4,2,5,3,1,6]⟩ (stencil GateBits.models[10]! 607).kinds (stencil GateBits.models[3]! 526).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m607.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 607).kinds)) beta1betaModes.m526.bad row526_addresses 892 27 = true := by decide +kernel

theorem row526_window19 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,5,2,4,1,3,6],[0,4,2,5,3,1,6]⟩ (stencil GateBits.models[10]! 607).kinds (stencil GateBits.models[3]! 526).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m607.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 607).kinds)) beta1betaModes.m526.bad row526_addresses 919 26 = true := by decide +kernel

theorem row526_window20 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,5,2,4,1,3,6],[0,4,2,5,3,1,6]⟩ (stencil GateBits.models[10]! 607).kinds (stencil GateBits.models[3]! 526).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m607.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 607).kinds)) beta1betaModes.m526.bad row526_addresses 945 21 = true := by decide +kernel

theorem row526 : Transfer.Receipt (stencil GateBits.models[10]! 607) (stencil GateBits.models[3]! 526)
    (alpha1betaModes.m607.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 607).kinds)) beta1betaModes.m526.bad := by
  refine ⟨.restore ⟨2,5,3,1⟩,⟨[3,2,0,1,4,0],[0,5,2,4,1,3,6],[0,4,2,5,3,1,6]⟩,row526_addresses,by decide +kernel,by decide +kernel,Transfer.checked_windows ?_⟩
  have h := (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join row526_window0 row526_window1) row526_window2) row526_window3) row526_window4) row526_window5) row526_window6) row526_window7) row526_window8) row526_window9) row526_window10) row526_window11) row526_window12) row526_window13) row526_window14) row526_window15) row526_window16) row526_window17) row526_window18) row526_window19) row526_window20)
  rw [row526_length]
  exact h

theorem row528 : Transfer.Receipt (stencil GateBits.models[10]! 631) (stencil GateBits.models[3]! 528)
    (alpha1betaModes.m631.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 631).kinds)) beta1betaModes.m528.bad :=
  ⟨.restore ⟨2,5,3,1⟩,⟨[3,2,0,1,4,0],[0,4,3,1,2,5],[0,3,4,2,1,5]⟩,(wordBlock 7 60 0x650602b583c73a72b57307670f1a2cd9c3c3a7d0bd7ccda25548112f6248c28140c3152e913a9102c69132104930a1c614469881b ++
      wordBlock 7 6 0x10100d5bbf).toArray,
    by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem row532 : Transfer.Receipt (stencil GateBits.models[10]! 581) (stencil GateBits.models[3]! 532)
    (alpha1betaModes.m581.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 581).kinds)) beta1betaModes.m532.bad :=
  ⟨.restore ⟨2,5,3,1⟩,⟨[3,2,0,1,4,0],[0,4,2,1,3,5],[0,3,2,4,1,5]⟩,(wordBlock 6 48 0xa6cb870ed59739f0aaae131102498b16570f2548a305865b28868d4a774642f4c47a8815).toArray,
    by decide +kernel,by decide +kernel,by decide +kernel⟩

end Seven.GateSheet.beta1betaTransfers33
