module

public import Draft.Core.GateRowsData.beta1betaModesPart1
public import Draft.Core.GateRowsData.beta1betaModesPart2
public import Draft.Core.GateRowsData.beta1betaModesPart3
public import Draft.Core.GateRowsData.beta1betaModesPart4
public import Draft.Core.GateTransferReceipt

@[expose] public section

/-! # Rule maps and permuted exception indices on the printed elementary gate -/

namespace Seven.GateSheet.beta1betaTransfers46

open GateBits

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem row848 : Transfer.Receipt (stencil GateBits.models[3]! 2494) (stencil GateBits.models[3]! 848)
    beta1betaModes.m2494.bad beta1betaModes.m848.bad :=
  ⟨.reverse,⟨[3,2,1,0,5,4],[1,0,4,3,2,6,5],[1,0,4,3,2,6,5]⟩,(wordBlock 6 51 0x269618a391f6dc75e81a59761955440f4914ce24b28d3080c5107182040b2baa9a27cb1c2fbad).toArray,
    by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem row852 : Transfer.Receipt (stencil GateBits.models[3]! 2446) (stencil GateBits.models[3]! 852)
    beta1betaModes.m2446.bad beta1betaModes.m852.bad :=
  ⟨.reverse,⟨[3,2,1,0,5,4],[1,0,3,4,2,6,5],[1,0,4,2,3,6,5]⟩,(wordBlock 6 57 0x1b7586997145575934913d038c3492c82861c41410800f3db4d77e30cb1b6ebe7aa9aeca249a58e28607de).toArray,
    by decide +kernel,by decide +kernel,by decide +kernel⟩

def row986_addresses : Array Nat := (wordBlock 9 60 0x331a0b25b2a95ca652289409e4d2712c9925934a2532b96cba592a93c8e371c8ec7a41228fc92431a8cc622f1289c561b0f884462d1487426170c8541e0b06844120702 ++
      wordBlock 9 60 0x46a2918813f2150c9147a48fa84499ed20954ba592887419fd107c44a091c722a158e6773b1e0e8753c9e8e26d2c168d26c371a8d66f38194ce5c2e984c05e2f988c664 ++
      wordBlock 9 60 0x64b3d9ccc66b4dacd570369b6d1632d976b75c2e574c16030986c45e2f57cbf5aab5369f4ea715caa592c552a25028d58995228550a752a9966b44d26160ab57a79008b ++
      wordBlock 9 60 0x2014020204024160003818060a7f3f1ff0080bf5eef87cbe9f6f279bd1eaf6773bde0f175ba1d4ec76ba5c8e372b99cee26e375bede70b49a8d86cb298ecb6bb1590d0 ++
      wordBlock 9 60 0x21910924a2291882401c8f07a3a1d8f87e2e168d466341b0dc6430188bc7026128a45424138a0582b0d880381e0e87c30190d088462109850200f088301a0e0a8582e12 ++
      wordBlock 9 3 0x1088e48).toArray

theorem row986_length : List.length beta1betaModes.m1038.bad = 303 := by decide +kernel

theorem row986_window0 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,4,2,3,6,5],[1,0,3,4,2,6,5]⟩ (stencil GateBits.models[3]! 1038).kinds (stencil GateBits.models[3]! 986).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1038.bad beta1betaModes.m986.bad row986_addresses 0 100 = true := by decide +kernel

theorem row986_window1 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,4,2,3,6,5],[1,0,3,4,2,6,5]⟩ (stencil GateBits.models[3]! 1038).kinds (stencil GateBits.models[3]! 986).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1038.bad beta1betaModes.m986.bad row986_addresses 100 100 = true := by decide +kernel

theorem row986_window2 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,4,2,3,6,5],[1,0,3,4,2,6,5]⟩ (stencil GateBits.models[3]! 1038).kinds (stencil GateBits.models[3]! 986).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1038.bad beta1betaModes.m986.bad row986_addresses 200 87 = true := by decide +kernel

theorem row986_window3 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,4,2,3,6,5],[1,0,3,4,2,6,5]⟩ (stencil GateBits.models[3]! 1038).kinds (stencil GateBits.models[3]! 986).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1038.bad beta1betaModes.m986.bad row986_addresses 287 16 = true := by decide +kernel

theorem row986 : Transfer.Receipt (stencil GateBits.models[3]! 1038) (stencil GateBits.models[3]! 986)
    beta1betaModes.m1038.bad beta1betaModes.m986.bad := by
  refine ⟨.reverse,⟨[3,2,1,0,5,4],[1,0,4,2,3,6,5],[1,0,3,4,2,6,5]⟩,row986_addresses,by decide +kernel,by decide +kernel,Transfer.checked_windows ?_⟩
  have h := (Transfer.window_join (Transfer.window_join (Transfer.window_join row986_window0 row986_window1) row986_window2) row986_window3)
  rw [row986_length]
  exact h

def row1004_addresses : Array Nat := (wordBlock 9 60 0x2c968ae532a1389e4925108a04523920885526930a243259488c56201047c3f1e8f200fc7d3fa02fb7ebfdeef8793d5f2f37a3d9e0f177ba1d2eb773b5d4ec7339dcae4 ++
      wordBlock 9 60 0x46a110a7b409e9168c3fa01067d3ca4524904aa4d28783e2390c8247a1d1089451f8ee69351c4de6b3919cd070369d0ea76399b0dc5b2f194be6033170ba643098cc458 ++
      wordBlock 9 60 0x64b2996cc62b8db2d269b51aad66baf97eaa5b2c966a854af570b95ab0580c261add56bc58ae94ca7562b95eb0622d176ad5025d42a24c2753c9f4b28d4aa44ca69369c ++
      wordBlock 9 60 0x178a0582d120804a21118882c1d0e060361a0b87c3c19088482a0d080381e0c0a04c10000201816070480c040a02805becd6331db6dc6733db4e171361bad064379c0d1 ++
      wordBlock 9 18 0x743b1c8e06c37190c46833180d44e26148ac5c2a).toArray

theorem row1004_length : List.length beta1betaModes.m1030.bad = 258 := by decide +kernel

theorem row1004_window0 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,4,3,2,6,5],[1,0,4,3,2,6,5]⟩ (stencil GateBits.models[3]! 1030).kinds (stencil GateBits.models[3]! 1004).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1030.bad beta1betaModes.m1004.bad row1004_addresses 0 100 = true := by decide +kernel

theorem row1004_window1 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,4,3,2,6,5],[1,0,4,3,2,6,5]⟩ (stencil GateBits.models[3]! 1030).kinds (stencil GateBits.models[3]! 1004).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1030.bad beta1betaModes.m1004.bad row1004_addresses 100 100 = true := by decide +kernel

theorem row1004_window2 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,4,3,2,6,5],[1,0,4,3,2,6,5]⟩ (stencil GateBits.models[3]! 1030).kinds (stencil GateBits.models[3]! 1004).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1030.bad beta1betaModes.m1004.bad row1004_addresses 200 58 = true := by decide +kernel

theorem row1004 : Transfer.Receipt (stencil GateBits.models[3]! 1030) (stencil GateBits.models[3]! 1004)
    beta1betaModes.m1030.bad beta1betaModes.m1004.bad := by
  refine ⟨.reverse,⟨[3,2,1,0,5,4],[1,0,4,3,2,6,5],[1,0,4,3,2,6,5]⟩,row1004_addresses,by decide +kernel,by decide +kernel,Transfer.checked_windows ?_⟩
  have h := (Transfer.window_join (Transfer.window_join row1004_window0 row1004_window1) row1004_window2)
  rw [row1004_length]
  exact h

def row1010_addresses : Array Nat := (wordBlock 8 60 0x2d332c32221e281f232425212627201c1a181b1d19151716141213110f108985868a8b8c838784887a797f807d7e7c817b82726f7071777873767475 ++
      wordBlock 8 60 0x6c5f606d6365646761625d5a57565859504f515c5b535455525e4844454a4b4746494d4c4e3c3f36353b3934383d3a373e414042432e292b2a2f3031 ++
      wordBlock 8 21 0xe0d0c0a0b090706080403050201006e6866696a6b).toArray

theorem row1010_length : List.length beta1betaModes.m1036.bad = 141 := by decide +kernel

theorem row1010_window0 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,4,3,2,6,5],[1,0,4,3,2,6,5]⟩ (stencil GateBits.models[3]! 1036).kinds (stencil GateBits.models[3]! 1010).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1036.bad beta1betaModes.m1010.bad row1010_addresses 0 100 = true := by decide +kernel

theorem row1010_window1 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,4,3,2,6,5],[1,0,4,3,2,6,5]⟩ (stencil GateBits.models[3]! 1036).kinds (stencil GateBits.models[3]! 1010).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1036.bad beta1betaModes.m1010.bad row1010_addresses 100 41 = true := by decide +kernel

theorem row1010 : Transfer.Receipt (stencil GateBits.models[3]! 1036) (stencil GateBits.models[3]! 1010)
    beta1betaModes.m1036.bad beta1betaModes.m1010.bad := by
  refine ⟨.reverse,⟨[3,2,1,0,5,4],[1,0,4,3,2,6,5],[1,0,4,3,2,6,5]⟩,row1010_addresses,by decide +kernel,by decide +kernel,Transfer.checked_windows ?_⟩
  have h := (Transfer.window_join row1010_window0 row1010_window1)
  rw [row1010_length]
  exact h

theorem row1011 : Transfer.Receipt (stencil GateBits.models[3]! 985) (stencil GateBits.models[3]! 1011)
    beta1betaModes.m985.bad beta1betaModes.m1011.bad :=
  ⟨.reverse,⟨[3,2,1,0,5,4],[1,0,3,4,2,6,5],[1,0,4,2,3,6,5]⟩,(wordBlock 4 15 0x543120876edcb9a).toArray,
    by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem row1014 : Transfer.Receipt (stencil GateBits.models[3]! 988) (stencil GateBits.models[3]! 1014)
    beta1betaModes.m988.bad beta1betaModes.m1014.bad :=
  ⟨.reverse,⟨[3,2,1,0,5,4],[1,0,3,4,2,6,5],[1,0,4,2,3,6,5]⟩,(wordBlock 6 60 0x1881c50c40010b2c70badbecaa6a659e8ae392282169d61665771e7db4133d531138d4942ca27beb8e77d76cf4).toArray,
    by decide +kernel,by decide +kernel,by decide +kernel⟩

def row1020_addresses : Array Nat := (wordBlock 9 60 0x2694c823f2111c9c56278ec784a26140723a21944aa3d1f1108a4b1b0e068351b8c45e33180c85c2c150ac5b2b96caa592e94c9e4b2694492452090c8e351f8dc7a391d ++
      wordBlock 9 60 0x4923106844c27538934522d1c8242a652c9a34964b4613d9bcd46b3118cf8713b9e0ba572c180ce75371d8e6703a1b0cc5b2e1e8e47936978be64329a08c52241509240 ++
      wordBlock 9 60 0x6b371b0bf64325a2da6cb79aaa5532f564af5c2c162a759ae55cab51a9174bb552a578b6542b15ab55bad11e7f4021d2aa14824510895125d3ea03e9f90c8d40a6d289e ++
      wordBlock 9 60 0x8442e191388c49d6f5723b5fcf772bb1e6f6733a1d2f47eba9dcf278be1f2e777bc1f8fa7daf982cd67375c6e070b0184c365b6dc4d2633118acc6fb51aed363b299ed0 ++
      wordBlock 9 60 0x14090521f0f084402211860341b0e87032130a85828120b8301a0f088401c0603824140b0401000050080c05058343a310084c062aff824522d0281c1e1f1986c2a2117 ++
      wordBlock 9 3 0x944c27).toArray

theorem row1020_length : List.length beta1betaModes.m994.bad = 303 := by decide +kernel

theorem row1020_window0 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,4,2,6,5],[1,0,4,2,3,6,5]⟩ (stencil GateBits.models[3]! 994).kinds (stencil GateBits.models[3]! 1020).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m994.bad beta1betaModes.m1020.bad row1020_addresses 0 100 = true := by decide +kernel

theorem row1020_window1 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,4,2,6,5],[1,0,4,2,3,6,5]⟩ (stencil GateBits.models[3]! 994).kinds (stencil GateBits.models[3]! 1020).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m994.bad beta1betaModes.m1020.bad row1020_addresses 100 100 = true := by decide +kernel

theorem row1020_window2 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,4,2,6,5],[1,0,4,2,3,6,5]⟩ (stencil GateBits.models[3]! 994).kinds (stencil GateBits.models[3]! 1020).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m994.bad beta1betaModes.m1020.bad row1020_addresses 200 87 = true := by decide +kernel

theorem row1020_window3 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,4,2,6,5],[1,0,4,2,3,6,5]⟩ (stencil GateBits.models[3]! 994).kinds (stencil GateBits.models[3]! 1020).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m994.bad beta1betaModes.m1020.bad row1020_addresses 287 16 = true := by decide +kernel

theorem row1020 : Transfer.Receipt (stencil GateBits.models[3]! 994) (stencil GateBits.models[3]! 1020)
    beta1betaModes.m994.bad beta1betaModes.m1020.bad := by
  refine ⟨.reverse,⟨[3,2,1,0,5,4],[1,0,3,4,2,6,5],[1,0,4,2,3,6,5]⟩,row1020_addresses,by decide +kernel,by decide +kernel,Transfer.checked_windows ?_⟩
  have h := (Transfer.window_join (Transfer.window_join (Transfer.window_join row1020_window0 row1020_window1) row1020_window2) row1020_window3)
  rw [row1020_length]
  exact h

theorem row1032 : Transfer.Receipt (stencil GateBits.models[3]! 980) (stencil GateBits.models[3]! 1032)
    beta1betaModes.m980.bad beta1betaModes.m1032.bad :=
  ⟨.reverse,⟨[3,2,1,0,5,4],[1,0,3,2,5,4],[1,0,3,2,5,4]⟩,(wordBlock 5 18 0x2307b9ac52d273206520022).toArray,
    by decide +kernel,by decide +kernel,by decide +kernel⟩

end Seven.GateSheet.beta1betaTransfers46
