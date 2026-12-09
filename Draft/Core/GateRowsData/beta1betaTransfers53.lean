module

public import Draft.Core.GateRowsData.alpha1betaModesPart1
public import Draft.Core.GateRowsData.alpha1betaModesPart5
public import Draft.Core.GateRowsData.alpha1betaModesPart6
public import Draft.Core.GateRowsData.beta1betaModesPart0
public import Draft.Core.GateRowsData.beta1betaModesPart1
public import Draft.Core.GateRowsData.beta1betaModesPart2
public import Draft.Core.GateRowsData.beta1betaModesPart3
public import Draft.Core.GateRowsData.beta1betaModesPart4
public import Draft.Core.GateTransferReceipt

@[expose] public section

/-! # Rule maps and permuted exception indices on the printed elementary gate -/

namespace Seven.GateSheet.beta1betaTransfers53

open GateBits

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem row1504 : Transfer.Receipt (stencil GateBits.models[1]! 581) (stencil GateBits.models[3]! 1504)
    alpha1betaModes.m581.bad beta1betaModes.m1504.bad :=
  ⟨.restore ⟨0,4,1,0⟩,⟨[1,0,2,3,0,4],[4,0,3,1,2,5],[1,3,4,2,0,5]⟩,(wordBlock 6 48 0x8607eb9de3cb05296375700391962fa56404b486d598e34cbac2821da46a1621a84dc509).toArray,
    by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem row1506 : Transfer.Receipt (stencil GateBits.models[1]! 599) (stencil GateBits.models[3]! 1506)
    alpha1betaModes.m599.bad beta1betaModes.m1506.bad :=
  ⟨.restore ⟨0,4,1,0⟩,⟨[1,0,2,3,0,4],[4,0,3,1,2,5],[1,3,4,2,0,5]⟩,(wordBlock 7 60 0xa96f4102bb874f04c6737a00698bb2c2f970146c2dbc59b1d1e632e4b4362d7cd4b68c3c6ce21993761aab77544ac651a224fa5e3 ++
      wordBlock 7 60 0x50a7b77549faf457cf92c7788435c21ee0ae0d1ea5c01b3ef64f123a82e42c8d2ce51f86117c207184eb5d250387f00a134dc48c7).toArray,
    by decide +kernel,by decide +kernel,by decide +kernel⟩

def row1516_addresses : Array Nat := (wordBlock 8 60 0x258466821e63621d68981f028b950a9b815b3f41868559573d26352822759f209a582b2a29992372246e3c33657f0c7a553b38397c325e345a678f77 ++
      wordBlock 8 60 0x60612753512e6973068ea10b009e79718a1ca01893923a368d09878808701a1b6b6a0e5654193717128c97051614139411830d90528940963e7b782c ++
      wordBlock 8 51 0x43a94645a74248474aa44944aa4c4b4ea34d50a24fa6a8a55f2f7e2d74046d6c035d64768007017d21915c6f9d9c151030310f).toArray

theorem row1516_length : List.length alpha1betaModes.m609.bad = 171 := by decide +kernel

theorem row1516_window0 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[4,0,2,3,1,5],[1,4,2,3,0,5]⟩ (stencil GateBits.models[1]! 609).kinds (stencil GateBits.models[3]! 1516).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m609.bad beta1betaModes.m1516.bad row1516_addresses 0 100 = true := by decide +kernel

theorem row1516_window1 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[4,0,2,3,1,5],[1,4,2,3,0,5]⟩ (stencil GateBits.models[1]! 609).kinds (stencil GateBits.models[3]! 1516).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m609.bad beta1betaModes.m1516.bad row1516_addresses 100 71 = true := by decide +kernel

theorem row1516 : Transfer.Receipt (stencil GateBits.models[1]! 609) (stencil GateBits.models[3]! 1516)
    alpha1betaModes.m609.bad beta1betaModes.m1516.bad := by
  refine ⟨.restore ⟨0,4,1,0⟩,⟨[1,0,2,3,0,4],[4,0,2,3,1,5],[1,4,2,3,0,5]⟩,row1516_addresses,by decide +kernel,by decide +kernel,Transfer.checked_windows ?_⟩
  have h := (Transfer.window_join row1516_window0 row1516_window1)
  rw [row1516_length]
  exact h

def row1522_addresses : Array Nat := (wordBlock 8 60 0x6f083f5b3e3d3c3b6b6a69681077676d6c763a6e3938377514363534743332315d302f5c1c2e2d424b62484a61475060464f5f454e65444d64434c63 ++
      wordBlock 8 60 0x5a13121e11731f030215015e80161d660f0e0d0c07060a0572780b181909511b1a2221174923205500715453595857567e527d047c7b7a797f417040 ++
      wordBlock 8 27 0x2a262725888928248e8f909184878b928a29838d862b822c81858c).toArray

theorem row1522_length : List.length alpha1betaModes.m583.bad = 147 := by decide +kernel

theorem row1522_window0 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[4,0,3,1,2,5],[1,3,4,2,0,5]⟩ (stencil GateBits.models[1]! 583).kinds (stencil GateBits.models[3]! 1522).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m583.bad beta1betaModes.m1522.bad row1522_addresses 0 100 = true := by decide +kernel

theorem row1522_window1 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[4,0,3,1,2,5],[1,3,4,2,0,5]⟩ (stencil GateBits.models[1]! 583).kinds (stencil GateBits.models[3]! 1522).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m583.bad beta1betaModes.m1522.bad row1522_addresses 100 47 = true := by decide +kernel

theorem row1522 : Transfer.Receipt (stencil GateBits.models[1]! 583) (stencil GateBits.models[3]! 1522)
    alpha1betaModes.m583.bad beta1betaModes.m1522.bad := by
  refine ⟨.restore ⟨0,4,1,0⟩,⟨[1,0,2,3,0,4],[4,0,3,1,2,5],[1,3,4,2,0,5]⟩,row1522_addresses,by decide +kernel,by decide +kernel,Transfer.checked_windows ?_⟩
  have h := (Transfer.window_join row1522_window0 row1522_window1)
  rw [row1522_length]
  exact h

theorem row1524 : Transfer.Receipt (stencil GateBits.models[1]! 601) (stencil GateBits.models[3]! 1524)
    alpha1betaModes.m601.bad beta1betaModes.m1524.bad :=
  ⟨.restore ⟨0,4,1,0⟩,⟨[1,0,2,3,0,4],[4,0,3,1,2,5],[1,3,4,2,0,5]⟩,(wordBlock 5 27 0x14664641563db80aa7a146f4941764b887).toArray,
    by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem row1706 : Transfer.Receipt (stencil GateBits.models[3]! 1272) (stencil GateBits.models[3]! 1706)
    beta1betaModes.m1272.bad beta1betaModes.m1706.bad :=
  ⟨.reverse,⟨[3,2,1,0,5,4],[1,0,3,2,5,4],[1,0,3,2,5,4]⟩,(wordBlock 7 60 0x2e4cb15283c712224050b18343071024080061410485120c380f9fbd78ddc3b74e5ab666d17ad5cc9831549d42956b12a646910a2 ++
      wordBlock 7 9 0x1d3c70fa0346cc98).toArray,
    by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem row1708 : Transfer.Receipt (stencil GateBits.models[3]! 1248) (stencil GateBits.models[3]! 1708)
    beta1betaModes.m1248.bad beta1betaModes.m1708.bad :=
  ⟨.reverse,⟨[3,2,1,0,5,4],[1,0,3,2,5,4],[1,0,3,2,5,4]⟩,(wordBlock 7 60 0x8140ca97326c98d1e44580f5f3f890614376f1c396ee962d60c572f68d59336c912a646a14aa4e8512b3875018327cd1b3c5cb15 ++
      wordBlock 7 18 0xa13244480f1c3458a18204860e08003).toArray,
    by decide +kernel,by decide +kernel,by decide +kernel⟩

def row1712_addresses : Array Nat := (wordBlock 8 60 0x715d6164656660625f675e63535658594f50524e5a5b5c515455574b4c4749424445414d4346484a3f403d3e3b3c363738393a3334353031328f8e8d ++
      wordBlock 8 60 0x111213100f14151617090a0b0c0e0d040507060803000201888785898a838684828b8c807b777d7e7f787c81797a6d6e73756b6c686a696f74767270 ++
      wordBlock 8 24 0x2b2c2d2e2a2f282927232425262021221e1f1a191b1c181d).toArray

theorem row1712_length : List.length beta1betaModes.m1278.bad = 144 := by decide +kernel

theorem row1712_window0 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,5,4],[1,0,3,2,5,4]⟩ (stencil GateBits.models[3]! 1278).kinds (stencil GateBits.models[3]! 1712).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1278.bad beta1betaModes.m1712.bad row1712_addresses 0 100 = true := by decide +kernel

theorem row1712_window1 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,5,4],[1,0,3,2,5,4]⟩ (stencil GateBits.models[3]! 1278).kinds (stencil GateBits.models[3]! 1712).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1278.bad beta1betaModes.m1712.bad row1712_addresses 100 44 = true := by decide +kernel

theorem row1712 : Transfer.Receipt (stencil GateBits.models[3]! 1278) (stencil GateBits.models[3]! 1712)
    beta1betaModes.m1278.bad beta1betaModes.m1712.bad := by
  refine ⟨.reverse,⟨[3,2,1,0,5,4],[1,0,3,2,5,4],[1,0,3,2,5,4]⟩,row1712_addresses,by decide +kernel,by decide +kernel,Transfer.checked_windows ?_⟩
  have h := (Transfer.window_join row1712_window0 row1712_window1)
  rw [row1712_length]
  exact h

def row1714_addresses : Array Nat := (wordBlock 10 60 0x2fcd2380c72ccd4304d3384b42b8bc2f4cf340dc374c52c8ac284a228ca42949e2749c27ca02649825c9b268968ca338d2318ba2f8c22d8a62c8ae2a89a278a2258862488a238762087a1f ++
      wordBlock 10 60 0x49927394e63c5054191645d284791f41d084250b428e73a10c2d8b7324d62a0af2e0a92a8b9328d7360c2364b02c4a62e8bb32ccc368c3310a72accd338db2d4c8354df2f8d1378c62b4c0 ++
      wordBlock 10 60 0x595665416755570558ff455224710038923491014090338d1d49504448ec3b4ee3d0f53c8f3468fb440eb3dd133e4fa43cf03d91b3f0f8450fd3f8ef3a529435204a90e3a91146119484e4 ++
      wordBlock 10 60 0x4c56c591585a56a50943511304f13d4f92e4ad2c4b56151d724e53b51546565604e9495694a4fd404bd62521375cd5e57d6855d385c5334d1415b56e5394f4c95c5756f54951551534d536 ++
      wordBlock 10 60 0x669c5719a5699cf765da6e5bb6e9bc6f5db741be751a771dc8771bf6417b5d58b5f97f5d18a5f5866317c5e98060d786357960984605855d98e63d8964d875dd916219258d4b5ad4c56d4d ++
      wordBlock 10 60 0x791f67b9e37bdf77c1f87e5d8731b6705ab709c96b1d5681ca72da16b5ae6bd9774d946559b6719d679d66c1a9659b16c9c3749aa6d5c46619967dd76cdb46a1d1701cd739a46ddb8689a3 ++
      wordBlock 10 60 0x1c080240a02e157fe02826018160681e0c85a0082a087f617835fe83a0f80e1882e108461984a0484e1a86e14871de7c9e977dea789f37adec7e9f4775e1795e07f1e679df17b5f57ede8 ++
      wordBlock 10 60 0x110451403e1444611c4f0b42a0d42809c330e02e0a4370c42b0bc340c0360c82c0602208c1d06c160801c078150941a05c26084240641f000010500200c0403c120140e044130400d03006 ++
      wordBlock 10 60 0x198671b0721a07c1cc6b190741a4751d877194781c4791b46e1e86a1ec6f1c05f15c541585318c551885b1745a148611645e18058170411083a0fc3d0ec4e1203c100491284b1303913443 ++
      wordBlock 10 25 0x8c20484234852387d200861f88f20890244921fc8724c882249420c952288b).toArray

theorem row1714_length : List.length beta1betaModes.m1254.bad = 565 := by decide +kernel

theorem row1714_window0 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,4,2,3,6,5],[1,0,3,4,2,6,5]⟩ (stencil GateBits.models[3]! 1254).kinds (stencil GateBits.models[3]! 1714).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1254.bad beta1betaModes.m1714.bad row1714_addresses 0 100 = true := by decide +kernel

theorem row1714_window1 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,4,2,3,6,5],[1,0,3,4,2,6,5]⟩ (stencil GateBits.models[3]! 1254).kinds (stencil GateBits.models[3]! 1714).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1254.bad beta1betaModes.m1714.bad row1714_addresses 100 100 = true := by decide +kernel

theorem row1714_window2 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,4,2,3,6,5],[1,0,3,4,2,6,5]⟩ (stencil GateBits.models[3]! 1254).kinds (stencil GateBits.models[3]! 1714).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1254.bad beta1betaModes.m1714.bad row1714_addresses 200 87 = true := by decide +kernel

theorem row1714_window3 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,4,2,3,6,5],[1,0,3,4,2,6,5]⟩ (stencil GateBits.models[3]! 1254).kinds (stencil GateBits.models[3]! 1714).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1254.bad beta1betaModes.m1714.bad row1714_addresses 287 70 = true := by decide +kernel

theorem row1714_window4 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,4,2,3,6,5],[1,0,3,4,2,6,5]⟩ (stencil GateBits.models[3]! 1254).kinds (stencil GateBits.models[3]! 1714).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1254.bad beta1betaModes.m1714.bad row1714_addresses 357 59 = true := by decide +kernel

theorem row1714_window5 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,4,2,3,6,5],[1,0,3,4,2,6,5]⟩ (stencil GateBits.models[3]! 1254).kinds (stencil GateBits.models[3]! 1714).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1254.bad beta1betaModes.m1714.bad row1714_addresses 416 53 = true := by decide +kernel

theorem row1714_window6 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,4,2,3,6,5],[1,0,3,4,2,6,5]⟩ (stencil GateBits.models[3]! 1254).kinds (stencil GateBits.models[3]! 1714).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1254.bad beta1betaModes.m1714.bad row1714_addresses 469 48 = true := by decide +kernel

theorem row1714_window7 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,4,2,3,6,5],[1,0,3,4,2,6,5]⟩ (stencil GateBits.models[3]! 1254).kinds (stencil GateBits.models[3]! 1714).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1254.bad beta1betaModes.m1714.bad row1714_addresses 517 44 = true := by decide +kernel

theorem row1714_window8 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,4,2,3,6,5],[1,0,3,4,2,6,5]⟩ (stencil GateBits.models[3]! 1254).kinds (stencil GateBits.models[3]! 1714).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1254.bad beta1betaModes.m1714.bad row1714_addresses 561 4 = true := by decide +kernel

theorem row1714 : Transfer.Receipt (stencil GateBits.models[3]! 1254) (stencil GateBits.models[3]! 1714)
    beta1betaModes.m1254.bad beta1betaModes.m1714.bad := by
  refine ⟨.reverse,⟨[3,2,1,0,5,4],[1,0,4,2,3,6,5],[1,0,3,4,2,6,5]⟩,row1714_addresses,by decide +kernel,by decide +kernel,Transfer.checked_windows ?_⟩
  have h := (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join row1714_window0 row1714_window1) row1714_window2) row1714_window3) row1714_window4) row1714_window5) row1714_window6) row1714_window7) row1714_window8)
  rw [row1714_length]
  exact h

end Seven.GateSheet.beta1betaTransfers53
