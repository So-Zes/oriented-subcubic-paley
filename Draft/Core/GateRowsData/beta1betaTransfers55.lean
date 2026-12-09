module

public import Draft.Core.GateRowsData.alpha1betaModesPart3
public import Draft.Core.GateRowsData.alpha1betaModesPart6
public import Draft.Core.GateRowsData.beta1betaModesPart0
public import Draft.Core.GateRowsData.beta1betaModesPart1
public import Draft.Core.GateRowsData.beta1betaModesPart2
public import Draft.Core.GateRowsData.beta1betaModesPart3
public import Draft.Core.GateRowsData.beta1betaModesPart4
public import Draft.Core.GateTransferReceipt

@[expose] public section

/-! # Rule maps and permuted exception indices on the printed elementary gate -/

namespace Seven.GateSheet.beta1betaTransfers55

open GateBits

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def row1740_addresses : Array Nat := (wordBlock 8 60 0x716a726e6d6f70697a6c77736b787976747558615d5e5f5c5b576862635a65605964666745464b414247434c4d3f404448494a4f5254515550564e53 ++
      wordBlock 8 60 0xc4c5a1a4aaa6a2a9a3a5abb2a7aea8b0b1acadb3afb49990918f98959692a097939d9e9f9a9b949c7f7d82847b80818386887c8c87898a8d8b7e8e85 ++
      wordBlock 8 60 0x2b2c23202122242527261a191e1c1d1f1b12131415161718080706000102030e0f1104090a10050b0c0dbbbeb5bab7b6b9bcc0c3c6c8b8bfbdc1c7c2 ++
      wordBlock 8 21 0x3738393a3b3d3e3c2f3031323334363528292d2a2e).toArray

theorem row1740_length : List.length beta1betaModes.m1228.bad = 201 := by decide +kernel

theorem row1740_window0 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,4,2,6,5],[1,0,4,2,3,6,5]⟩ (stencil GateBits.models[3]! 1228).kinds (stencil GateBits.models[3]! 1740).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1228.bad beta1betaModes.m1740.bad row1740_addresses 0 100 = true := by decide +kernel

theorem row1740_window1 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,4,2,6,5],[1,0,4,2,3,6,5]⟩ (stencil GateBits.models[3]! 1228).kinds (stencil GateBits.models[3]! 1740).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1228.bad beta1betaModes.m1740.bad row1740_addresses 100 100 = true := by decide +kernel

theorem row1740_window2 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,4,2,6,5],[1,0,4,2,3,6,5]⟩ (stencil GateBits.models[3]! 1228).kinds (stencil GateBits.models[3]! 1740).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1228.bad beta1betaModes.m1740.bad row1740_addresses 200 1 = true := by decide +kernel

theorem row1740 : Transfer.Receipt (stencil GateBits.models[3]! 1228) (stencil GateBits.models[3]! 1740)
    beta1betaModes.m1228.bad beta1betaModes.m1740.bad := by
  refine ⟨.reverse,⟨[3,2,1,0,5,4],[1,0,3,4,2,6,5],[1,0,4,2,3,6,5]⟩,row1740_addresses,by decide +kernel,by decide +kernel,Transfer.checked_windows ?_⟩
  have h := (Transfer.window_join (Transfer.window_join row1740_window0 row1740_window1) row1740_window2)
  rw [row1740_length]
  exact h

theorem row1746 : Transfer.Receipt (stencil GateBits.models[3]! 1234) (stencil GateBits.models[3]! 1746)
    beta1betaModes.m1234.bad beta1betaModes.m1746.bad :=
  ⟨.reverse,⟨[3,2,1,0,5,4],[1,0,3,2,5,4],[1,0,3,2,5,4]⟩,(wordBlock 7 60 0xa53a3c5850e34490e5b3e74de0bd5efda3860d58bc670193b52ad6ac5ca152148991234e94ea0307cc9a3878df5efdb973e9c37f1 ++
      wordBlock 7 60 0x2e50a932c4490f203858c1a2430a0e202050600101cda2e5edb76fe3cba73eac1930ebd98b7519752dd999266caa742ad6b53ebd8).toArray,
    by decide +kernel,by decide +kernel,by decide +kernel⟩

def row1756_addresses : Array Nat := (wordBlock 8 60 0x908d938c8e91928b8788898a838485867e7f8082817b7c7d78797a767577f8f7f2f6f3f4f5f1f0edeeefecebe7e8e9eae3e4e5e6dfe0e1e2dbdcddde ++
      wordBlock 8 60 0xdac1c2cbc8c9c7ccc3c4c5c6cdcabbbabcc0bdbebfb4aeadafb0b8b2b1b3b9b7b6b5aaa9a8aba6a7aca0a1a5a3a29fa49a9b9c96979e98999d95948f ++
      wordBlock 8 60 0x34372e2d2a302f24252627212228231f20191a1b1e1c1d161817150306090c0f120004070a0d10130105080b0e111402d4d5cecfd0d1d8d6d2d3d7d9 ++
      wordBlock 8 60 0x666c6e7073726467687461696a5e5b494c4e5153594a55545c4b4d4f525d565a5058573f464740424348444541383a3c3d2b3133353e36393b292c32 ++
      wordBlock 8 9 0x5f62656b6d6f716063).toArray

theorem row1756_length : List.length beta1betaModes.m1244.bad = 249 := by decide +kernel

theorem row1756_window0 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,5,4],[1,0,3,2,5,4]⟩ (stencil GateBits.models[3]! 1244).kinds (stencil GateBits.models[3]! 1756).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1244.bad beta1betaModes.m1756.bad row1756_addresses 0 100 = true := by decide +kernel

theorem row1756_window1 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,5,4],[1,0,3,2,5,4]⟩ (stencil GateBits.models[3]! 1244).kinds (stencil GateBits.models[3]! 1756).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1244.bad beta1betaModes.m1756.bad row1756_addresses 100 100 = true := by decide +kernel

theorem row1756_window2 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,5,4],[1,0,3,2,5,4]⟩ (stencil GateBits.models[3]! 1244).kinds (stencil GateBits.models[3]! 1756).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1244.bad beta1betaModes.m1756.bad row1756_addresses 200 49 = true := by decide +kernel

theorem row1756 : Transfer.Receipt (stencil GateBits.models[3]! 1244) (stencil GateBits.models[3]! 1756)
    beta1betaModes.m1244.bad beta1betaModes.m1756.bad := by
  refine ⟨.reverse,⟨[3,2,1,0,5,4],[1,0,3,2,5,4],[1,0,3,2,5,4]⟩,row1756_addresses,by decide +kernel,by decide +kernel,Transfer.checked_windows ?_⟩
  have h := (Transfer.window_join (Transfer.window_join row1756_window0 row1756_window1) row1756_window2)
  rw [row1756_length]
  exact h

theorem row1758 : Transfer.Receipt (stencil GateBits.models[3]! 1220) (stencil GateBits.models[3]! 1758)
    beta1betaModes.m1220.bad beta1betaModes.m1758.bad :=
  ⟨.reverse,⟨[3,2,1,0,5,4],[1,0,3,2,5,4],[1,0,3,2,5,4]⟩,(wordBlock 7 60 0x4288b91244ca153064d1b2c4048a161430c1c3c68710101800405ebe78edcb874ddb3466d5831649d7ab50a572a58b6243850603f ++
      wordBlock 7 9 0x1c3a791a44a98fa0).toArray,
    by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem row1764 : Transfer.Receipt (stencil GateBits.models[3]! 1226) (stencil GateBits.models[3]! 1764)
    beta1betaModes.m1226.bad beta1betaModes.m1764.bad :=
  ⟨.reverse,⟨[3,2,1,0,5,4],[1,0,3,2,5,4],[1,0,3,2,5,4]⟩,(wordBlock 6 45 0x5103002069a26b27aab8e49607e189d71b7945d56566984114d23ce30d2c620a1c9).toArray,
    by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem row1974 : Transfer.Receipt (stencil GateBits.models[3]! 1948) (stencil GateBits.models[3]! 1974)
    beta1betaModes.m1948.bad beta1betaModes.m1974.bad :=
  ⟨.reverse,⟨[3,2,1,0,5,4],[1,0,3,2,5,4],[1,0,3,2,5,4]⟩,(wordBlock 5 30 0x16a4a0e629062007bcd6f36be2b48ca70635cf).toArray,
    by decide +kernel,by decide +kernel,by decide +kernel⟩

def row1980_addresses : Array Nat := (wordBlock 8 60 0x233034392835273238332c2d161b131214151c1a19171d180f060a070809100e0d0c0b110105020400039290918f8d8e8c8a8b878889818283848586 ++
      wordBlock 8 60 0x8077494856604b63535b515f4f5c474c5052544a555e4d5761584e595a5d623d4240413c3b4443453e463f242a20212b311e37251f22292e26363a2f ++
      wordBlock 8 27 0x6674676a6e6f796869757a6b70787b6571647c6c7d7e727f73766d).toArray

theorem row1980_length : List.length beta1betaModes.m1954.bad = 147 := by decide +kernel

theorem row1980_window0 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,5,4],[1,0,3,2,5,4]⟩ (stencil GateBits.models[3]! 1954).kinds (stencil GateBits.models[3]! 1980).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1954.bad beta1betaModes.m1980.bad row1980_addresses 0 100 = true := by decide +kernel

theorem row1980_window1 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,5,4],[1,0,3,2,5,4]⟩ (stencil GateBits.models[3]! 1954).kinds (stencil GateBits.models[3]! 1980).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1954.bad beta1betaModes.m1980.bad row1980_addresses 100 47 = true := by decide +kernel

theorem row1980 : Transfer.Receipt (stencil GateBits.models[3]! 1954) (stencil GateBits.models[3]! 1980)
    beta1betaModes.m1954.bad beta1betaModes.m1980.bad := by
  refine ⟨.reverse,⟨[3,2,1,0,5,4],[1,0,3,2,5,4],[1,0,3,2,5,4]⟩,row1980_addresses,by decide +kernel,by decide +kernel,Transfer.checked_windows ?_⟩
  have h := (Transfer.window_join row1980_window0 row1980_window1)
  rw [row1980_length]
  exact h

theorem row2204 : Transfer.Receipt (stencil GateBits.models[1]! 883) (stencil GateBits.models[3]! 2204)
    alpha1betaModes.m883.bad beta1betaModes.m2204.bad :=
  ⟨.restore ⟨0,4,1,0⟩,⟨[1,0,2,3,0,4],[4,0,2,3,1,5],[1,4,2,3,0,5]⟩,(wordBlock 3 6 0x1ab08).toArray,
    by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem row2210 : Transfer.Receipt (stencil GateBits.models[1]! 857) (stencil GateBits.models[3]! 2210)
    alpha1betaModes.m857.bad beta1betaModes.m2210.bad :=
  ⟨.restore ⟨0,4,1,0⟩,⟨[1,0,2,3,0,4],[4,0,2,3,1,5],[1,4,2,3,0,5]⟩,(wordBlock 7 60 0x5e6d49a4e2a0126a3552e5ab078e56d09ba28a0c118259c336e25b0c72fdf3d32f18107654002088c0a00c20f1f42992224a0c287 ++
      wordBlock 7 6 0xeb238c4597).toArray,
    by decide +kernel,by decide +kernel,by decide +kernel⟩

end Seven.GateSheet.beta1betaTransfers55
