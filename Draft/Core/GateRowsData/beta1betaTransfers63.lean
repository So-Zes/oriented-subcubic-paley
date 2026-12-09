module

public import Draft.Core.GateRowsData.beta1betaModesPart0
public import Draft.Core.GateRowsData.beta1betaModesPart1
public import Draft.Core.GateRowsData.beta1betaModesPart2
public import Draft.Core.GateRowsData.beta1betaModesPart3
public import Draft.Core.GateRowsData.beta1betaModesPart4
public import Draft.Core.GateTransferReceipt

@[expose] public section

/-! # Rule maps and permuted exception indices on the printed elementary gate -/

namespace Seven.GateSheet.beta1betaTransfers63

open GateBits

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem row2678 : Transfer.Receipt (stencil GateBits.models[3]! 1596) (stencil GateBits.models[3]! 2678)
    beta1betaModes.m1596.bad beta1betaModes.m2678.bad :=
  ⟨.reverse,⟨[3,2,1,0,5,4],[1,0,3,2,5,4],[1,0,3,2,5,4]⟩,(wordBlock 4 9 0x210786534).toArray,
    by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem row2680 : Transfer.Receipt (stencil GateBits.models[3]! 1572) (stencil GateBits.models[3]! 2680)
    beta1betaModes.m1572.bad beta1betaModes.m2680.bad :=
  ⟨.reverse,⟨[3,2,1,0,5,4],[1,0,3,2,5,4],[1,0,3,2,5,4]⟩,(wordBlock 2 3 0x24).toArray,
    by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem row2684 : Transfer.Receipt (stencil GateBits.models[3]! 1602) (stencil GateBits.models[3]! 2684)
    beta1betaModes.m1602.bad beta1betaModes.m2684.bad :=
  ⟨.reverse,⟨[3,2,1,0,5,4],[1,0,3,2,5,4],[1,0,3,2,5,4]⟩,(wordBlock 6 36 0x810228e085c79a6dd7d96155d349651030e3513c81c92842c3146).toArray,
    by decide +kernel,by decide +kernel,by decide +kernel⟩

def row2686_addresses : Array Nat := (wordBlock 8 60 0x686c5a675f6a66656d6e696f5d5e5b4f52584b4e514d534c5559575654503c423d433e474a404145464944483f3833393a35363b343730322e2d2f31 ++
      wordBlock 8 60 0xa298a7a8a3a0a1a4a5a995aaa69697998c84897f83868788908d91828f8b8a9293948e8081857072767377747a7c71797e7d787b756461605c62636b ++
      wordBlock 8 51 0x262827292b2c2a20211f252224231b1c1d1a1e141315171816190e120f1011090a0b0d0c0304050607020801009c9d9a9b9e9f).toArray

theorem row2686_length : List.length beta1betaModes.m1578.bad = 171 := by decide +kernel

theorem row2686_window0 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,4,2,3,6,5],[1,0,3,4,2,6,5]⟩ (stencil GateBits.models[3]! 1578).kinds (stencil GateBits.models[3]! 2686).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1578.bad beta1betaModes.m2686.bad row2686_addresses 0 100 = true := by decide +kernel

theorem row2686_window1 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,4,2,3,6,5],[1,0,3,4,2,6,5]⟩ (stencil GateBits.models[3]! 1578).kinds (stencil GateBits.models[3]! 2686).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1578.bad beta1betaModes.m2686.bad row2686_addresses 100 71 = true := by decide +kernel

theorem row2686 : Transfer.Receipt (stencil GateBits.models[3]! 1578) (stencil GateBits.models[3]! 2686)
    beta1betaModes.m1578.bad beta1betaModes.m2686.bad := by
  refine ⟨.reverse,⟨[3,2,1,0,5,4],[1,0,4,2,3,6,5],[1,0,3,4,2,6,5]⟩,row2686_addresses,by decide +kernel,by decide +kernel,Transfer.checked_windows ?_⟩
  have h := (Transfer.window_join row2686_window0 row2686_window1)
  rw [row2686_length]
  exact h

theorem row2688 : Transfer.Receipt (stencil GateBits.models[3]! 1554) (stencil GateBits.models[3]! 2688)
    beta1betaModes.m1554.bad beta1betaModes.m2688.bad :=
  ⟨.reverse,⟨[3,2,1,0,5,4],[1,0,2,3,5,4],[1,0,2,3,5,4]⟩,(wordBlock 5 27 0x82041cc520f59be2b6a4a708b5cf6254b).toArray,
    by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem row2692 : Transfer.Receipt (stencil GateBits.models[3]! 1584) (stencil GateBits.models[3]! 2692)
    beta1betaModes.m1584.bad beta1betaModes.m2692.bad :=
  ⟨.reverse,⟨[3,2,1,0,5,4],[1,0,3,2,5,4],[1,0,3,2,5,4]⟩,(wordBlock 7 60 0x101c48004042030b428d2a73e6cc9d1e4cb9516446830a24380edd3c7af9fb872cda366ed5732449542f46913aa52c55ad4299630 ++
      wordBlock 7 24 0x3c7ce9c4068d99305cb142a4c790244470b1834506).toArray,
    by decide +kernel,by decide +kernel,by decide +kernel⟩

def row2694_addresses : Array Nat := (wordBlock 8 60 0x6a6b6c6061625b5c5d5f5e64656354555653595a57584c4d4e4b51524f502d2e2f303231333435363837393a3b3d3c3e3f404142444345464748494a ++
      wordBlock 8 60 0x2527281c1d1819131215141117161a1b08090c0b0e0d0a0706100f010003020504797a7b7c7d7e7f80818283756e6f7071727473767778686966676d ++
      wordBlock 8 12 0x2b2c292a1e1f202122232426).toArray

theorem row2694_length : List.length beta1betaModes.m1560.bad = 132 := by decide +kernel

theorem row2694_window0 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,3,5,4],[1,0,2,3,5,4]⟩ (stencil GateBits.models[3]! 1560).kinds (stencil GateBits.models[3]! 2694).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1560.bad beta1betaModes.m2694.bad row2694_addresses 0 100 = true := by decide +kernel

theorem row2694_window1 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,3,5,4],[1,0,2,3,5,4]⟩ (stencil GateBits.models[3]! 1560).kinds (stencil GateBits.models[3]! 2694).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1560.bad beta1betaModes.m2694.bad row2694_addresses 100 32 = true := by decide +kernel

theorem row2694 : Transfer.Receipt (stencil GateBits.models[3]! 1560) (stencil GateBits.models[3]! 2694)
    beta1betaModes.m1560.bad beta1betaModes.m2694.bad := by
  refine ⟨.reverse,⟨[3,2,1,0,5,4],[1,0,2,3,5,4],[1,0,2,3,5,4]⟩,row2694_addresses,by decide +kernel,by decide +kernel,Transfer.checked_windows ?_⟩
  have h := (Transfer.window_join row2694_window0 row2694_window1)
  rw [row2694_length]
  exact h

theorem row2702 : Transfer.Receipt (stencil GateBits.models[3]! 1594) (stencil GateBits.models[3]! 2702)
    beta1betaModes.m1594.bad beta1betaModes.m2702.bad :=
  ⟨.reverse,⟨[3,2,1,0,5,4],[1,0,3,2,5,4],[1,0,3,2,5,4]⟩,(wordBlock 5 30 0x169520c7190a20839bee71aadecc951ae8be13).toArray,
    by decide +kernel,by decide +kernel,by decide +kernel⟩

def row2704_addresses : Array Nat := (wordBlock 8 60 0x7f807b8281776b6a70736f716978756c746e6d767266675e61625f6063645d6568515b5c555653525957545a5848444b464e424d4750434a45494c4f ++
      wordBlock 8 60 0x15121310110f0e0b0a0c0d09080607000104050203a199979f9a969598a3a4a29ba09c9d9e8b8f9187868c858d9394909288898a8e83847c7d7e797a ++
      wordBlock 8 45 0x3f403e413d3a3b3c3832333435363739312e2f302b26272c2d28292a231e1f24252021221b1c1d18191a161714).toArray

theorem row2704_length : List.length beta1betaModes.m1570.bad = 165 := by decide +kernel

theorem row2704_window0 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,4,3,2,6,5],[1,0,4,3,2,6,5]⟩ (stencil GateBits.models[3]! 1570).kinds (stencil GateBits.models[3]! 2704).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1570.bad beta1betaModes.m2704.bad row2704_addresses 0 100 = true := by decide +kernel

theorem row2704_window1 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,4,3,2,6,5],[1,0,4,3,2,6,5]⟩ (stencil GateBits.models[3]! 1570).kinds (stencil GateBits.models[3]! 2704).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1570.bad beta1betaModes.m2704.bad row2704_addresses 100 65 = true := by decide +kernel

theorem row2704 : Transfer.Receipt (stencil GateBits.models[3]! 1570) (stencil GateBits.models[3]! 2704)
    beta1betaModes.m1570.bad beta1betaModes.m2704.bad := by
  refine ⟨.reverse,⟨[3,2,1,0,5,4],[1,0,4,3,2,6,5],[1,0,4,3,2,6,5]⟩,row2704_addresses,by decide +kernel,by decide +kernel,Transfer.checked_windows ?_⟩
  have h := (Transfer.window_join row2704_window0 row2704_window1)
  rw [row2704_length]
  exact h

end Seven.GateSheet.beta1betaTransfers63
