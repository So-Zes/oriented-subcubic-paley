module

public import Draft.Core.GateRowsData.beta1betaModesPart0
public import Draft.Core.GateRowsData.beta1betaModesPart1
public import Draft.Core.GateRowsData.beta1betaModesPart2
public import Draft.Core.GateRowsData.beta1betaModesPart3
public import Draft.Core.GateRowsData.beta1betaModesPart4
public import Draft.Core.GateTransferReceipt

@[expose] public section

/-! # Rule maps and permuted exception indices on the printed elementary gate -/

namespace Seven.GateSheet.beta1betaTransfers60

open GateBits

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem row2472 : Transfer.Receipt (stencil GateBits.models[3]! 826) (stencil GateBits.models[3]! 2472)
    beta1betaModes.m826.bad beta1betaModes.m2472.bad :=
  ⟨.reverse,⟨[3,2,1,0,5,4],[1,0,3,4,2,6,5],[1,0,4,2,3,6,5]⟩,(wordBlock 6 60 0x2ca2481c51840c0081dfbeb9cf4d78db0bedaabb32bb19e39259a8a6279d6dc6a181f5935155d960c40f34e452).toArray,
    by decide +kernel,by decide +kernel,by decide +kernel⟩

def row2476_addresses : Array Nat := (wordBlock 7 60 0xebdbbf0f5d3c71dfb326dcb9f4e8d5af766c77715ebf82e61a962dd5b346d52ad4ebd095327cd9d265c4910e3458f09e3e7f01ec1 ++
      wordBlock 7 60 0x66d1b3072c5db56ead62e50994a44e9552d5e8d09e3e8901a307499b2464e16285ca8d1e4480c1c1848b0e20504000410507cbcf3 ++
      wordBlock 7 3 0xe1d32).toArray

theorem row2476_length : List.length beta1betaModes.m856.bad = 123 := by decide +kernel

theorem row2476_window0 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,4,3,2,6,5],[1,0,4,3,2,6,5]⟩ (stencil GateBits.models[3]! 856).kinds (stencil GateBits.models[3]! 2476).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m856.bad beta1betaModes.m2476.bad row2476_addresses 0 100 = true := by decide +kernel

theorem row2476_window1 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,4,3,2,6,5],[1,0,4,3,2,6,5]⟩ (stencil GateBits.models[3]! 856).kinds (stencil GateBits.models[3]! 2476).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m856.bad beta1betaModes.m2476.bad row2476_addresses 100 23 = true := by decide +kernel

theorem row2476 : Transfer.Receipt (stencil GateBits.models[3]! 856) (stencil GateBits.models[3]! 2476)
    beta1betaModes.m856.bad beta1betaModes.m2476.bad := by
  refine ⟨.reverse,⟨[3,2,1,0,5,4],[1,0,4,3,2,6,5],[1,0,4,3,2,6,5]⟩,row2476_addresses,by decide +kernel,by decide +kernel,Transfer.checked_windows ?_⟩
  have h := (Transfer.window_join row2476_window0 row2476_window1)
  rw [row2476_length]
  exact h

theorem row2478 : Transfer.Receipt (stencil GateBits.models[3]! 832) (stencil GateBits.models[3]! 2478)
    beta1betaModes.m832.bad beta1betaModes.m2478.bad :=
  ⟨.reverse,⟨[3,2,1,0,5,4],[1,0,3,4,2,6,5],[1,0,4,2,3,6,5]⟩,(wordBlock 6 60 0x1050830016586955974d448e3d044d30a2c92061f9e3bdb7eb0d35cb3c6ebed9ebb29aa89a59228e17db75e720).toArray,
    by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem row2486 : Transfer.Receipt (stencil GateBits.models[3]! 866) (stencil GateBits.models[3]! 2486)
    beta1betaModes.m866.bad beta1betaModes.m2486.bad :=
  ⟨.reverse,⟨[3,2,1,0,5,4],[1,0,3,2,5,4],[1,0,3,2,5,4]⟩,(wordBlock 4 15 0x210edcba9876435).toArray,
    by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem row2490 : Transfer.Receipt (stencil GateBits.models[3]! 818) (stencil GateBits.models[3]! 2490)
    beta1betaModes.m818.bad beta1betaModes.m2490.bad :=
  ⟨.reverse,⟨[3,2,1,0,5,4],[1,0,3,2,5,4],[1,0,3,2,5,4]⟩,(wordBlock 6 33 0x81c61430811007e075e71969b6175564d445048f28930e34b).toArray,
    by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem row2502 : Transfer.Receipt (stencil GateBits.models[3]! 830) (stencil GateBits.models[3]! 2502)
    beta1betaModes.m830.bad beta1betaModes.m2502.bad :=
  ⟨.reverse,⟨[3,2,1,0,5,4],[1,0,3,2,5,4],[1,0,3,2,5,4]⟩,([]).toArray,
    by decide +kernel,by decide +kernel,by decide +kernel⟩

def row2516_addresses : Array Nat := (wordBlock 9 60 0xab52a7944a4d667b51864761b2188cc6171a8dc7a39288c4ca5b2289c4a29159649e5d1094c82472a95cbe2d30924962f268747e1f1983c22150981c120d057fc020501 ++
      wordBlock 9 60 0xc5df2fb78c15e71b92b863acd5daf582bf6ab158ed968ae5a6d75bb0d9ec965aacd28d4ca3cea73409fd06854da44ce874b9c562774ea9d52af3e9ad4a9f369bd6aa145 ++
      wordBlock 9 60 0xda6d76da7d86bf63b2d4eab6fadcbe63339ad36573b9cd2e5b45a4d1e7f3da0cde872177c262add85c45eae37fc0db71f87c3652e573ba5d7137ec05daf783c9e32df91 ++
      wordBlock 9 60 0x2b968aa4e269409e592e174a65e2c150743f240e4864423114923b238f8804b210f4823c250a0522a158d06a361b8904c2f180c464251709c5a38198b351b8d5ebb59b3 ++
      wordBlock 9 60 0x52ac1628f49211108047215168a46235028641a1d208941244c0683b9b8f471399fcda62319a8d26c3597cfc6433984e87b3c1e4f87d329d8cc6f381d4e4512b148b64c ++
      wordBlock 9 60 0x5e2f96ace5a2d96eb85cafda8c95daf584cf65b15a2c36934d94cc643018cc760b3564ab4e26944a353a8528955426d54934b25d329850291589d532a55ab357a793eae ++
      wordBlock 9 60 0x602c1a0e050240c050401c06040100002fd7f3edf8f47abd9eef1793e1f2fa79bbde0ec76ba5cce57439dd4eb77385c0e371371badf6db91bcda6cb55aed86b311a0ba ++
      wordBlock 9 21 0x2010888461f0e878341b0e0582a170c05032120983c2011).toArray

theorem row2516_length : List.length beta1betaModes.m3054.bad = 441 := by decide +kernel

theorem row2516_window0 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 3054).kinds (stencil GateBits.models[3]! 2516).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m3054.bad beta1betaModes.m2516.bad row2516_addresses 0 100 = true := by decide +kernel

theorem row2516_window1 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 3054).kinds (stencil GateBits.models[3]! 2516).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m3054.bad beta1betaModes.m2516.bad row2516_addresses 100 100 = true := by decide +kernel

theorem row2516_window2 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 3054).kinds (stencil GateBits.models[3]! 2516).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m3054.bad beta1betaModes.m2516.bad row2516_addresses 200 87 = true := by decide +kernel

theorem row2516_window3 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 3054).kinds (stencil GateBits.models[3]! 2516).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m3054.bad beta1betaModes.m2516.bad row2516_addresses 287 70 = true := by decide +kernel

theorem row2516_window4 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 3054).kinds (stencil GateBits.models[3]! 2516).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m3054.bad beta1betaModes.m2516.bad row2516_addresses 357 59 = true := by decide +kernel

theorem row2516_window5 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 3054).kinds (stencil GateBits.models[3]! 2516).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m3054.bad beta1betaModes.m2516.bad row2516_addresses 416 25 = true := by decide +kernel

theorem row2516 : Transfer.Receipt (stencil GateBits.models[3]! 3054) (stencil GateBits.models[3]! 2516)
    beta1betaModes.m3054.bad beta1betaModes.m2516.bad := by
  refine ⟨.reverse,⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩,row2516_addresses,by decide +kernel,by decide +kernel,Transfer.checked_windows ?_⟩
  have h := (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join row2516_window0 row2516_window1) row2516_window2) row2516_window3) row2516_window4) row2516_window5)
  rw [row2516_length]
  exact h

def row2522_addresses : Array Nat := (wordBlock 10 60 0x9fe89a4ea39ce949d68ba7699a4a71a2a82a6e83a5e85a626a9ae879ee72a72819ea5597a65922509666191a5396e6391e4f9825296a5d992519325699a579365f9265c92a6293a4b95258 ++
      wordBlock 10 60 0xb66dfaf6c4b16b1b4eb7b76c3aaab6afedeabeb0b06e0b26abb46c2b3ed0afac89e288a3e8ea42919ba6d9be70a5680a5a9a9e68ca7a69a82a19b267a1268a7e76a1aa29d277a367d9f27e ++
      wordBlock 10 60 0xc1af6b8705c36efc2b0eb9711be6ffb8af2b9aedbbae4bab08c26f8c0b03c06c6b52b8af2c7b6aa7a9aa9aa2b3acab5ad2aeb5ed8a92a5b6eacb2ac0aeaccb2eceb36d5b72adae6d6aeed2 ++
      wordBlock 10 60 0xc973fd0747c7b27ca32aca739d031fceb20cbb35ce33ccb74ccaf4ed231bccf2cd3746d0b49c5315c7323d2f24bc2e7ba6ebc12ecc1ef3beef4bd6fdbfb0fc42f7c030bbeb0cbc6fcba2e3 ++
      wordBlock 10 60 0xdef56dd358d8f64d7f67dd768dcf78dc751d8b6fdfb65d7755d6b66d4372d875ed8353d536cdb752df37dd6743c5f18c6b19c872fcc332cc736c8b3dcfb12c4f16d131dc9b4acd337cef45 ++
      wordBlock 10 60 0xe4b8fe47aee1393e6b96e03a1e7397e77ace23a6eb79ee7fafec3a2e9fa8eaf8de979bea790e0b98e67a3e1b81e83a4eab87e278ae0f94e5785de76bdeb57d3f7fda76adbb70d6f5cddb77 ++
      wordBlock 10 60 0x1fc812307c1f89d2a0a7200ae2b49c2347b2489326ca41d875218782789f2109a2bc851f48920c8a24091264a22208228c661cc691c46a1ac651b06e1bc641c07218c741b46819f8be338e ++
      wordBlock 10 60 0x334d12f4b62dcc0370b02e8ca2ecd72f0c1308b8324cc374b22c4e5320d53a4d62d0d92ccea2f8bf368d231ce8360cf338d321c952509625ca02a8a92acac294a11e47a2388f2608b29877 ++
      wordBlock 10 60 0x3fd144091745919461253b8fc411273cd06441203ad09449134012440cf14a8ef430ed3c8fa4690f3d8f94051b4751f4451c434b52e4d036cdf380e1388c3310c5318de38ce4350e639ccb ++
      wordBlock 10 60 0x5093951d635595756553551624c9485752c4b54e50d444ed2e4dd465555c5294b56935581454e9645955b4c536585264a129485223b10e3dd233ed153c0fd4291e4150b3d0f541d083e0fe ++
      wordBlock 10 60 0x615965997c64d985c59a66d9c675675cd7d635695d5a35dd845e1685ad7262d9e5e98e67d7b5b5805b98c69597681a257d334d14c579384f93f5054053d50549515252b4f14d5612f4c13d ++
      wordBlock 10 60 0x69db5701c1709c3735d871ddc725d06b9d3755e0711b66e9d16c5ac779be715c872daf6a1aa719b26b5bb6197e5fd825b19065587621916496f5c189665a15d194691765a9816297960d8f ++
      wordBlock 10 60 0x812057f9fb7f5fc819ff80deb7e9ea7c1f47cdef7d5f77b1f87b5e679de87c5f27a5ee7d9f96e1b06f1df75dd976ddd6cdb4785e26fdab6dde46e5ce73dca749e5731d46a5da699bd759e3 ++
      wordBlock 10 60 0x916448fa3f8da328ce348d6378e6388ee3a8be308aa2b8c62689e23896248a62c8a22d8ba1f8661c86a2286e1e876208860e8461285a1784e148620a8320b8361583e1081e008060882602 ++
      wordBlock 10 60 0xe8421042d0ac2c0b82f0c031094260a0270a4320a823090150641f06c1d0501308016068170601e070220840800c0b03c0c014120340e01007018100440a02402000018f23d9024190a43 ++
      wordBlock 10 45 0x551585c174571785f1605a16c591846018853150471204a12c491304d1404513c461444e14843110330d0360dc3d0e0390ec350f03f1003e).toArray

theorem row2522_length : List.length beta1betaModes.m3060.bad = 945 := by decide +kernel

theorem row2522_window0 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 3060).kinds (stencil GateBits.models[3]! 2522).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m3060.bad beta1betaModes.m2522.bad row2522_addresses 0 100 = true := by decide +kernel

theorem row2522_window1 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 3060).kinds (stencil GateBits.models[3]! 2522).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m3060.bad beta1betaModes.m2522.bad row2522_addresses 100 100 = true := by decide +kernel

theorem row2522_window2 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 3060).kinds (stencil GateBits.models[3]! 2522).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m3060.bad beta1betaModes.m2522.bad row2522_addresses 200 87 = true := by decide +kernel

theorem row2522_window3 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 3060).kinds (stencil GateBits.models[3]! 2522).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m3060.bad beta1betaModes.m2522.bad row2522_addresses 287 70 = true := by decide +kernel

theorem row2522_window4 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 3060).kinds (stencil GateBits.models[3]! 2522).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m3060.bad beta1betaModes.m2522.bad row2522_addresses 357 59 = true := by decide +kernel

theorem row2522_window5 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 3060).kinds (stencil GateBits.models[3]! 2522).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m3060.bad beta1betaModes.m2522.bad row2522_addresses 416 53 = true := by decide +kernel

theorem row2522_window6 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 3060).kinds (stencil GateBits.models[3]! 2522).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m3060.bad beta1betaModes.m2522.bad row2522_addresses 469 48 = true := by decide +kernel

theorem row2522_window7 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 3060).kinds (stencil GateBits.models[3]! 2522).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m3060.bad beta1betaModes.m2522.bad row2522_addresses 517 44 = true := by decide +kernel

theorem row2522_window8 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 3060).kinds (stencil GateBits.models[3]! 2522).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m3060.bad beta1betaModes.m2522.bad row2522_addresses 561 41 = true := by decide +kernel

theorem row2522_window9 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 3060).kinds (stencil GateBits.models[3]! 2522).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m3060.bad beta1betaModes.m2522.bad row2522_addresses 602 39 = true := by decide +kernel

theorem row2522_window10 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 3060).kinds (stencil GateBits.models[3]! 2522).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m3060.bad beta1betaModes.m2522.bad row2522_addresses 641 36 = true := by decide +kernel

theorem row2522_window11 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 3060).kinds (stencil GateBits.models[3]! 2522).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m3060.bad beta1betaModes.m2522.bad row2522_addresses 677 35 = true := by decide +kernel

theorem row2522_window12 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 3060).kinds (stencil GateBits.models[3]! 2522).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m3060.bad beta1betaModes.m2522.bad row2522_addresses 712 33 = true := by decide +kernel

theorem row2522_window13 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 3060).kinds (stencil GateBits.models[3]! 2522).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m3060.bad beta1betaModes.m2522.bad row2522_addresses 745 32 = true := by decide +kernel

theorem row2522_window14 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 3060).kinds (stencil GateBits.models[3]! 2522).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m3060.bad beta1betaModes.m2522.bad row2522_addresses 777 30 = true := by decide +kernel

theorem row2522_window15 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 3060).kinds (stencil GateBits.models[3]! 2522).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m3060.bad beta1betaModes.m2522.bad row2522_addresses 807 29 = true := by decide +kernel

theorem row2522_window16 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 3060).kinds (stencil GateBits.models[3]! 2522).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m3060.bad beta1betaModes.m2522.bad row2522_addresses 836 28 = true := by decide +kernel

theorem row2522_window17 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 3060).kinds (stencil GateBits.models[3]! 2522).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m3060.bad beta1betaModes.m2522.bad row2522_addresses 864 28 = true := by decide +kernel

theorem row2522_window18 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 3060).kinds (stencil GateBits.models[3]! 2522).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m3060.bad beta1betaModes.m2522.bad row2522_addresses 892 27 = true := by decide +kernel

theorem row2522_window19 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 3060).kinds (stencil GateBits.models[3]! 2522).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m3060.bad beta1betaModes.m2522.bad row2522_addresses 919 26 = true := by decide +kernel

theorem row2522 : Transfer.Receipt (stencil GateBits.models[3]! 3060) (stencil GateBits.models[3]! 2522)
    beta1betaModes.m3060.bad beta1betaModes.m2522.bad := by
  refine ⟨.reverse,⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩,row2522_addresses,by decide +kernel,by decide +kernel,Transfer.checked_windows ?_⟩
  have h := (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join row2522_window0 row2522_window1) row2522_window2) row2522_window3) row2522_window4) row2522_window5) row2522_window6) row2522_window7) row2522_window8) row2522_window9) row2522_window10) row2522_window11) row2522_window12) row2522_window13) row2522_window14) row2522_window15) row2522_window16) row2522_window17) row2522_window18) row2522_window19)
  rw [row2522_length]
  exact h

end Seven.GateSheet.beta1betaTransfers60
