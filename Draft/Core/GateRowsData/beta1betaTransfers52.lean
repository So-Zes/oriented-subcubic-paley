module

public import Draft.Core.GateRowsData.alpha1betaModesPart0
public import Draft.Core.GateRowsData.alpha1betaModesPart1
public import Draft.Core.GateRowsData.alpha1betaModesPart3
public import Draft.Core.GateRowsData.alpha1betaModesPart4
public import Draft.Core.GateRowsData.alpha1betaModesPart5
public import Draft.Core.GateRowsData.alpha1betaModesPart6
public import Draft.Core.GateRowsData.beta1betaModesPart2
public import Draft.Core.GateRowsData.beta1betaModesPart3
public import Draft.Core.GateRowsData.beta1betaModesPart4
public import Draft.Core.GateTransferReceipt

@[expose] public section

/-! # Rule maps and permuted exception indices on the printed elementary gate -/

namespace Seven.GateSheet.beta1betaTransfers52

open GateBits

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def row1472_addresses : Array Nat := (wordBlock 8 60 0x2672d00b9fe39859bc43c0d4710cdbea5842b588e6a62170a520a4a36d6c22a2cace676616cd1557cc14cb118f51502c8e2b418d2a8c8b1c2817232f ++
      wordBlock 8 60 0x9a6096524b40b327bf7fd678d36b9e685f134a49e5775ebe488adf76cf6ed85d47b01d75d76a9c5c941246745b93e806ba45b4c2dd739b5a44b63fb1 ++
      wordBlock 8 60 0x3d1ac1e13c192984018786008583807c6fda636253af4db91eec7bd1d90aa1a00f9909e461979256552ee991541f2d904cab03aeadac02dea77a7969 ++
      wordBlock 8 60 0xf1f0f33231f4f5f63738f7f87e9d6595c8c7c608c907c5c41005bb04c34fb889e7aa3b1824a9a83a3925dc0ed50deb7dd282811b64bd4eb7b2e0e23e ++
      wordBlock 8 9 0xf23633ee30edef3534).toArray

theorem row1472_length : List.length alpha1betaModes.m613.bad = 249 := by decide +kernel

theorem row1472_window0 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[4,0,2,3,1,5],[1,4,2,3,0,5]⟩ (stencil GateBits.models[1]! 613).kinds (stencil GateBits.models[3]! 1472).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m613.bad beta1betaModes.m1472.bad row1472_addresses 0 100 = true := by decide +kernel

theorem row1472_window1 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[4,0,2,3,1,5],[1,4,2,3,0,5]⟩ (stencil GateBits.models[1]! 613).kinds (stencil GateBits.models[3]! 1472).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m613.bad beta1betaModes.m1472.bad row1472_addresses 100 100 = true := by decide +kernel

theorem row1472_window2 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[4,0,2,3,1,5],[1,4,2,3,0,5]⟩ (stencil GateBits.models[1]! 613).kinds (stencil GateBits.models[3]! 1472).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m613.bad beta1betaModes.m1472.bad row1472_addresses 200 49 = true := by decide +kernel

theorem row1472 : Transfer.Receipt (stencil GateBits.models[1]! 613) (stencil GateBits.models[3]! 1472)
    alpha1betaModes.m613.bad beta1betaModes.m1472.bad := by
  refine ⟨.restore ⟨0,4,1,0⟩,⟨[1,0,2,3,0,4],[4,0,2,3,1,5],[1,4,2,3,0,5]⟩,row1472_addresses,by decide +kernel,by decide +kernel,Transfer.checked_windows ?_⟩
  have h := (Transfer.window_join (Transfer.window_join row1472_window0 row1472_window1) row1472_window2)
  rw [row1472_length]
  exact h

theorem row1474 : Transfer.Receipt (stencil GateBits.models[1]! 631) (stencil GateBits.models[3]! 1474)
    alpha1betaModes.m631.bad beta1betaModes.m1474.bad :=
  ⟨.restore ⟨0,4,1,0⟩,⟨[1,0,2,3,0,4],[4,0,2,3,1,5],[1,4,2,3,0,5]⟩,(wordBlock 7 60 0x781c334665090202d5bb6009129d36edd054c9d40406e5c2b58891b2625d0b0203851e34b54af223cc9540346161624c1f5ca899c ++
      wordBlock 7 6 0x20c07ef9e88).toArray,
    by decide +kernel,by decide +kernel,by decide +kernel⟩

def row1480_addresses : Array Nat := (wordBlock 8 60 0xc21c2da1063704c9389d30205b1fc539317a602cc48a5f2b673f7289cbb6c37fc67d4c41623d9476995d4ba9c1936c96ad75613e95694e3b281e3446 ++
      wordBlock 8 60 0x7cc7bf9c4945365a356650b4b3654faa2721632687abb9b28fa58db5a27b15a06874329f129ea4297311c8cd05a3b77717cc793c0e8bce2e8433b1 ++
      wordBlock 8 60 0xba8c2aafbe190824a62291b818406e020a6d6bbd25ca1d485c475ea843803aa70d9b97ac0f4ab009789a1b0744714292c01a2f8301ae16820c817e98 ++
      wordBlock 8 30 0x53d0525654cf585957d155514d85bc0b8e1070bb03906a6486236f881413).toArray

theorem row1480_length : List.length alpha1betaModes.m605.bad = 210 := by decide +kernel

theorem row1480_window0 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[4,0,2,3,1,5],[1,4,2,3,0,5]⟩ (stencil GateBits.models[1]! 605).kinds (stencil GateBits.models[3]! 1480).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m605.bad beta1betaModes.m1480.bad row1480_addresses 0 100 = true := by decide +kernel

theorem row1480_window1 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[4,0,2,3,1,5],[1,4,2,3,0,5]⟩ (stencil GateBits.models[1]! 605).kinds (stencil GateBits.models[3]! 1480).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m605.bad beta1betaModes.m1480.bad row1480_addresses 100 100 = true := by decide +kernel

theorem row1480_window2 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[4,0,2,3,1,5],[1,4,2,3,0,5]⟩ (stencil GateBits.models[1]! 605).kinds (stencil GateBits.models[3]! 1480).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m605.bad beta1betaModes.m1480.bad row1480_addresses 200 10 = true := by decide +kernel

theorem row1480 : Transfer.Receipt (stencil GateBits.models[1]! 605) (stencil GateBits.models[3]! 1480)
    alpha1betaModes.m605.bad beta1betaModes.m1480.bad := by
  refine ⟨.restore ⟨0,4,1,0⟩,⟨[1,0,2,3,0,4],[4,0,2,3,1,5],[1,4,2,3,0,5]⟩,row1480_addresses,by decide +kernel,by decide +kernel,Transfer.checked_windows ?_⟩
  have h := (Transfer.window_join (Transfer.window_join row1480_window0 row1480_window1) row1480_window2)
  rw [row1480_length]
  exact h

theorem row1490 : Transfer.Receipt (stencil GateBits.models[1]! 615) (stencil GateBits.models[3]! 1490)
    alpha1betaModes.m615.bad beta1betaModes.m1490.bad :=
  ⟨.restore ⟨0,4,1,0⟩,⟨[1,0,2,3,0,4],[4,0,2,3,1,5],[1,4,2,3,0,5]⟩,(wordBlock 7 60 0xd21a05a0ae3ba4224795553931a729501096dd21232d519130a451f8d16b9e1c5ea9d1a598433830a41362c9bc77326b364f9751 ++
      wordBlock 7 30 0x2227f62101a50002f5ab0449a7118d6075013d9ea03a794e2cb6).toArray,
    by decide +kernel,by decide +kernel,by decide +kernel⟩

def row1492_addresses : Array Nat := (wordBlock 8 60 0xb05374b555e5a012a366b7a742956803e424d6c822322213d4745417e7b787503201f1d1c041b625f5b641a190908171615130e12110d100f512532 ++
      wordBlock 8 60 0x660267615d2818075250312e2d3883813f2f437f7d793c77001e72714a0c495326243435576d6e68697c764f7363605c656f0670140a3027332c3958 ++
      wordBlock 8 21 0x878a85868b89848c882b4e4c5459406a4846443a3b).toArray

theorem row1492_length : List.length alpha1betaModes.m633.bad = 141 := by decide +kernel

theorem row1492_window0 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[4,0,2,3,1,5],[1,4,2,3,0,5]⟩ (stencil GateBits.models[1]! 633).kinds (stencil GateBits.models[3]! 1492).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m633.bad beta1betaModes.m1492.bad row1492_addresses 0 100 = true := by decide +kernel

theorem row1492_window1 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[4,0,2,3,1,5],[1,4,2,3,0,5]⟩ (stencil GateBits.models[1]! 633).kinds (stencil GateBits.models[3]! 1492).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m633.bad beta1betaModes.m1492.bad row1492_addresses 100 41 = true := by decide +kernel

theorem row1492 : Transfer.Receipt (stencil GateBits.models[1]! 633) (stencil GateBits.models[3]! 1492)
    alpha1betaModes.m633.bad beta1betaModes.m1492.bad := by
  refine ⟨.restore ⟨0,4,1,0⟩,⟨[1,0,2,3,0,4],[4,0,2,3,1,5],[1,4,2,3,0,5]⟩,row1492_addresses,by decide +kernel,by decide +kernel,Transfer.checked_windows ?_⟩
  have h := (Transfer.window_join row1492_window0 row1492_window1)
  rw [row1492_length]
  exact h

theorem row1496 : Transfer.Receipt (stencil GateBits.models[1]! 589) (stencil GateBits.models[3]! 1496)
    alpha1betaModes.m589.bad beta1betaModes.m1496.bad :=
  ⟨.restore ⟨0,4,1,0⟩,⟨[1,0,2,3,0,4],[4,0,3,1,2,5],[1,3,4,2,0,5]⟩,(wordBlock 6 60 0x63635a106cb390714ae8cdd04545523ceee12c95d9e397a07dd89c6ebaa9b31a269f5bb04e5bc05a3b41234083).toArray,
    by decide +kernel,by decide +kernel,by decide +kernel⟩

def row1498_addresses : Array Nat := (wordBlock 10 60 0x749d1725c751e631410c9fe4a91a559525394a4e8ce3290e428ea368d2ac9924b93e3b8dcc3c1115bc83eb8adeb76d9ba2e7b8ecfb3ac6b16d3b4ad081336795df751cad92f3b7ee4b1ed4 ++
      wordBlock 10 60 0x1f889bd43fb86e6b26d68185f270a579de1759cc30af4b82e5b22d53ba66144e7936518f63999511932508f2388153f799e0755cb244723820317940884d0769e97a1e478de2779c675dd3 ++
      wordBlock 10 60 0xa72edc433c61c7624cba388f44a40d18052cb57b1d0b001d7a5e60c5e2face47c1f47b1e9c29d91ac25866158460d826057f5f97d5dd765cd727aa56a6eeacbf3b5c473248b43850748806 ++
      wordBlock 10 60 0xc311d0da778b2b997c1b7da5ea82b0c633d67477258bb358f74b414962d714c40a758c251240398b62a6caad8983c9a26c98265c0c08c08599c66d9a6659865d95651936418f639887c657 ++
      wordBlock 10 60 0x36cfc4c41c9a1359f30d478378b659b6061c68d7151377fe007f9fa7e5f77e3190641805c16054b1be6aeccb31ceb21c831fc7b1dc8f22c5b15c4f12c471cc5f5e6e51fc0e679f43a4da7b ++
      wordBlock 10 60 0xaeb27d29b41e48a2b0de40532089fb7c80f7ae4418841cf9a6370f8075a5691a3bba6fd88e6394e438dbc8753a9e1b36c9b16c1af6b9ac6adaa6a5a86899f80660a16b1c93406787825ca8 ++
      wordBlock 10 60 0x2fec3b0ab8aeebeaf6bcd2c2709825090233e6082f61fa113d135fc7b245a99be4ee6ece363d835fd4f52d4750d3f4ed5348d1f46d1743d0b4981cbe87a834f04c9fa1a0e21789a0289686 ++
      wordBlock 10 60 0x76455a346daa2a7abe95a5293a6698a5e96a2688a1e92a468fa2b356e8ce83b618830113af04261bc38cc0ef0871627a2ec4caf576d46c240af37d034cc29afeb27d6e9021d810b4c22c63 ++
      wordBlock 10 60 0x3658d3da1050a6a15a804e6790c1349841ea952fa92a27f6a13612e974107be5cad9a0ad4a96465b3d5747b92310d0a8c2318be288ae2a8a68c0b82d0b02b0a925bc5088730f3343cb02b3 ++
      wordBlock 10 60 0x43b069c512436f71170b0cb5a41759d562ed606e41102adc20bb00984a0d5113e9ac571103d52c31d353007c1a4981184eadc1f05192a350e48506113b5c146119451bf45db647344684fe ++
      wordBlock 10 60 0x3a2b444f338506b45859298a1234abb28039d6cb3b0eb3a8e9442dc196739b44f43d0bbe04646c330bcfa0871b4180a89274d9622163569c8886f4d3350cf6ecd26dcc91bda72ab145d4b6 ++
      wordBlock 10 60 0x529c351945beca46e14ca408e649285f120314c48286788efc32e180d32aca4aec96c1ca08c2b4bc7cc127c00b82447926dacb2cd8d400198a7cd0a29e88f400ffd05adcfcfb988fd256cc ++
      wordBlock 10 60 0xa79277d12a1d4a39685bbd9dd91f5b905c8006404e1481a48612c801c0f30123e8ff5cbfe1527ca02749ea0afecde8112326319dc31cc182c6816afdbbc3932035a38282e4132c80c71149 ++
      wordBlock 10 60 0xddf75dcf74ee3981fded1aa6976e9ab6dd0b44023285caa8f23c30a374da2dcb8cc180cb8b3bacb573c5d3444a3c4ef35521015cdaa70073a702108520c8221c492075d864714b12ba7d96 ++
      wordBlock 10 60 0xf076a55556571655a16d53b83e13aee8ba0e879ee7fc5ebfad5815fdb162ea7a8eafaaefb79e2b99e779ceb3bdda15456d5e585675b14de9fa6effc0ef3bbe23b9e2787e1786eeb9bddb97 ++
      wordBlock 10 60 0xe8f6756558e0b78e6bb7f13965c16fdb951ed7b6ecbb1df77edef7ced36fdc381e57a5ecfc3dad505695d5996b5b94fdc772f096a5a76d55f94e4b8fe438de3b8be3393deb7fe0391e93b0 ++
      wordBlock 10 6 0xda56458f6654d52).toArray

theorem row1498_length : List.length alpha1betaModes.m607.bad = 966 := by decide +kernel

theorem row1498_window0 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[5,0,3,4,1,2,6],[1,4,5,2,3,0,6]⟩ (stencil GateBits.models[1]! 607).kinds (stencil GateBits.models[3]! 1498).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m607.bad beta1betaModes.m1498.bad row1498_addresses 0 100 = true := by decide +kernel

theorem row1498_window1 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[5,0,3,4,1,2,6],[1,4,5,2,3,0,6]⟩ (stencil GateBits.models[1]! 607).kinds (stencil GateBits.models[3]! 1498).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m607.bad beta1betaModes.m1498.bad row1498_addresses 100 100 = true := by decide +kernel

theorem row1498_window2 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[5,0,3,4,1,2,6],[1,4,5,2,3,0,6]⟩ (stencil GateBits.models[1]! 607).kinds (stencil GateBits.models[3]! 1498).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m607.bad beta1betaModes.m1498.bad row1498_addresses 200 87 = true := by decide +kernel

theorem row1498_window3 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[5,0,3,4,1,2,6],[1,4,5,2,3,0,6]⟩ (stencil GateBits.models[1]! 607).kinds (stencil GateBits.models[3]! 1498).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m607.bad beta1betaModes.m1498.bad row1498_addresses 287 70 = true := by decide +kernel

theorem row1498_window4 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[5,0,3,4,1,2,6],[1,4,5,2,3,0,6]⟩ (stencil GateBits.models[1]! 607).kinds (stencil GateBits.models[3]! 1498).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m607.bad beta1betaModes.m1498.bad row1498_addresses 357 59 = true := by decide +kernel

theorem row1498_window5 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[5,0,3,4,1,2,6],[1,4,5,2,3,0,6]⟩ (stencil GateBits.models[1]! 607).kinds (stencil GateBits.models[3]! 1498).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m607.bad beta1betaModes.m1498.bad row1498_addresses 416 53 = true := by decide +kernel

theorem row1498_window6 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[5,0,3,4,1,2,6],[1,4,5,2,3,0,6]⟩ (stencil GateBits.models[1]! 607).kinds (stencil GateBits.models[3]! 1498).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m607.bad beta1betaModes.m1498.bad row1498_addresses 469 48 = true := by decide +kernel

theorem row1498_window7 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[5,0,3,4,1,2,6],[1,4,5,2,3,0,6]⟩ (stencil GateBits.models[1]! 607).kinds (stencil GateBits.models[3]! 1498).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m607.bad beta1betaModes.m1498.bad row1498_addresses 517 44 = true := by decide +kernel

theorem row1498_window8 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[5,0,3,4,1,2,6],[1,4,5,2,3,0,6]⟩ (stencil GateBits.models[1]! 607).kinds (stencil GateBits.models[3]! 1498).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m607.bad beta1betaModes.m1498.bad row1498_addresses 561 41 = true := by decide +kernel

theorem row1498_window9 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[5,0,3,4,1,2,6],[1,4,5,2,3,0,6]⟩ (stencil GateBits.models[1]! 607).kinds (stencil GateBits.models[3]! 1498).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m607.bad beta1betaModes.m1498.bad row1498_addresses 602 39 = true := by decide +kernel

theorem row1498_window10 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[5,0,3,4,1,2,6],[1,4,5,2,3,0,6]⟩ (stencil GateBits.models[1]! 607).kinds (stencil GateBits.models[3]! 1498).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m607.bad beta1betaModes.m1498.bad row1498_addresses 641 36 = true := by decide +kernel

theorem row1498_window11 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[5,0,3,4,1,2,6],[1,4,5,2,3,0,6]⟩ (stencil GateBits.models[1]! 607).kinds (stencil GateBits.models[3]! 1498).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m607.bad beta1betaModes.m1498.bad row1498_addresses 677 35 = true := by decide +kernel

theorem row1498_window12 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[5,0,3,4,1,2,6],[1,4,5,2,3,0,6]⟩ (stencil GateBits.models[1]! 607).kinds (stencil GateBits.models[3]! 1498).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m607.bad beta1betaModes.m1498.bad row1498_addresses 712 33 = true := by decide +kernel

theorem row1498_window13 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[5,0,3,4,1,2,6],[1,4,5,2,3,0,6]⟩ (stencil GateBits.models[1]! 607).kinds (stencil GateBits.models[3]! 1498).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m607.bad beta1betaModes.m1498.bad row1498_addresses 745 32 = true := by decide +kernel

theorem row1498_window14 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[5,0,3,4,1,2,6],[1,4,5,2,3,0,6]⟩ (stencil GateBits.models[1]! 607).kinds (stencil GateBits.models[3]! 1498).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m607.bad beta1betaModes.m1498.bad row1498_addresses 777 30 = true := by decide +kernel

theorem row1498_window15 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[5,0,3,4,1,2,6],[1,4,5,2,3,0,6]⟩ (stencil GateBits.models[1]! 607).kinds (stencil GateBits.models[3]! 1498).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m607.bad beta1betaModes.m1498.bad row1498_addresses 807 29 = true := by decide +kernel

theorem row1498_window16 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[5,0,3,4,1,2,6],[1,4,5,2,3,0,6]⟩ (stencil GateBits.models[1]! 607).kinds (stencil GateBits.models[3]! 1498).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m607.bad beta1betaModes.m1498.bad row1498_addresses 836 28 = true := by decide +kernel

theorem row1498_window17 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[5,0,3,4,1,2,6],[1,4,5,2,3,0,6]⟩ (stencil GateBits.models[1]! 607).kinds (stencil GateBits.models[3]! 1498).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m607.bad beta1betaModes.m1498.bad row1498_addresses 864 28 = true := by decide +kernel

theorem row1498_window18 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[5,0,3,4,1,2,6],[1,4,5,2,3,0,6]⟩ (stencil GateBits.models[1]! 607).kinds (stencil GateBits.models[3]! 1498).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m607.bad beta1betaModes.m1498.bad row1498_addresses 892 27 = true := by decide +kernel

theorem row1498_window19 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[5,0,3,4,1,2,6],[1,4,5,2,3,0,6]⟩ (stencil GateBits.models[1]! 607).kinds (stencil GateBits.models[3]! 1498).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m607.bad beta1betaModes.m1498.bad row1498_addresses 919 26 = true := by decide +kernel

theorem row1498_window20 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[5,0,3,4,1,2,6],[1,4,5,2,3,0,6]⟩ (stencil GateBits.models[1]! 607).kinds (stencil GateBits.models[3]! 1498).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m607.bad beta1betaModes.m1498.bad row1498_addresses 945 21 = true := by decide +kernel

theorem row1498 : Transfer.Receipt (stencil GateBits.models[1]! 607) (stencil GateBits.models[3]! 1498)
    alpha1betaModes.m607.bad beta1betaModes.m1498.bad := by
  refine ⟨.restore ⟨0,4,1,0⟩,⟨[1,0,2,3,0,4],[5,0,3,4,1,2,6],[1,4,5,2,3,0,6]⟩,row1498_addresses,by decide +kernel,by decide +kernel,Transfer.checked_windows ?_⟩
  have h := (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join row1498_window0 row1498_window1) row1498_window2) row1498_window3) row1498_window4) row1498_window5) row1498_window6) row1498_window7) row1498_window8) row1498_window9) row1498_window10) row1498_window11) row1498_window12) row1498_window13) row1498_window14) row1498_window15) row1498_window16) row1498_window17) row1498_window18) row1498_window19) row1498_window20)
  rw [row1498_length]
  exact h

theorem row1500 : Transfer.Receipt (stencil GateBits.models[1]! 625) (stencil GateBits.models[3]! 1500)
    alpha1betaModes.m625.bad beta1betaModes.m1500.bad :=
  ⟨.restore ⟨0,4,1,0⟩,⟨[1,0,2,3,0,4],[4,0,3,1,2,5],[1,3,4,2,0,5]⟩,(wordBlock 4 12 0x9b12a3478056).toArray,
    by decide +kernel,by decide +kernel,by decide +kernel⟩

end Seven.GateSheet.beta1betaTransfers52
