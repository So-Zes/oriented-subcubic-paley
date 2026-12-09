module

public import Draft.Core.GateRowsData.alpha1betaModesPart0
public import Draft.Core.GateRowsData.alpha1betaModesPart6
public import Draft.Core.GateRowsData.beta1betaModesPart2
public import Draft.Core.GateRowsData.beta1betaModesPart3
public import Draft.Core.GateTransferReceipt

@[expose] public section

/-! # Rule maps and permuted exception indices on the printed elementary gate -/

namespace Seven.GateSheet.beta1betaTransfers9

open GateBits

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def row348_addresses : Array Nat := (wordBlock 9 60 0xcbe8ead1c8ec5ed71eb6bcab12bacd0aeb6aa353a5b79becea5f0dcfe86630fa7c162728a0d96e796a9cfb213fccc4a90f384c526f68c769ab5457449a673db85f3114d ++
      wordBlock 9 60 0xceb9e2187d03aa238ad162f1ade8560b36e271b91cadfc2ba71332c660e095277d56935b8c4bad9778fcc2dd7ab7dc64f36b95fae916965a6ed198d46ef0f0834a5b97f ++
      wordBlock 9 60 0xca3c60f2a6ee0731a5abc01f139afe46c16180d02c995b34228767cd3d2715cc7c0a06f5af3f6c7628ad7617807b3e5eefaa2431c19c733ee48dbbde4f3d4ac23861d86 ++
      wordBlock 9 60 0x1e8d822a80a29858924e105521f0e8f8401e6086480160b8bcf2542b111904923928909826abc84439dc8349229e4868f23c93addb349abb1dd5192d2df94ca8551fcff ++
      wordBlock 9 60 0x399d04c2b14a18c48e118904e553502100aa5d3298657420d50688458cd2c38500e474d80c0885a4e3c2c5a0751d8c40694698d00c976aa6d3a3c08285b2a3170051ed2 ++
      wordBlock 9 60 0x390353ebf67b5cceb829ad972c2038299cc60d968b65c289f0bc8c2fab434452798d20a4591d8a4043ea9cfe812c0310aab44980268d57140047b52964fc8210b585428 ++
      wordBlock 9 60 0x35aece0bd5a1980ab7649b012bc659c416be66b018861002c18a6d371bd982518118c87a48b1cee68438fc985d0922944ac6d0c92a6549839a80f6892d66b50aa683837 ++
      wordBlock 9 3 0x2653c69).toArray

theorem row348_length : List.length (alpha1betaModes.m1109.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1109).kinds)) = 423 := by decide +kernel

theorem row348_window0 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,3,2,1,5,4],[0,3,2,1,5,4]⟩ (stencil GateBits.models[10]! 1109).kinds (stencil GateBits.models[3]! 348).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1109.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1109).kinds)) beta1betaModes.m348.bad row348_addresses 0 100 = true := by decide +kernel

theorem row348_window1 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,3,2,1,5,4],[0,3,2,1,5,4]⟩ (stencil GateBits.models[10]! 1109).kinds (stencil GateBits.models[3]! 348).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1109.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1109).kinds)) beta1betaModes.m348.bad row348_addresses 100 100 = true := by decide +kernel

theorem row348_window2 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,3,2,1,5,4],[0,3,2,1,5,4]⟩ (stencil GateBits.models[10]! 1109).kinds (stencil GateBits.models[3]! 348).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1109.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1109).kinds)) beta1betaModes.m348.bad row348_addresses 200 87 = true := by decide +kernel

theorem row348_window3 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,3,2,1,5,4],[0,3,2,1,5,4]⟩ (stencil GateBits.models[10]! 1109).kinds (stencil GateBits.models[3]! 348).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1109.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1109).kinds)) beta1betaModes.m348.bad row348_addresses 287 70 = true := by decide +kernel

theorem row348_window4 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,3,2,1,5,4],[0,3,2,1,5,4]⟩ (stencil GateBits.models[10]! 1109).kinds (stencil GateBits.models[3]! 348).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1109.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1109).kinds)) beta1betaModes.m348.bad row348_addresses 357 59 = true := by decide +kernel

theorem row348_window5 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,3,2,1,5,4],[0,3,2,1,5,4]⟩ (stencil GateBits.models[10]! 1109).kinds (stencil GateBits.models[3]! 348).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1109.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1109).kinds)) beta1betaModes.m348.bad row348_addresses 416 7 = true := by decide +kernel

theorem row348 : Transfer.Receipt (stencil GateBits.models[10]! 1109) (stencil GateBits.models[3]! 348)
    (alpha1betaModes.m1109.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1109).kinds)) beta1betaModes.m348.bad := by
  refine ⟨.restore ⟨2,5,3,1⟩,⟨[3,2,0,1,4,0],[0,3,2,1,5,4],[0,3,2,1,5,4]⟩,row348_addresses,by decide +kernel,by decide +kernel,Transfer.checked_windows ?_⟩
  have h := (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join row348_window0 row348_window1) row348_window2) row348_window3) row348_window4) row348_window5)
  rw [row348_length]
  exact h

def row355_addresses : Array Nat := (wordBlock 10 60 0x6322879d55559575615a56d5c566096b1ad712298f1ae6bd7782a3d975b082d7897a0c5755e57d60589635916168ddb7fd4a99a7352e459d14c91a679d66891e489a676885dc8d5a495a00 ++
      wordBlock 10 60 0x6226a6258777a239662269e0380a6b6a1bf8923777d8a78225969e278de16a5c08e1aa5354e53d5054953551516adc189a3a70a4970e39811e57924a62de689e5b8157681a3b97207821e8 ++
      wordBlock 10 60 0x74df87edf966945519b984d8394dbb5c9846f147912659ca14685bd882346fa55951d67f5d960a1f75dda7f19f689d8521497f98668185855354d9375d2775d5738063695e58775a669678 ++
      wordBlock 10 60 0x4fd4065d6d5b21050a41741f5506636d2406d6428461b73dd1661b26cdd2939f493e50945f67dd436656e8716f605b7512439927184a1e5c1fa8ce525c61d66db87519d6da326719e6e9d5 ++
      wordBlock 10 60 0x5996763d924ee5f7ad794f66f9817c9860e729918ae2c8b62e4f1c992dec7b97a5eded64d945a97d8c16b5f9b14fa3f98a7083d7f7361a936316022f7bd967c99572dce73169931f07cdf1 ++
      wordBlock 10 60 0x4184b2dccf474b6470b82e46737c1709c2616d014ac280a441100ad32914108431dc76244da3b4781e41404813635c74e26d5966c4ea3e5a26e835c585a17862198a98e641c6721ea4e5e9 ++
      wordBlock 10 60 0x17c61330cd3b895464b12c07d1ec7c1f8be0b463415331893219096338650544a1fcf02009736cf23bcf33d0662c8b32d0dc374f1264984d02e0c02f0c4bf2049b378f6268f527016274b5 ++
      wordBlock 10 60 0x41274a52a1d02501000130022089e1344e27ca000c8321001014180c8680a85c4092d0ad2e4b1304c47a2b89224c9440d044552f1785d11046114472f42c12117124af32d184591a46c60 ++
      wordBlock 10 60 0x2f0572a0d6434e81603c3187229ca90f50c0303b3f0234943e31cc83248e084e93ec8f3a8fd164aa43c0e439104452603c220fc242ac7335d12364ac44c753acd83f8ff4005a3b01124128 ++
      wordBlock 10 60 0x6c6e220a5348e23e0bb1448a3052122d091403514808074f907920070530d8c2488c4151230e10a30c7034cd4354a63900a38ce53988c42c0b0dc71034200e45639c1f0e855234c53e924 ++
      wordBlock 10 33 0x3401c69478a20cc4f1a8a1300d041cba21ca3384f72911f1b0d11b4e006485218061ac1a0246f22508).toArray

theorem row355_length : List.length (alpha1betaModes.m1092.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1092).kinds)) = 633 := by decide +kernel

theorem row355_window0 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,4,1,3,2,6,5],[0,2,4,3,1,6,5]⟩ (stencil GateBits.models[10]! 1092).kinds (stencil GateBits.models[3]! 355).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1092.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1092).kinds)) beta1betaModes.m355.bad row355_addresses 0 100 = true := by decide +kernel

theorem row355_window1 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,4,1,3,2,6,5],[0,2,4,3,1,6,5]⟩ (stencil GateBits.models[10]! 1092).kinds (stencil GateBits.models[3]! 355).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1092.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1092).kinds)) beta1betaModes.m355.bad row355_addresses 100 100 = true := by decide +kernel

theorem row355_window2 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,4,1,3,2,6,5],[0,2,4,3,1,6,5]⟩ (stencil GateBits.models[10]! 1092).kinds (stencil GateBits.models[3]! 355).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1092.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1092).kinds)) beta1betaModes.m355.bad row355_addresses 200 87 = true := by decide +kernel

theorem row355_window3 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,4,1,3,2,6,5],[0,2,4,3,1,6,5]⟩ (stencil GateBits.models[10]! 1092).kinds (stencil GateBits.models[3]! 355).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1092.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1092).kinds)) beta1betaModes.m355.bad row355_addresses 287 70 = true := by decide +kernel

theorem row355_window4 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,4,1,3,2,6,5],[0,2,4,3,1,6,5]⟩ (stencil GateBits.models[10]! 1092).kinds (stencil GateBits.models[3]! 355).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1092.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1092).kinds)) beta1betaModes.m355.bad row355_addresses 357 59 = true := by decide +kernel

theorem row355_window5 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,4,1,3,2,6,5],[0,2,4,3,1,6,5]⟩ (stencil GateBits.models[10]! 1092).kinds (stencil GateBits.models[3]! 355).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1092.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1092).kinds)) beta1betaModes.m355.bad row355_addresses 416 53 = true := by decide +kernel

theorem row355_window6 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,4,1,3,2,6,5],[0,2,4,3,1,6,5]⟩ (stencil GateBits.models[10]! 1092).kinds (stencil GateBits.models[3]! 355).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1092.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1092).kinds)) beta1betaModes.m355.bad row355_addresses 469 48 = true := by decide +kernel

theorem row355_window7 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,4,1,3,2,6,5],[0,2,4,3,1,6,5]⟩ (stencil GateBits.models[10]! 1092).kinds (stencil GateBits.models[3]! 355).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1092.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1092).kinds)) beta1betaModes.m355.bad row355_addresses 517 44 = true := by decide +kernel

theorem row355_window8 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,4,1,3,2,6,5],[0,2,4,3,1,6,5]⟩ (stencil GateBits.models[10]! 1092).kinds (stencil GateBits.models[3]! 355).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1092.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1092).kinds)) beta1betaModes.m355.bad row355_addresses 561 41 = true := by decide +kernel

theorem row355_window9 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,4,1,3,2,6,5],[0,2,4,3,1,6,5]⟩ (stencil GateBits.models[10]! 1092).kinds (stencil GateBits.models[3]! 355).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1092.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1092).kinds)) beta1betaModes.m355.bad row355_addresses 602 31 = true := by decide +kernel

theorem row355 : Transfer.Receipt (stencil GateBits.models[10]! 1092) (stencil GateBits.models[3]! 355)
    (alpha1betaModes.m1092.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1092).kinds)) beta1betaModes.m355.bad := by
  refine ⟨.restore ⟨2,5,3,1⟩,⟨[3,2,0,1,4,0],[0,4,1,3,2,6,5],[0,2,4,3,1,6,5]⟩,row355_addresses,by decide +kernel,by decide +kernel,Transfer.checked_windows ?_⟩
  have h := (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join row355_window0 row355_window1) row355_window2) row355_window3) row355_window4) row355_window5) row355_window6) row355_window7) row355_window8) row355_window9)
  rw [row355_length]
  exact h

end Seven.GateSheet.beta1betaTransfers9
