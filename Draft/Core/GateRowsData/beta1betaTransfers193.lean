module

public import Draft.Core.GateRowsData.beta1betaModesPart0
public import Draft.Core.GateTransferReceipt

@[expose] public section

/-! # Rule maps and permuted exception indices on the printed elementary gate -/

namespace Seven.GateSheet.beta1betaTransfers193

open GateBits

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def row5364_addresses : Array Nat := (wordBlock 10 60 0x9023d9063f8fa509465996a4390a499224c9365294e5d9865c9825e98a5b97e449165895a5792a4b8ea3b91a478e2398da378aa2b8a2298c2318ca3388a238922589a278b22d8ba2f8d235 ++
      wordBlock 10 60 0xa36acaaaababeb1ac2b8ae6b6ade9ca6ea19f27da0282a06839fa849fe85a2e8a9b66e9ce749da7599e6b9aa689b2699be709e6779e287a1a719ca89a22639926599a7b9ea4e93e559523c ++
      wordBlock 10 60 0xb16e8ba6c6b2ac7b2ec8b26d3b4accb36ebbaaecb3acfaf2bab02beaf6bbb06bfa3e90a7a9dab6aeb0ac3a8aa4a8ea5a9aa7aceb2aa2a9ad6b4a3293a6294a4695a5a97a4a9fa829aa668e ++
      wordBlock 10 60 0xc4314c5711c5b12bbaefbc2f1c1302c1b08c1703c1f09c6319c8321c6b1bc8b24c8ef4bf2fdbef0ac370bc331cc76d5b52d8b66e6b9ed0b46d7b5adcb82ddb86dab7adbb7ee2b8ee4b96c4 ++
      wordBlock 10 60 0xc9b27ce73ad374fd4753d3b50d4b54cef3ccb32dd1b48d1f49d5756d6f5cca329cff40cbb2fcc33dcfb41d0f42d2b58d5f59d6af5bdef6be2febff0ec3f1ec7eedbcaf3be6fac0301c4f17 ++
      wordBlock 10 60 0x2a8ae2c0ad2acaf2c4a829ca9298b22d0b32d4b62dc9c2689e2809d26c9f284a3294a22909224c912409726496260952508d2308f2388b22b25cab2bcc735cdb32cdf38ccf34d1345d2f4c ++
      wordBlock 10 60 0x3dcf83e4fa40d043b0d7358d8364e83a8e93acdc378dd37ce0388e4398e138ce539cda36cd1348c7320ca338cb324cd330d3350d52f8c02f4bf33cd0304c230cc4314c62f0b92ecb82e8ac ++
      wordBlock 10 60 0x4bd254912a4ad304c5344d5284a52c4b5384e50b4350c439134791f41d08451154250a43d10461164691746d19445124711d418f13d4f23d8f33d1053f0fb3f4ff3f9003b4ee405023bcf0 ++
      wordBlock 10 60 0x5a169591655896659d6b5a95f5796c5b55d5714a52d4c53554555595614e5414f54553549575595b569465054251d43501445153f4f9485253a4ed21481364dd234892649d324cd3c4f52e ++
      wordBlock 10 60 0x651a268da76998761997675986799967d966719b669a56917e5fd8962180611816158260da06858b6358f6458a6318e641a96a1755d1785f56f5c56e5c17c5ed725cd775d97a5e56158163 ++
      wordBlock 10 60 0x789f57d1d5751d8765e97a1e77ade47b1e57b5e67a9cd745ce731d073dd675db46cdc6715ac6b5af6c1b26c5b76e1bc6d5b96e9b66edbe6f5c7725c86b9c0709bf705ab6a9c470d9364995 ++
      wordBlock 10 60 0x8160a82dfa7e1fc7e5fd7ee0e83e0c835fe7fe1084a1485a1184e1585e008060280e0681e1887a1a8821987e1b8861c87608825ee7bdf17c1f37c9cb729da76dd274ddd77de178ddc779e0 ++
      wordBlock 10 60 0x1202f0b81f078310c0370d8230842509c2208024098290b42a0ac280b0320cc180681906c350d01d0701505c1405800008030041104c1004804018070140d03c0c038080280902df67de04 ++
      wordBlock 10 60 0x1ac601846218c6c1b8721c06d1bc731c4751e4771d8741e0641947a1ec581685916c5d170551504b1284f134511384c1405615c3c0f83d0fc53148390e04110c4511c40108441183b0e849 ++
      wordBlock 10 21 0x88224842188521c802088120c7e1fc7c1f4671a4661a05e17c6a).toArray

theorem row5364_length : List.length beta1betaModes.m1152.bad = 861 := by decide +kernel

theorem row5364_window0 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩ (stencil GateBits.models[3]! 1152).kinds (stencil GateBits.models[3]! 5364).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1152.bad beta1betaModes.m5364.bad row5364_addresses 0 100 = true := by decide +kernel

theorem row5364_window1 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩ (stencil GateBits.models[3]! 1152).kinds (stencil GateBits.models[3]! 5364).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1152.bad beta1betaModes.m5364.bad row5364_addresses 100 100 = true := by decide +kernel

theorem row5364_window2 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩ (stencil GateBits.models[3]! 1152).kinds (stencil GateBits.models[3]! 5364).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1152.bad beta1betaModes.m5364.bad row5364_addresses 200 87 = true := by decide +kernel

theorem row5364_window3 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩ (stencil GateBits.models[3]! 1152).kinds (stencil GateBits.models[3]! 5364).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1152.bad beta1betaModes.m5364.bad row5364_addresses 287 70 = true := by decide +kernel

theorem row5364_window4 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩ (stencil GateBits.models[3]! 1152).kinds (stencil GateBits.models[3]! 5364).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1152.bad beta1betaModes.m5364.bad row5364_addresses 357 59 = true := by decide +kernel

theorem row5364_window5 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩ (stencil GateBits.models[3]! 1152).kinds (stencil GateBits.models[3]! 5364).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1152.bad beta1betaModes.m5364.bad row5364_addresses 416 53 = true := by decide +kernel

theorem row5364_window6 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩ (stencil GateBits.models[3]! 1152).kinds (stencil GateBits.models[3]! 5364).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1152.bad beta1betaModes.m5364.bad row5364_addresses 469 48 = true := by decide +kernel

theorem row5364_window7 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩ (stencil GateBits.models[3]! 1152).kinds (stencil GateBits.models[3]! 5364).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1152.bad beta1betaModes.m5364.bad row5364_addresses 517 44 = true := by decide +kernel

theorem row5364_window8 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩ (stencil GateBits.models[3]! 1152).kinds (stencil GateBits.models[3]! 5364).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1152.bad beta1betaModes.m5364.bad row5364_addresses 561 41 = true := by decide +kernel

theorem row5364_window9 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩ (stencil GateBits.models[3]! 1152).kinds (stencil GateBits.models[3]! 5364).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1152.bad beta1betaModes.m5364.bad row5364_addresses 602 39 = true := by decide +kernel

theorem row5364_window10 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩ (stencil GateBits.models[3]! 1152).kinds (stencil GateBits.models[3]! 5364).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1152.bad beta1betaModes.m5364.bad row5364_addresses 641 36 = true := by decide +kernel

theorem row5364_window11 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩ (stencil GateBits.models[3]! 1152).kinds (stencil GateBits.models[3]! 5364).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1152.bad beta1betaModes.m5364.bad row5364_addresses 677 35 = true := by decide +kernel

theorem row5364_window12 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩ (stencil GateBits.models[3]! 1152).kinds (stencil GateBits.models[3]! 5364).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1152.bad beta1betaModes.m5364.bad row5364_addresses 712 33 = true := by decide +kernel

theorem row5364_window13 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩ (stencil GateBits.models[3]! 1152).kinds (stencil GateBits.models[3]! 5364).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1152.bad beta1betaModes.m5364.bad row5364_addresses 745 32 = true := by decide +kernel

theorem row5364_window14 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩ (stencil GateBits.models[3]! 1152).kinds (stencil GateBits.models[3]! 5364).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1152.bad beta1betaModes.m5364.bad row5364_addresses 777 30 = true := by decide +kernel

theorem row5364_window15 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩ (stencil GateBits.models[3]! 1152).kinds (stencil GateBits.models[3]! 5364).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1152.bad beta1betaModes.m5364.bad row5364_addresses 807 29 = true := by decide +kernel

theorem row5364_window16 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩ (stencil GateBits.models[3]! 1152).kinds (stencil GateBits.models[3]! 5364).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1152.bad beta1betaModes.m5364.bad row5364_addresses 836 25 = true := by decide +kernel

theorem row5364 : Transfer.Receipt (stencil GateBits.models[3]! 1152) (stencil GateBits.models[3]! 5364)
    beta1betaModes.m1152.bad beta1betaModes.m5364.bad := by
  refine ⟨.reverse,⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩,row5364_addresses,by decide +kernel,by decide +kernel,Transfer.checked_windows ?_⟩
  have h := (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join row5364_window0 row5364_window1) row5364_window2) row5364_window3) row5364_window4) row5364_window5) row5364_window6) row5364_window7) row5364_window8) row5364_window9) row5364_window10) row5364_window11) row5364_window12) row5364_window13) row5364_window14) row5364_window15) row5364_window16)
  rw [row5364_length]
  exact h

end Seven.GateSheet.beta1betaTransfers193
