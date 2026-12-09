module

public import Draft.Core.GateRowsData.alpha1betaModesPart0
public import Draft.Core.GateRowsData.beta1betaModesPart1
public import Draft.Core.GateTransferReceipt

@[expose] public section

/-! # Rule maps and permuted exception indices on the printed elementary gate -/

namespace Seven.GateSheet.beta1betaTransfers29

open GateBits

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def row438_addresses : Array Nat := (wordBlock 10 60 0x7e9fb7f1fd8ea39aa6aa7c1f1aeebca5696a51ee7be1f8830dc3a4e936178622288623891dd779df781dc80600789e1c3f108b22d8ba2f8c2318ae3279de6796fbbf21c8761e769db751d5 ++
      wordBlock 10 60 0xaaeffc0288a268aa1f01c0b03c128ea3e90a3691c4f14c17067b5ec9966699e64c1f087fdfebe6faa0a837cdf2abeb0aceb4765d8a5e98a4a93a7a9d7ddf67e2a3a92a5a9aa7aa2a2a85f9 ++
      wordBlock 10 60 0x8d6e9baa4c92eebbb20a82eddb7a55952779e23e8f6d1b4a5996a5b9725d97a5897e429064398261b56d681e0698a6375dd69124591a479225194a538ee3cb7ee08de38bf6fea1285a1aac ++
      wordBlock 10 60 0xafec09ae6a9ea7b9e6c1b0a05812c3b127d9fa7f9f22689e28896c5b1a5093ec7b22b9aea6e9be0d83a0f832e1b8a138521584a16b5ed8b8ee4a6a9ba7299b96e67a5e88661a86ee7ba236 ++
      wordBlock 10 60 0xa7e80a06b7ae2cbb320280e689a5c8725ca72ec9b2aefbc2338d1d0745d274eedbbb1fc8315c5b19c6aadab9cc735ce73f11c4b17c631bc731dc7af1bcaf3bd2bdafa749d6769ce72b36ce ++
      wordBlock 10 60 0x4f94a1c07171dc64a93536cdc5049124863191e478ef5bd9f57d2b5adb0bc32118422a8a608826f7be309c29ea7ae408fed9b6a719c25795ad3b52cfb424992a6c9b6dbb72b1aca8ca2ea0 ++
      wordBlock 10 60 0x4411150893251c270d2c358d74dce13885c175695a9436699b198671a065415064b53838ce4569595188c235b26cd2e4e55d5785e17d4826c9c2749a2acac1a46a4bd3c5249e27d9f67932 ++
      wordBlock 10 60 0x60c00004a92a9a86a40200c19069aa6adac6b41d07848125b46d5b66dc1204421089b86e4280a42a0ac2c0b427695a4294a629ca4699a73b8ef05c182288b4acd43558862536378df380dd ++
      wordBlock 10 60 0x1384f130501445214c551505616057284a24ccff3f8721645a114466298b6318d010050c0316398f018070f03b641916499302c0c0340e03c100297f5f99465415058872210d4390f43182 ++
      wordBlock 10 60 0x3acec2f4be58d645ad6c5b56e0d4360dc380e43a0d1565556f5c01f0803d0f9715c841108cc335735d02609443111094290240d04405615882e0bc47490f33c8f53d8f73d0fb3f0fd3e84d ++
      wordBlock 10 60 0x1e87b1f0791f47e1fd262048020c8221107420b62d53d280b82dc85218ba2ecbc2e4731d1164551a46d1c464c1308c3310c631cc8314e551d1e474c9328cb4a1204852247cce340cf348d1 ++
      wordBlock 10 60 0x6619954d54510e83a4ea398e704c1457d606e9bb364da48cf13c1795e8f83e4ed4c53f1805b4017b5011444d17460d84494552d275455234d0b541340c8330200908c242c0b12c8af1dc78 ++
      wordBlock 10 60 0x681a1711c54c0611898060584615c07057c5f497260992549606c1c5d5766719d6c1b16f9bf1284b4e88f240ad2b9252d0b3238a84ed4c5394f224a35352961987659971d47655d5859d68 ++
      wordBlock 10 21 0x165599775e0bf301ae6bd5b571bc6f5a268c6d1b86f1ac6c0fc40).toArray

theorem row438_length : List.length (alpha1betaModes.m1845.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1845).kinds)) = 801 := by decide +kernel

theorem row438_window0 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,3,2,1,5,4],[0,3,2,1,5,4]⟩ (stencil GateBits.models[10]! 1845).kinds (stencil GateBits.models[3]! 438).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1845.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1845).kinds)) beta1betaModes.m438.bad row438_addresses 0 100 = true := by decide +kernel

theorem row438_window1 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,3,2,1,5,4],[0,3,2,1,5,4]⟩ (stencil GateBits.models[10]! 1845).kinds (stencil GateBits.models[3]! 438).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1845.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1845).kinds)) beta1betaModes.m438.bad row438_addresses 100 100 = true := by decide +kernel

theorem row438_window2 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,3,2,1,5,4],[0,3,2,1,5,4]⟩ (stencil GateBits.models[10]! 1845).kinds (stencil GateBits.models[3]! 438).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1845.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1845).kinds)) beta1betaModes.m438.bad row438_addresses 200 87 = true := by decide +kernel

theorem row438_window3 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,3,2,1,5,4],[0,3,2,1,5,4]⟩ (stencil GateBits.models[10]! 1845).kinds (stencil GateBits.models[3]! 438).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1845.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1845).kinds)) beta1betaModes.m438.bad row438_addresses 287 70 = true := by decide +kernel

theorem row438_window4 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,3,2,1,5,4],[0,3,2,1,5,4]⟩ (stencil GateBits.models[10]! 1845).kinds (stencil GateBits.models[3]! 438).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1845.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1845).kinds)) beta1betaModes.m438.bad row438_addresses 357 59 = true := by decide +kernel

theorem row438_window5 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,3,2,1,5,4],[0,3,2,1,5,4]⟩ (stencil GateBits.models[10]! 1845).kinds (stencil GateBits.models[3]! 438).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1845.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1845).kinds)) beta1betaModes.m438.bad row438_addresses 416 53 = true := by decide +kernel

theorem row438_window6 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,3,2,1,5,4],[0,3,2,1,5,4]⟩ (stencil GateBits.models[10]! 1845).kinds (stencil GateBits.models[3]! 438).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1845.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1845).kinds)) beta1betaModes.m438.bad row438_addresses 469 48 = true := by decide +kernel

theorem row438_window7 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,3,2,1,5,4],[0,3,2,1,5,4]⟩ (stencil GateBits.models[10]! 1845).kinds (stencil GateBits.models[3]! 438).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1845.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1845).kinds)) beta1betaModes.m438.bad row438_addresses 517 44 = true := by decide +kernel

theorem row438_window8 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,3,2,1,5,4],[0,3,2,1,5,4]⟩ (stencil GateBits.models[10]! 1845).kinds (stencil GateBits.models[3]! 438).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1845.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1845).kinds)) beta1betaModes.m438.bad row438_addresses 561 41 = true := by decide +kernel

theorem row438_window9 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,3,2,1,5,4],[0,3,2,1,5,4]⟩ (stencil GateBits.models[10]! 1845).kinds (stencil GateBits.models[3]! 438).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1845.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1845).kinds)) beta1betaModes.m438.bad row438_addresses 602 39 = true := by decide +kernel

theorem row438_window10 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,3,2,1,5,4],[0,3,2,1,5,4]⟩ (stencil GateBits.models[10]! 1845).kinds (stencil GateBits.models[3]! 438).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1845.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1845).kinds)) beta1betaModes.m438.bad row438_addresses 641 36 = true := by decide +kernel

theorem row438_window11 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,3,2,1,5,4],[0,3,2,1,5,4]⟩ (stencil GateBits.models[10]! 1845).kinds (stencil GateBits.models[3]! 438).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1845.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1845).kinds)) beta1betaModes.m438.bad row438_addresses 677 35 = true := by decide +kernel

theorem row438_window12 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,3,2,1,5,4],[0,3,2,1,5,4]⟩ (stencil GateBits.models[10]! 1845).kinds (stencil GateBits.models[3]! 438).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1845.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1845).kinds)) beta1betaModes.m438.bad row438_addresses 712 33 = true := by decide +kernel

theorem row438_window13 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,3,2,1,5,4],[0,3,2,1,5,4]⟩ (stencil GateBits.models[10]! 1845).kinds (stencil GateBits.models[3]! 438).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1845.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1845).kinds)) beta1betaModes.m438.bad row438_addresses 745 32 = true := by decide +kernel

theorem row438_window14 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,3,2,1,5,4],[0,3,2,1,5,4]⟩ (stencil GateBits.models[10]! 1845).kinds (stencil GateBits.models[3]! 438).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1845.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1845).kinds)) beta1betaModes.m438.bad row438_addresses 777 24 = true := by decide +kernel

theorem row438 : Transfer.Receipt (stencil GateBits.models[10]! 1845) (stencil GateBits.models[3]! 438)
    (alpha1betaModes.m1845.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1845).kinds)) beta1betaModes.m438.bad := by
  refine ⟨.restore ⟨2,5,3,1⟩,⟨[3,2,0,1,4,0],[0,3,2,1,5,4],[0,3,2,1,5,4]⟩,row438_addresses,by decide +kernel,by decide +kernel,Transfer.checked_windows ?_⟩
  have h := (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join row438_window0 row438_window1) row438_window2) row438_window3) row438_window4) row438_window5) row438_window6) row438_window7) row438_window8) row438_window9) row438_window10) row438_window11) row438_window12) row438_window13) row438_window14)
  rw [row438_length]
  exact h

end Seven.GateSheet.beta1betaTransfers29
