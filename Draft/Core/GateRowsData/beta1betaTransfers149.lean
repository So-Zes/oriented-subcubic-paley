module

public import Draft.Core.GateRowsData.beta1betaModesPart0
public import Draft.Core.GateTransferReceipt

@[expose] public section

/-! # Rule maps and permuted exception indices on the printed elementary gate -/

namespace Seven.GateSheet.beta1betaTransfers149

open GateBits

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def row3972_addresses : Array Nat := (wordBlock 10 60 0xaaaadab2afabab1ac2a5a92a3a8aa7a9aa9aa2699a26b9aa6d9b26e9be719c2779d2759ca739e2769ea799966499e66a0a81a1283a1a85a2287a2a899f27b9f67ea027f97e5e9866098e62 ++
      wordBlock 10 60 0xbbee2b8ee0b86e4b96e6b9ee8ba6eabaebaae2bbaf2b9b0ac0b06bfaf6beaceb2ad6b4adeb6b1ac5b22c7b12c3a5a94a4692a4e97a5699a629ba6a9da729ea7ea1a828ca2e8ea3690a3eab ++
      wordBlock 10 60 0xc5712c4f16c5f18c671ac6f1cc76fcbf6ffc02febc6f0bcef2be2f9bd2f5bdaf7beafbc1b05c0702c1303b56d6b5ed8b4ed4b76d9b6adbb72deb7ec9b2acbb32cdb3acfb42d1b4aecbb6ee ++
      wordBlock 10 60 0x3f4ff3f8f63dcf83e501400d4354d133cd3348d0370da364d8358d736cdd378e5390df380e3384e2398e73a0e93c0f13c8f33d0f53b8ef3b0ed3a8ebc1f08c330dc270ac2f0ec3f10c4714 ++
      wordBlock 10 60 0x4ed3c4f53e4fd4047d1d4691b47120479224852448d0f4391144114455174591244d19461304bd324c5344cd264952a4a52849d2c4ad2e4b50a42d084250240d054110641d0d430fb3e8fc ++
      wordBlock 10 60 0x60181609856198361187621896298b6318d6395755942505485154751943511495394b5314d5294f5455054d525555459d665655856d5a5755c57d5e58d6258560595644d9354e53a4dd38 ++
      wordBlock 10 60 0x749d1741cf735d474dd875dd6755da765df775dc76dde785e0795e478de279de67adea7a5e8701bf711c3709c15a1695b96a5ad6c5b56f5c1715c9735d1795e9755d9775e17b5f17d5f97f ++
      wordBlock 10 60 0x7d5f87e5966559a6659865d9c66da067d9e675a2685a669da8695a468daa6a5ae6b5ac6adb06c5b26bdb66d5b46cdb86ddbe6f5ba6edbc6e59063d9464d92645c6715cb729c971dc8739cc ++
      wordBlock 10 60 0x8a62a8ae218822288e258922c8b61184e12852158260882a0c82e0f83a0d8421c86e1e8761f85a1786219869fa7ee00805fc7f5fe7fe02816038120681ded7b9ef7b1f07c5f67ddf27cdf4 ++
      wordBlock 10 60 0xc0401407018090200b02a4691e489264a92e4c9364e93e5194a5094e549565695e589665a96e5c9763a8ee2f8c22e8c6338ca348d6398de388da449163c8f63e8fe4190a4090e2689e28 ++
      wordBlock 10 60 0x154561645816c5a1745c1384d13c51140531485405416060170501b068190741e07c1c0842008c220340c0401104c120380f0ac2a0b42c0bc2e0c8300c4340cc26094240a42809c0000402 ++
      wordBlock 10 60 0x23890248912509325895260972646b1a8691a06d1b05f178611806218c6519067198751d06f1b8721c4701cc42104441184710c451244812c4a130360d4380e43a0dc3e0fc3c0ec3d10057 ++
      wordBlock 10 60 0x324ca330cd32cce2809f288a128ca4294a629ca82b0ab2b8ad2a4aa2bcb02c4b22ccb42d4b62288922c8d230771d8791ec781e87c1fc801f47e2088121083220872148626c9a2789c2748f ++
      wordBlock 10 18 0x2dcb82ecbc2e4ba304c22f4be2fcc030cc4314c631cc8).toArray

theorem row3972_length : List.length beta1betaModes.m3486.bad = 798 := by decide +kernel

theorem row3972_window0 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,6,5,4,3],[1,0,2,6,5,4,3]⟩ (stencil GateBits.models[3]! 3486).kinds (stencil GateBits.models[3]! 3972).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m3486.bad beta1betaModes.m3972.bad row3972_addresses 0 100 = true := by decide +kernel

theorem row3972_window1 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,6,5,4,3],[1,0,2,6,5,4,3]⟩ (stencil GateBits.models[3]! 3486).kinds (stencil GateBits.models[3]! 3972).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m3486.bad beta1betaModes.m3972.bad row3972_addresses 100 100 = true := by decide +kernel

theorem row3972_window2 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,6,5,4,3],[1,0,2,6,5,4,3]⟩ (stencil GateBits.models[3]! 3486).kinds (stencil GateBits.models[3]! 3972).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m3486.bad beta1betaModes.m3972.bad row3972_addresses 200 87 = true := by decide +kernel

theorem row3972_window3 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,6,5,4,3],[1,0,2,6,5,4,3]⟩ (stencil GateBits.models[3]! 3486).kinds (stencil GateBits.models[3]! 3972).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m3486.bad beta1betaModes.m3972.bad row3972_addresses 287 70 = true := by decide +kernel

theorem row3972_window4 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,6,5,4,3],[1,0,2,6,5,4,3]⟩ (stencil GateBits.models[3]! 3486).kinds (stencil GateBits.models[3]! 3972).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m3486.bad beta1betaModes.m3972.bad row3972_addresses 357 59 = true := by decide +kernel

theorem row3972_window5 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,6,5,4,3],[1,0,2,6,5,4,3]⟩ (stencil GateBits.models[3]! 3486).kinds (stencil GateBits.models[3]! 3972).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m3486.bad beta1betaModes.m3972.bad row3972_addresses 416 53 = true := by decide +kernel

theorem row3972_window6 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,6,5,4,3],[1,0,2,6,5,4,3]⟩ (stencil GateBits.models[3]! 3486).kinds (stencil GateBits.models[3]! 3972).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m3486.bad beta1betaModes.m3972.bad row3972_addresses 469 48 = true := by decide +kernel

theorem row3972_window7 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,6,5,4,3],[1,0,2,6,5,4,3]⟩ (stencil GateBits.models[3]! 3486).kinds (stencil GateBits.models[3]! 3972).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m3486.bad beta1betaModes.m3972.bad row3972_addresses 517 44 = true := by decide +kernel

theorem row3972_window8 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,6,5,4,3],[1,0,2,6,5,4,3]⟩ (stencil GateBits.models[3]! 3486).kinds (stencil GateBits.models[3]! 3972).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m3486.bad beta1betaModes.m3972.bad row3972_addresses 561 41 = true := by decide +kernel

theorem row3972_window9 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,6,5,4,3],[1,0,2,6,5,4,3]⟩ (stencil GateBits.models[3]! 3486).kinds (stencil GateBits.models[3]! 3972).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m3486.bad beta1betaModes.m3972.bad row3972_addresses 602 39 = true := by decide +kernel

theorem row3972_window10 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,6,5,4,3],[1,0,2,6,5,4,3]⟩ (stencil GateBits.models[3]! 3486).kinds (stencil GateBits.models[3]! 3972).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m3486.bad beta1betaModes.m3972.bad row3972_addresses 641 36 = true := by decide +kernel

theorem row3972_window11 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,6,5,4,3],[1,0,2,6,5,4,3]⟩ (stencil GateBits.models[3]! 3486).kinds (stencil GateBits.models[3]! 3972).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m3486.bad beta1betaModes.m3972.bad row3972_addresses 677 35 = true := by decide +kernel

theorem row3972_window12 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,6,5,4,3],[1,0,2,6,5,4,3]⟩ (stencil GateBits.models[3]! 3486).kinds (stencil GateBits.models[3]! 3972).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m3486.bad beta1betaModes.m3972.bad row3972_addresses 712 33 = true := by decide +kernel

theorem row3972_window13 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,6,5,4,3],[1,0,2,6,5,4,3]⟩ (stencil GateBits.models[3]! 3486).kinds (stencil GateBits.models[3]! 3972).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m3486.bad beta1betaModes.m3972.bad row3972_addresses 745 32 = true := by decide +kernel

theorem row3972_window14 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,6,5,4,3],[1,0,2,6,5,4,3]⟩ (stencil GateBits.models[3]! 3486).kinds (stencil GateBits.models[3]! 3972).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m3486.bad beta1betaModes.m3972.bad row3972_addresses 777 21 = true := by decide +kernel

theorem row3972 : Transfer.Receipt (stencil GateBits.models[3]! 3486) (stencil GateBits.models[3]! 3972)
    beta1betaModes.m3486.bad beta1betaModes.m3972.bad := by
  refine ⟨.reverse,⟨[3,2,1,0,5,4],[1,0,2,6,5,4,3],[1,0,2,6,5,4,3]⟩,row3972_addresses,by decide +kernel,by decide +kernel,Transfer.checked_windows ?_⟩
  have h := (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join row3972_window0 row3972_window1) row3972_window2) row3972_window3) row3972_window4) row3972_window5) row3972_window6) row3972_window7) row3972_window8) row3972_window9) row3972_window10) row3972_window11) row3972_window12) row3972_window13) row3972_window14)
  rw [row3972_length]
  exact h

end Seven.GateSheet.beta1betaTransfers149
