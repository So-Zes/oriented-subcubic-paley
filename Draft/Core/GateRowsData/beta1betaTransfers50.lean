module

public import Draft.Core.GateRowsData.beta1betaModesPart1
public import Draft.Core.GateRowsData.beta1betaModesPart3
public import Draft.Core.GateTransferReceipt

@[expose] public section

/-! # Rule maps and permuted exception indices on the printed elementary gate -/

namespace Seven.GateSheet.beta1betaTransfers50

open GateBits

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def row1086_addresses : Array Nat := (wordBlock 11 60 0x734e09c1b8b71ce3dc8b92736df5c238871ae41cab9c6fee15c53756bad89b03686d2dadb536f6f0de5b9b616d8dc5b83656dadc9bb37a6bcd8db33676dcdd1bbb7b6f8d7db23556a8d6dae3566aed61acb5a ++
      wordBlock 11 60 0x77af01e2bcb7a0f55e13c37acf61ddbbe77ef11e3bc8798eb1cebab766e99da3ae770ec5d83b5772e79d23a3750ea5d6bb276cedddd39f74aea9d7ba0742e89d3b8072ce5dcc399702e4dca386718df9c4b87 ++
      wordBlock 11 60 0x80f03205c0f82700e06bfb7fd0120440981d0420b3f27b6fbdfa3f07cefddf03f87baf85f13e47cafa1f6bee7e6fa9f4bde7d6fd5fb3dc7bef8df33ec7e2f25e53c67a4f45e9bd4782f39ecbbc79ef35ebbda ++
      wordBlock 11 60 0x2ee5c0b79732ec5e0bc97b2d45c4b616d2d65d0be14a2b2538a61612a453cab1512a655cad95e2c4594a59542b0570af9632cc534aa95a2ba580b21672a10160ac11824fea0a406814ffe003f97f8ff600c02 ++
      wordBlock 11 60 0x32a658cb9983446b4d71a434c664cf1b33546bcd39a83566c4d8192334670cd99f3466a4d61b2326650ce9a034a640c218830e62cbf1862fe5f4c618e314634c7991300614c4983302608bd1692e45b8b4175 ++
      wordBlock 11 60 0x3fa8050420b396780e71cd39e740ea1d83b2790e91e73d0768f49c9394744ea9db3be794ee1ea39874ceb1d73ba778f11e13c6798e19c537a704e21c836c6e8da1b73706e4de1c038c71cda9bb37c6fce11a1 ++
      wordBlock 11 60 0x4568b10fa2e4608f90d23b44e8a51522d45e8c5122284668d91c23c47a8fd192174368750f220442851012033fc7b0f69ee3de8010520c3e47e8fda0440a7acf99f43ec7e0fb9fc3fe81d032093e07c4fa9f9 ++
      wordBlock 11 60 0x4ac97d202424869712224e4a69753026949293126a4f4a89052ba4a4ca94530a6848c949242504cc91d3124b4ce9692c25b4b29152f21842288d1ca0f44a84d0ca2241c8410922641a8e90aa164688d50e237 ++
      wordBlock 11 60 0x54ca8952aa454eaa5542ab554a694e29b53aa8150a855209bd3ba724f4a3d44a84514a2d3da7c5109b148a705049b941a86518a4938a785029d13aa6a4ec9b546a9350e9e53ea7f4fca0135a7351c98d32255 ++
      wordBlock 11 60 0x58cb216aaea5dcb2d69ad65c4b9d762df5debad722d15c6b3572adb5bab716f2c95aea7d622b2572add4f2b0574a515f2bf578af561ac0582b094ba96532a6158abb58aa555c2ad558abd572b4566ad95aaa3 ++
      wordBlock 11 60 0x634c7580b08612c2985b0f618c3587312626c558a3205e0c418fb1862cc658bb1b638c0d8230660abc97b2f35eabd17baf85f2bed7d2fc5fabfd7f2d85b2b8170ada5d0b1d692d4598b41732e9594b3967aed ++
      wordBlock 11 60 0x340700eb3d65ccf9a83246a4c8d9932d64ac9993b28690d25a534b698d35a734f67ec8998b516a6ca595b2a658cbd98335666cd99bb38668ce59d33b678d01a0b42686d11a2b4668ec0988b0763cc0190af1 ++
      wordBlock 11 60 0xa00581006e00c010380520f4020010120d8138330640d01a83a0720ec1e03f07c1002082f05c0c01880d0180380781202204c0a01602a05c0c00600a01c0402003e084110240460941302b0540b01681b ++
      wordBlock 11 60 0x1021ec3e87e1002083e07f0de1c02984f0c81b02a0610c61ac290650cc19c3404909411c2404b098134270620d41b4218420c01542d05c0ae1582c85b0ba160230500a21782f84408a1c4390690dc0280f019 ++
      wordBlock 11 60 0x1562f0528c01522b85e8b1158304520c7166320648c518c2d06107a1402844c89c11e1e04d09d0f225c4488a10e2204608d11c22c490931282544c09b13c1cc3a096106214430900ea1d83b88414428c4889f ++
      wordBlock 11 60 0x1f43a86a8d21a63506c8d61ae360770ed1e03bc7c8cc1963a4788f71d03c87a8f61d837c708e31c8398700e21ca36c738cd19c33c680d117e2a0568b615e310538b516e2e0650b91762f8618a61542c85d0b0 ++
      wordBlock 11 60 0x28e48c9f92b290508a194528c4f49c1402224148090e232480831222004288e9022164307e903208450908fe20e4348a91c23c47c8d0ff1f843c8d9162104408b91822444c848da1b8374798f41f6378758f8 ++
      wordBlock 11 27 0x4d49912725a4c49c92e254494a21292664f8979362484d0931282584c09b9412924e89d93c).toArray

theorem row1086_length : List.length beta1betaModes.m3166.bad = 1047 := by decide +kernel

theorem row1086_window0 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 3166).kinds (stencil GateBits.models[3]! 1086).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m3166.bad beta1betaModes.m1086.bad row1086_addresses 0 100 = true := by decide +kernel

theorem row1086_window1 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 3166).kinds (stencil GateBits.models[3]! 1086).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m3166.bad beta1betaModes.m1086.bad row1086_addresses 100 100 = true := by decide +kernel

theorem row1086_window2 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 3166).kinds (stencil GateBits.models[3]! 1086).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m3166.bad beta1betaModes.m1086.bad row1086_addresses 200 87 = true := by decide +kernel

theorem row1086_window3 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 3166).kinds (stencil GateBits.models[3]! 1086).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m3166.bad beta1betaModes.m1086.bad row1086_addresses 287 70 = true := by decide +kernel

theorem row1086_window4 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 3166).kinds (stencil GateBits.models[3]! 1086).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m3166.bad beta1betaModes.m1086.bad row1086_addresses 357 59 = true := by decide +kernel

theorem row1086_window5 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 3166).kinds (stencil GateBits.models[3]! 1086).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m3166.bad beta1betaModes.m1086.bad row1086_addresses 416 53 = true := by decide +kernel

theorem row1086_window6 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 3166).kinds (stencil GateBits.models[3]! 1086).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m3166.bad beta1betaModes.m1086.bad row1086_addresses 469 48 = true := by decide +kernel

theorem row1086_window7 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 3166).kinds (stencil GateBits.models[3]! 1086).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m3166.bad beta1betaModes.m1086.bad row1086_addresses 517 44 = true := by decide +kernel

theorem row1086_window8 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 3166).kinds (stencil GateBits.models[3]! 1086).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m3166.bad beta1betaModes.m1086.bad row1086_addresses 561 41 = true := by decide +kernel

theorem row1086_window9 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 3166).kinds (stencil GateBits.models[3]! 1086).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m3166.bad beta1betaModes.m1086.bad row1086_addresses 602 39 = true := by decide +kernel

theorem row1086_window10 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 3166).kinds (stencil GateBits.models[3]! 1086).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m3166.bad beta1betaModes.m1086.bad row1086_addresses 641 36 = true := by decide +kernel

theorem row1086_window11 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 3166).kinds (stencil GateBits.models[3]! 1086).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m3166.bad beta1betaModes.m1086.bad row1086_addresses 677 35 = true := by decide +kernel

theorem row1086_window12 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 3166).kinds (stencil GateBits.models[3]! 1086).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m3166.bad beta1betaModes.m1086.bad row1086_addresses 712 33 = true := by decide +kernel

theorem row1086_window13 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 3166).kinds (stencil GateBits.models[3]! 1086).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m3166.bad beta1betaModes.m1086.bad row1086_addresses 745 32 = true := by decide +kernel

theorem row1086_window14 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 3166).kinds (stencil GateBits.models[3]! 1086).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m3166.bad beta1betaModes.m1086.bad row1086_addresses 777 30 = true := by decide +kernel

theorem row1086_window15 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 3166).kinds (stencil GateBits.models[3]! 1086).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m3166.bad beta1betaModes.m1086.bad row1086_addresses 807 29 = true := by decide +kernel

theorem row1086_window16 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 3166).kinds (stencil GateBits.models[3]! 1086).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m3166.bad beta1betaModes.m1086.bad row1086_addresses 836 28 = true := by decide +kernel

theorem row1086_window17 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 3166).kinds (stencil GateBits.models[3]! 1086).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m3166.bad beta1betaModes.m1086.bad row1086_addresses 864 28 = true := by decide +kernel

theorem row1086_window18 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 3166).kinds (stencil GateBits.models[3]! 1086).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m3166.bad beta1betaModes.m1086.bad row1086_addresses 892 27 = true := by decide +kernel

theorem row1086_window19 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 3166).kinds (stencil GateBits.models[3]! 1086).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m3166.bad beta1betaModes.m1086.bad row1086_addresses 919 26 = true := by decide +kernel

theorem row1086_window20 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 3166).kinds (stencil GateBits.models[3]! 1086).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m3166.bad beta1betaModes.m1086.bad row1086_addresses 945 25 = true := by decide +kernel

theorem row1086_window21 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 3166).kinds (stencil GateBits.models[3]! 1086).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m3166.bad beta1betaModes.m1086.bad row1086_addresses 970 25 = true := by decide +kernel

theorem row1086_window22 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 3166).kinds (stencil GateBits.models[3]! 1086).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m3166.bad beta1betaModes.m1086.bad row1086_addresses 995 24 = true := by decide +kernel

theorem row1086_window23 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 3166).kinds (stencil GateBits.models[3]! 1086).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m3166.bad beta1betaModes.m1086.bad row1086_addresses 1019 23 = true := by decide +kernel

theorem row1086_window24 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 3166).kinds (stencil GateBits.models[3]! 1086).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m3166.bad beta1betaModes.m1086.bad row1086_addresses 1042 5 = true := by decide +kernel

theorem row1086 : Transfer.Receipt (stencil GateBits.models[3]! 3166) (stencil GateBits.models[3]! 1086)
    beta1betaModes.m3166.bad beta1betaModes.m1086.bad := by
  refine ⟨.reverse,⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩,row1086_addresses,by decide +kernel,by decide +kernel,Transfer.checked_windows ?_⟩
  have h := (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join row1086_window0 row1086_window1) row1086_window2) row1086_window3) row1086_window4) row1086_window5) row1086_window6) row1086_window7) row1086_window8) row1086_window9) row1086_window10) row1086_window11) row1086_window12) row1086_window13) row1086_window14) row1086_window15) row1086_window16) row1086_window17) row1086_window18) row1086_window19) row1086_window20) row1086_window21) row1086_window22) row1086_window23) row1086_window24)
  rw [row1086_length]
  exact h

end Seven.GateSheet.beta1betaTransfers50
