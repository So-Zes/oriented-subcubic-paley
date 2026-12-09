module

public import Draft.Core.GateRowsData.beta1betaModesPart0
public import Draft.Core.GateRowsData.beta1betaModesPart2
public import Draft.Core.GateRowsData.beta1betaModesPart3
public import Draft.Core.GateTransferReceipt

@[expose] public section

/-! # Rule maps and permuted exception indices on the printed elementary gate -/

namespace Seven.GateSheet.beta1betaTransfers139

open GateBits

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def row3756_addresses : Array Nat := (wordBlock 9 60 0x3b9e4f47b3e1f8fa7f4020504838b4622f1989452271587c461d1083c260d0885c36150c8141207057dbf5f4fc7fc05fd007b3e1eef9753b1d6ed773c1def1793d1e6f5 ++
      wordBlock 9 60 0x562b544a34f27d40a152a91309a4ca6d3a9c49a492a9448a412e9645a35148c4723d1089422190a8730188c26332198ca67341a4d46c359b4dc6f381c4e474399d4ec78 ++
      wordBlock 9 60 0x6eb7dc2e370389b2db6c369c8e56b35d92cb6432998cd69b55a4d467b459cd061b1584c45d2f176bd5fb057cc06331d6cb85bae55cb057ac564b459ad54ca7542a554ab ++
      wordBlock 9 60 0x190cc6e341a8b85e360f0803e21158a84622148b45825138904c1b0e86838280804424130c0502a190b05c0c070603410090502c1c0f0201400010100dd0e97339db8de ++
      wordBlock 9 42 0xb05a2c96cba5e261389a4f28148a2532a154ac572e17c804121910944b2291c8c48248e074391d908783e1e8fc6031).toArray

theorem row3756_length : List.length beta1betaModes.m2758.bad = 282 := by decide +kernel

theorem row3756_window0 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 2758).kinds (stencil GateBits.models[3]! 3756).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m2758.bad beta1betaModes.m3756.bad row3756_addresses 0 100 = true := by decide +kernel

theorem row3756_window1 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 2758).kinds (stencil GateBits.models[3]! 3756).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m2758.bad beta1betaModes.m3756.bad row3756_addresses 100 100 = true := by decide +kernel

theorem row3756_window2 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 2758).kinds (stencil GateBits.models[3]! 3756).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m2758.bad beta1betaModes.m3756.bad row3756_addresses 200 82 = true := by decide +kernel

theorem row3756 : Transfer.Receipt (stencil GateBits.models[3]! 2758) (stencil GateBits.models[3]! 3756)
    beta1betaModes.m2758.bad beta1betaModes.m3756.bad := by
  refine ⟨.reverse,⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩,row3756_addresses,by decide +kernel,by decide +kernel,Transfer.checked_windows ?_⟩
  have h := (Transfer.window_join (Transfer.window_join row3756_window0 row3756_window1) row3756_window2)
  rw [row3756_length]
  exact h

def row3762_addresses : Array Nat := (wordBlock 10 60 0x585605194752149acab3ad2b5adab7ab2adabaafac2b1a96a4aa2a9a9aa7aaaaba7a9fa82a1a8aa3a5e96a6698a6a9ba729da5295a3e8ea4690a4e92a0e82a1684a1a87a2688a2a8ba328d ++
      wordBlock 10 60 0x625886198a61d8b5cd725d5745dd76611855ed7a5f97f4f53c52d4a54d55549544f93f4ed3a565585755f5715e501414e53853d4e58d6558964509435354c55d565455059d665114556d5a ++
      wordBlock 10 60 0x725ca74dd470dc4645906619968da264d926318d6b5ac6a1aa6a5ab6559466d9a6398f699a765997685a067d9e695a46719d6b9af5a5685f57c5c5705b56c601815e1795bd6e5a96b60d82 ++
      wordBlock 10 60 0x75de5799f47cdd5759d9769dd779e3791e97b5ea7b9ec7adf17c9f07bde77a1f67d5f77e1b36d1cc72dcd73dce741b2709c171dc86f5be6c1b16d5b66e9b96ddb86fdc0715c66edbc745d2 ++
      wordBlock 10 60 0x8a62a8d6368fe408ae2c8e63a906428de388ee3c7e5fa86a1c86e1d82209802017ee0280e14855fc7f5fe7fe04816108460e83e1685e0a82e188661284e0681e0c835db771df781e1789d8 ++
      wordBlock 10 60 0x9b66f9ba6498e669965e97e6098a6197657962569565996a5b972549364c93e4e9425194a5390e449164691e4a92e489262188a2589a2d8be2e8c2318ca1e8ce348f63e87e2088e2489e28 ++
      wordBlock 10 60 0x148390e041100470902b0b00d03011040000041204c0601c16054040140e03c080240200c170600a02c1a050199e67a9ee7c9f67e9fe80a06779e2709ca719ce749da7599e689a66a9b26b ++
      wordBlock 10 60 0x21c882048222889170621f47c200691a8300bc2d0b81e074330c4320e83b08425098270a04206c1c07c2010c441344c1204a1244b1382208c290a8340d43c0f4451184f0f83f140510d837 ++
      wordBlock 10 60 0x2389c288a4284a32a8a92b0ab25c9626ca6294a027c57160531506e1b46b1bc6c1c07e1645a1785f18c641c8711d0731d4761fc8420c6018456154791dc782188516c671a0651985d1ec7a ++
      wordBlock 10 60 0x390e8398e72e8b9330cd340d9360bc2f4be2fcc9370dd300c1328cb33cc5318e238cc7320e0384d2344d32ecce36cda24091234a829c9224c992688c22cae2c4ad2c0af254942789d2608f ++
      wordBlock 10 60 0x4ad2c494ea3b8ed3d0f33f4fc41d063c0ef3c4f23dcf84050440103409053acec3e50942d0a430f53d8fa3ed0f440ff3f9084390d2d0b5378df2e0c4308c3354d4358d72ccb22dcb6394e9 ++
      wordBlock 10 36 0x4891144917461194791f48d24455164691b4a1294b52f4b9304c5134512a4c9344cd3548121499274d9374711d).toArray

theorem row3762_length : List.length beta1betaModes.m2764.bad = 696 := by decide +kernel

theorem row3762_window0 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 2764).kinds (stencil GateBits.models[3]! 3762).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m2764.bad beta1betaModes.m3762.bad row3762_addresses 0 100 = true := by decide +kernel

theorem row3762_window1 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 2764).kinds (stencil GateBits.models[3]! 3762).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m2764.bad beta1betaModes.m3762.bad row3762_addresses 100 100 = true := by decide +kernel

theorem row3762_window2 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 2764).kinds (stencil GateBits.models[3]! 3762).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m2764.bad beta1betaModes.m3762.bad row3762_addresses 200 87 = true := by decide +kernel

theorem row3762_window3 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 2764).kinds (stencil GateBits.models[3]! 3762).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m2764.bad beta1betaModes.m3762.bad row3762_addresses 287 70 = true := by decide +kernel

theorem row3762_window4 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 2764).kinds (stencil GateBits.models[3]! 3762).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m2764.bad beta1betaModes.m3762.bad row3762_addresses 357 59 = true := by decide +kernel

theorem row3762_window5 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 2764).kinds (stencil GateBits.models[3]! 3762).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m2764.bad beta1betaModes.m3762.bad row3762_addresses 416 53 = true := by decide +kernel

theorem row3762_window6 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 2764).kinds (stencil GateBits.models[3]! 3762).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m2764.bad beta1betaModes.m3762.bad row3762_addresses 469 48 = true := by decide +kernel

theorem row3762_window7 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 2764).kinds (stencil GateBits.models[3]! 3762).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m2764.bad beta1betaModes.m3762.bad row3762_addresses 517 44 = true := by decide +kernel

theorem row3762_window8 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 2764).kinds (stencil GateBits.models[3]! 3762).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m2764.bad beta1betaModes.m3762.bad row3762_addresses 561 41 = true := by decide +kernel

theorem row3762_window9 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 2764).kinds (stencil GateBits.models[3]! 3762).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m2764.bad beta1betaModes.m3762.bad row3762_addresses 602 39 = true := by decide +kernel

theorem row3762_window10 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 2764).kinds (stencil GateBits.models[3]! 3762).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m2764.bad beta1betaModes.m3762.bad row3762_addresses 641 36 = true := by decide +kernel

theorem row3762_window11 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 2764).kinds (stencil GateBits.models[3]! 3762).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m2764.bad beta1betaModes.m3762.bad row3762_addresses 677 19 = true := by decide +kernel

theorem row3762 : Transfer.Receipt (stencil GateBits.models[3]! 2764) (stencil GateBits.models[3]! 3762)
    beta1betaModes.m2764.bad beta1betaModes.m3762.bad := by
  refine ⟨.reverse,⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩,row3762_addresses,by decide +kernel,by decide +kernel,Transfer.checked_windows ?_⟩
  have h := (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join row3762_window0 row3762_window1) row3762_window2) row3762_window3) row3762_window4) row3762_window5) row3762_window6) row3762_window7) row3762_window8) row3762_window9) row3762_window10) row3762_window11)
  rw [row3762_length]
  exact h

def row3780_addresses : Array Nat := (wordBlock 8 60 0xc6c5b8b7bab9acaba9aab1b2afb0b4b3aeadb6b5a8a79e9d9b9c999a9fa0a1a2a6a596959798a4a38586908f929194938a898c8b87888d8e83848182 ++
      wordBlock 8 60 0xa0b04050607e9eae5e6e3e1e4e2ebecedeeeff0f1f2e7e8d1d2d5d6d3d4d7d8cfd0d9dadbdcdddedfe0bdbececdcac9c7c8cccbc0bfc2c1c4c3bcbb ++
      wordBlock 8 60 0x403f42414443343538393a3b26272b2c2d2a313037362f2e32332829252410110f0e1b1c1d1a1f1e20212223121316170d0c15141819020308090001 ++
      wordBlock 8 60 0x74757e8076777a78797b7c7d7071656463676a666b69686d6c6f6e61625f604d4e555657584c4b595a53545b5c504f5d5e51523d3c3e48474546494a ++
      wordBlock 8 3 0x72737f).toArray

theorem row3780_length : List.length beta1betaModes.m2756.bad = 243 := by decide +kernel

theorem row3780_window0 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩ (stencil GateBits.models[3]! 2756).kinds (stencil GateBits.models[3]! 3780).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m2756.bad beta1betaModes.m3780.bad row3780_addresses 0 100 = true := by decide +kernel

theorem row3780_window1 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩ (stencil GateBits.models[3]! 2756).kinds (stencil GateBits.models[3]! 3780).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m2756.bad beta1betaModes.m3780.bad row3780_addresses 100 100 = true := by decide +kernel

theorem row3780_window2 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩ (stencil GateBits.models[3]! 2756).kinds (stencil GateBits.models[3]! 3780).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m2756.bad beta1betaModes.m3780.bad row3780_addresses 200 43 = true := by decide +kernel

theorem row3780 : Transfer.Receipt (stencil GateBits.models[3]! 2756) (stencil GateBits.models[3]! 3780)
    beta1betaModes.m2756.bad beta1betaModes.m3780.bad := by
  refine ⟨.reverse,⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩,row3780_addresses,by decide +kernel,by decide +kernel,Transfer.checked_windows ?_⟩
  have h := (Transfer.window_join (Transfer.window_join row3780_window0 row3780_window1) row3780_window2)
  rw [row3780_length]
  exact h

def row3890_addresses : Array Nat := (wordBlock 10 60 0x6edbc6f58a625926459b669996799f5fd7d5f98062d8c65193685a06b1ab6b5836058460995659a669d8e63597661a3689a96a1aa61d856198863d906b9af6719d691a55ed7c5dd785e57a ++
      wordBlock 10 60 0x799e278dec7b5ee7a1e97a9eb7bdf17c1cc72dd5759d875dda765cf741cd739de77ddc775db785e0729c974dd4745d26f9bf6c1b16d1b56e1b9709c3701c171dc8715c6711b26cdb66ddba ++
      wordBlock 10 60 0x8fa3f8a22784a1885e1a866138521c86e1e8761585a268822188a238922587e0b83202806007fdf97ea038121183a0f8420d7edfc7f5fe8220581a0782a09791e57cdf27d5f47ddf67e1e7 ++
      wordBlock 10 60 0x1b46f1b861180631886419457158591605f178551505b1685d170531484e13c511404b1284d130481244210c441144611e298ba2f8aa2b8c2318ca338b22d8d2358da378e2398ea3b8f23d ++
      wordBlock 10 60 0x26899280a12789f28ca2294a4214862249c26c8a22c8f2389d29891240942549625c9824893210872207e1fc802048220c721cc741d47a1ec7c1f4781e4761dc6619c681a46a1ac711c06c ++
      wordBlock 10 60 0x36cda394e43acea3d4f63ccf4338cf358d7378df370dd3b4ec3dce1380b12c0b42a8b22ccb62d4b92e8b72e0bc2ecc9320a92a0af2f8bd300bf2acac310c5318c7304c230ca72b4ae2308d ++
      wordBlock 10 60 0x4c13c3f8fd3fd0843d0e445103e4f83f0fb415044190740d0040502425134490b42919469144551645d183e90d430e7398ef3b8d134cd2340e3388e83a4f13c0cb328d4354d9360f2330cd ++
      wordBlock 10 60 0x5816b5b16d5b9725cd745d561589635916f5c1764d53646d1c499254f53e505424751e4a9274a1294c9314e9374e1394fd40511434851f489204ad2c4d1335154648d244b52e4ed475212f ++
      wordBlock 10 60 0x882105c160681b050150601904c120380f040110300d01c0602c0a00c020000101005020095254a5655a595665354b5314e54d545755e59d6853d505a56a5c55555951549575615b5715f ++
      wordBlock 10 36 0xf03d0f8410e0390fc400e83b0b82f0c4320d8370c0350cc340a82b098270a0290b02d0741c07c20090230941e).toArray

theorem row3890_length : List.length beta1betaModes.m1350.bad = 576 := by decide +kernel

theorem row3890_window0 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩ (stencil GateBits.models[3]! 1350).kinds (stencil GateBits.models[3]! 3890).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1350.bad beta1betaModes.m3890.bad row3890_addresses 0 100 = true := by decide +kernel

theorem row3890_window1 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩ (stencil GateBits.models[3]! 1350).kinds (stencil GateBits.models[3]! 3890).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1350.bad beta1betaModes.m3890.bad row3890_addresses 100 100 = true := by decide +kernel

theorem row3890_window2 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩ (stencil GateBits.models[3]! 1350).kinds (stencil GateBits.models[3]! 3890).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1350.bad beta1betaModes.m3890.bad row3890_addresses 200 87 = true := by decide +kernel

theorem row3890_window3 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩ (stencil GateBits.models[3]! 1350).kinds (stencil GateBits.models[3]! 3890).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1350.bad beta1betaModes.m3890.bad row3890_addresses 287 70 = true := by decide +kernel

theorem row3890_window4 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩ (stencil GateBits.models[3]! 1350).kinds (stencil GateBits.models[3]! 3890).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1350.bad beta1betaModes.m3890.bad row3890_addresses 357 59 = true := by decide +kernel

theorem row3890_window5 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩ (stencil GateBits.models[3]! 1350).kinds (stencil GateBits.models[3]! 3890).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1350.bad beta1betaModes.m3890.bad row3890_addresses 416 53 = true := by decide +kernel

theorem row3890_window6 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩ (stencil GateBits.models[3]! 1350).kinds (stencil GateBits.models[3]! 3890).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1350.bad beta1betaModes.m3890.bad row3890_addresses 469 48 = true := by decide +kernel

theorem row3890_window7 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩ (stencil GateBits.models[3]! 1350).kinds (stencil GateBits.models[3]! 3890).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1350.bad beta1betaModes.m3890.bad row3890_addresses 517 44 = true := by decide +kernel

theorem row3890_window8 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩ (stencil GateBits.models[3]! 1350).kinds (stencil GateBits.models[3]! 3890).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1350.bad beta1betaModes.m3890.bad row3890_addresses 561 15 = true := by decide +kernel

theorem row3890 : Transfer.Receipt (stencil GateBits.models[3]! 1350) (stencil GateBits.models[3]! 3890)
    beta1betaModes.m1350.bad beta1betaModes.m3890.bad := by
  refine ⟨.reverse,⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩,row3890_addresses,by decide +kernel,by decide +kernel,Transfer.checked_windows ?_⟩
  have h := (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join row3890_window0 row3890_window1) row3890_window2) row3890_window3) row3890_window4) row3890_window5) row3890_window6) row3890_window7) row3890_window8)
  rw [row3890_length]
  exact h

end Seven.GateSheet.beta1betaTransfers139
