module

public import Draft.Core.GatePointBits
public import Draft.Core.GateChunkBits

@[expose] public section

/-! # Single-request tests for the signed exterior colours -/

namespace Seven.GateBits.Sparsebeta1betaPlan5

open GateTable PointBits

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def codes312 : Array Nat := (wordBlock 8 60 0x650000000000000000000000650000006500000000000000000000000000000000000000e1000000e10000000000000000000000e1000000e100 ++
      wordBlock 8 4 0x6500).toArray
def d312 : Chart :=
  let commands : Array Action := #[.empty, .directed .zero (.low 5), .directed (.high 2) (.low 2)]
  ⟨[.tip,.tip,.run,.mark,.run,.mark],[2,14,49,14,49,14],(wordBlock 2 60 0x80000080800000000040400000404 ++
      wordBlock 2 4 0x8).toArray.map (fun i => commands[i]!)⟩

def b312_0 : List Nat := wordBlock 24 15 0x9585719514e592fb388f02a38c1d298bf7a583c4a4839f208121088065747fe58174aad37414c370bd4b707243
theorem h312_0 : d312.checked b312_0=true := by decide +kernel

def bad312 : List Nat := b312_0
theorem ok312 : d312.checked bad312=true :=
  h312_0

def codes316 : Array Nat := (wordBlock 8 60 0x870000000000000087000000000000008700000000000000e100000000000000e100000000000000e100000000000000e100000000000000 ++
      wordBlock 8 4 0x87000000).toArray
def d316 : Chart :=
  let commands : Array Action := #[.empty, .directed .zero (.low 5), .directed (.high 3) (.low 3)]
  ⟨[.tip,.tip,.mark,.run,.run,.mark],[2,14,14,49,49,14],(wordBlock 2 60 0x8000800080004000400040004000 ++
      wordBlock 2 4 0x80).toArray.map (fun i => commands[i]!)⟩

def b316_0 : List Nat := wordBlock 24 6 0xc7291fc1ab43b292d69d9f1b9d43ee9c0a4d
theorem h316_0 : d316.checked b316_0=true := by decide +kernel

def bad316 : List Nat := b316_0
theorem ok316 : d316.checked bad316=true :=
  h316_0

def codes318 : Array Nat := (wordBlock 8 60 0x8700cb0087000fe18700cb0087000fe18700cb0087000fe18700cb00e100e100e1000000e100e100e1000000e100e100e1000000e100e100e1000000 ++
      wordBlock 8 4 0x87000fe1).toArray
def d318 : Chart :=
  let commands : Array Action := #[.empty, .directed .zero (.low 5), .directed (.high 4) (.low 4), .directed (.high 3) (.low 3), .directed (.low 5) .zero]
  ⟨[.tip,.tip,.mark,.run,.run,.mark],[2,14,14,49,49,14],(wordBlock 3 60 0x610621610621610621610208200208200208200208200 ++
      wordBlock 3 4 0x621).toArray.map (fun i => commands[i]!)⟩

def b318_0 : List Nat := wordBlock 24 60 0x9482af92e5c88e8d2a8dc11d8d9b998d94518b536386d0c786cb6586931f86805d866d9b84fb9d84f63b83a1d1839c1583510d810cbb80c33e80c1b37e9d277bc05979853d79828c795d087924c279120076cf1776cc66741f80741b4b73f5c772b05d72a858729d9b728ad97265556f81b46f76f76c5d356c51b66c3ef46b44636b44016b439f6b42db6b39626abf366abe726abd4c6abcea6abcc169b2f969b1d369b17169b10f69adad2ff2b62a07b21a06cb ++
      wordBlock 24 21 0xc8df45c8b0b3c8905bc70a83c16e0bc10e3bc0fd88c0e054b28b92b1cb90b1aa93b182ed992ebf99294197fd5e97fa9f976c7e9764b195dd7e95d07995cabc
theorem h318_0 : d318.checked b318_0=true := by decide +kernel

def bad318 : List Nat := b318_0
theorem ok318 : d318.checked bad318=true :=
  h318_0

def codes337 : Array Nat := (wordBlock 8 60 0xa10ba10ba10b0000a10ba10ba10ba10ba10ba10ba10ba10ba10ba10b0000000000000000000000000000a1a100000000000000000000000000000000 ++
      wordBlock 8 60 0xb000000000000000000000000000000000000000000000000000000000000000000000000a10ba10b ++
      wordBlock 8 8 0xb000b00000000).toArray
def d337 : Chart :=
  let commands : Array Action := #[.empty, .directed .zero (.low 5), .directed (.low 5) .zero]
  ⟨[.tip,.tip,.mark,.mark,.mark,.mark,.mark],[2,14,14,14,14,14,14],(wordBlock 2 60 0x666066666666660000000500000000 ++
      wordBlock 2 60 0x200000000000000000066 ++
      wordBlock 2 8 0x2200).toArray.map (fun i => commands[i]!)⟩

def b337_0 : List Nat := wordBlock 22 60 0x87021a16e9a847efa108ef83fefe0cebf793ae5e4e8c78f13de06b775d215d52cb6bbf4dac4f36adfbda893b6a23e1a86ef6a128da82576991ed9ce5262f0e98bb7662e1998b7a262b98965f6255e0a9533424f716d3b5fa4dc44933b934b139d21a12483d691d9c24665c90b873421d69082c23d2948f271a3ad108c46a230e328bc5f2270e089655625610892d6223b4488ccea2207c88493a2106486f6fb174fc851ce6 ++
      wordBlock 22 40 0xd40c9b4c2d6ce5b7f172afc5c49f16b07c5a5ff15706becdeef7d1abd583ae325ab858a6e160bb7c82ac702ab18faac4e7ab0d7eac35a4b0c89ac2fdab0b94abf8baa681aa93627a472ea919aaa4608a91512a27a3e6851799193e3984f8e0b7e362b78cb47e302168c02de2c1ef
theorem h337_0 : d337.checked b337_0=true := by decide +kernel

def b337_1 : List Nat := wordBlock 23 60 0x9f17993d3abe6e1594da28a986aff30245e5e527cb0dde94229f28207e4fad3479ca28f12fd1d12be3878bc6b56a8d69931ad2ae3384144f33a895ca50f013e1c55bc2d6b28485bd07126a0e00141b6c277a9deef4d9dde6a3bbcbbf754cd4ea9699d514b3aa1d27423a4e83b09d069d3a0a2a734f1ee6797dcc7dd398b22730cf4e5fb49c6637382c7f7058e0e04989bf91d36c86c6d0a0cd50dd9a9c5f3524126a18acd430ada83df3503ea ++
      wordBlock 23 40 0xc7d68d8a511b0ad8961542ec26fb584d37f09a6860c502bedf357cbd2af24c55dd6b2bb5ad575b46ae51ebdaddaab4e6cf6967ead292959f682b3baaf6179babf259578517aee6c558c74aacd7f55701eaad895535c5ea50bfd400b7a5db8548fa1e8d377d180a7a1620542436a7c6bbcf8bf9
theorem h337_1 : d337.checked b337_1=true := by decide +kernel

def b337_2 : List Nat := wordBlock 24 60 0x870bb686c23685471d84fdc584d2e584c5e184bd75849a3d84972d849295849049843f16834b8181d7698197197f581d7f2bdd7e4b7e7dea4d7d49857d1de17c3eed7c297d7bfac97bd3bd7bc2217bc0997bbe4d7bba7972e9f672e9e772e9c972df7f71f53771c7e271a65b71546f7131d26ed14f6e43826da3a76d02df6d00936c18976bd5d26b6aa26abf226a09ae6880266870e66797666744c6673e96669dce66854e6680b665829664fbc664427e642b96 ++
      wordBlock 24 40 0x9cb8d99a096e994a069929de980d0e975e89972b1596c78d9680769675be965bb6964ade9644be9643fa964026963b8e95e9859548bd92f07d92ac819093099054418f3d868f31518f28218ebc228eb9d68eb53e8eb22e8da6418d90d18d86198d70a98d0ea98ccfe18ae20d884a418814a987abc58762fe
theorem h337_2 : d337.checked b337_2=true := by decide +kernel

def b337_3 : List Nat := wordBlock 24 60 0xbc60fdbbdefdbbb4e1bb34ddb99b69b95ca1b839b1b83081b7d0a5b79055b68e79b6845db61709b5d841b5583db314a9b2d459b1e8a6b1c87eb152a1b11d09aefa56aeda2eadce41ad98a9ad3809acf7b9aa770daa3f1ea9d0dea9a90ea81c76a7f196a7dc26a7b146a75876a750cea73089a6e28ea6babea623cda62309a61a9da619d9a3e676a3c199a2dfbda295799f9b119f99899f93699f91e19f31419f26899efba99ef0f19defd99deeed9de4f99d031d ++
      wordBlock 24 40 0xd0bcb6d05c3ed038e9cfc62ecf2c2dcf2239ce405dcdf619cceed6ccdbb2cc3aeacb46aec9b7cac89bc9c80dfdc80d39c804cdc80409c7c24ec7bdb6c7022dc6f74dc6ed59c6336ac5ca86c3eb49c2ddbec2dc36c26f7ec247aec19309c07ac6c066e9bff716bfef6ebf812ebf595ebee509beaf71be0ea9
theorem h337_3 : d337.checked b337_3=true := by decide +kernel

def b337_4 : List Nat := wordBlock 24 41 0xe5c601e5013de4daf5e39965e2f89de15776e14211e138e1e0c5fee00a4ddfa009df9e81df9861df96d9dee821debd41deb96ddd44b9dcf2cddc0329dbb44ddb6261d9235ad9210ed91c76d91966d895b6d88e0ed87571d801fdd757ddd7162dd70e85d62689d4fed9d4f111d41cfdd3d2b9d34a8ed2b47ed127e6
theorem h337_4 : d337.checked b337_4=true := by decide +kernel

def bad337 : List Nat := ((b337_0 ++ b337_1) ++ (b337_2 ++ (b337_3 ++ b337_4)))
theorem ok337 : d337.checked bad337=true :=
  (PointBits.Chart.checked_append _ (PointBits.Chart.checked_append _ h337_0 h337_1) (PointBits.Chart.checked_append _ h337_2 (PointBits.Chart.checked_append _ h337_3 h337_4)))

end Seven.GateBits.Sparsebeta1betaPlan5
