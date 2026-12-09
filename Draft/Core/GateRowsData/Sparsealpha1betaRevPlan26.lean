module

public import Draft.Core.GatePointBits
public import Draft.Core.GateChunkBits

@[expose] public section

/-! # Single-request tests for the signed exterior colours -/

namespace Seven.GateBits.Sparsealpha1betaRevPlan26

open GateTable PointBits

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def codes1108 : Array Nat := (wordBlock 8 60 0x6500000065000000650000a1650000a1650000a1650000a1650000000000000000000000000000000000000000000000000000000000000000 ++
      wordBlock 8 4 0x65).toArray
def d1108 : Chart :=
  let commands : Array Action := #[.empty, .directed (.high 2) (.low 2), .directed .zero (.low 4)]
  ⟨[.tip,.mark,.run,.mark,.mark,.mark],[2,14,49,14,14,14],(wordBlock 2 60 0x10101090909090000000000000000 ++
      wordBlock 2 4 0x1).toArray.map (fun i => commands[i]!)⟩

def b1108_0 : List Nat := wordBlock 22 36 0x1eafb47ae391ec2147b2d119a89466ae919baf466df9298e2ca669b29accca682330c6d4c333d30d624c395d352740d4a94353690d4e683221c0c89f8323110c8abc7d75b1f61407d8e31f651488057e203ab8817de2084394ee9253c6894fde25403c
theorem h1108_0 : d1108.checked b1108_0=true := by decide +kernel

def bad1108 : List Nat := b1108_0
theorem ok1108 : d1108.checked bad1108=true :=
  h1108_0

def codes1109 : Array Nat := (wordBlock 8 60 0x4300430043004300430043c10dc10dc10dc10dc10dc10dc10dc10d0000000000000000000000000000000000000000000000000000000000000000 ++
      wordBlock 8 4 0x430043).toArray
def d1109 : Chart :=
  let commands : Array Action := #[.empty, .directed (.low 4) .zero, .directed .zero (.low 4), .directed (.high 1) (.low 1)]
  ⟨[.tip,.run,.run,.mark,.mark,.mark],[2,49,49,14,14,14],(wordBlock 2 60 0x333333999999990000000000000000 ++
      wordBlock 2 4 0x33).toArray.map (fun i => commands[i]!)⟩

def b1109_0 : List Nat := wordBlock 24 60 0x80df2880dfec80db547fb7a07fc2587f82087f85dc7fcd107fd0e48f7e4c8f82e48f8b508f8d9cba5768baa4bcb8e28cc7934cc8295c733e34738d10746e287369d87373cc81eee4824194828c9c81fb24820f0c90ef2b91365f9137239137e791396f913af7913bbb913e07913a339f4aef9e79279f55a79ff04f9f68cbad27b4ae4f3cae5000ae50c4ae524cae5498ae56e4ae586cae53d4bb43fcbbd574bbd7c0bbd884bbd948bbdb94bbdc58bbdd1cbbda0c ++
      wordBlock 24 40 0x8c21ac8cb0148cb7bc9ae4cc9b7f749a084ca9bfa8a9c37ca9d454a9d8ecb769ccb895ec7f8cc07f8d847f90947f91587fd7c87fd88c7fdb9c7fdc608026a48071ac80b8e080b9a480bcb480bd788107bc7f41b87f427c7f458c7f46507f97787fa2307face87fb18080d6bc80d78080d90880d5f880dda0
theorem h1109_0 : d1109.checked b1109_0=true := by decide +kernel

def b1109_1 : List Nat := wordBlock 24 60 0xa5c9dfa6104fa6135fa614e7a617f7a44e1fa4512fa452b7a455c7a584f7a58fafa46e47a472dfa54f5fa553f7c2024fc2df93c121377b66d48b555089e2c089f830983f489854b898588cc3357c8c24bc8c2dec8c6fc48c70888c72108c6f008c76a88c78308c78f48c745c8bec148c2f748c30fc8c371c8c38a48c7a7c8c7c048c82248c83ac8cc5848cc70c8ccd2c8cceb48d18348d633c8b99648b9aec8ba10c8ba2948c3a2c8c44e48c4f9c8c5a548c1a04 ++
      wordBlock 24 40 0xaefe90bd79b8bd7c04bd99e077f3e7786163786c1b94e7eba34473b1d383b1de3bb1e2d37a05b77a08037a2f0f7a32e39716d39761dba55a17a564cfa56c77a5fa1ba5fadfa5fc67a5f957a600ffa60287a6034ba5feb3a56f87a49927a49c37a49dbfa4a0cfa4e8c7a533cfa57a3fa57d4fa57ed7a581e7
theorem h1109_1 : d1109.checked b1109_1=true := by decide +kernel

def b1109_2 : List Nat := wordBlock 24 60 0x51a7f550868d508441508b25508e3550d19550cf4950d62d50d93d512135516c3d51b2ad51b06151b74551ba5552024d503b8550393950401d50432d51bd65517d156037f15ef3516062d15ea8496024090886e50967fd0838091947511a81fd1a61d528eac5373b0d371ae537228d608ebb625ce50a637c0a638b0a85590a892d1ba658385f68379e084640ac46db5446a5bc5537dc5502445506180c73d30c786b0c88700c889d83e8f8a0c0a8a1b35ca0e0d0 ++
      wordBlock 24 40 0x4120594f7ce14e38cd5e0bf15dcba15dd03906625006649c066a07066a2525e64125e88d25e95125e4b925ead925ec6125ed2525ede926ce3d263e25264071261c75262049434f41439a4950a6b550ab4d5187cd518c65519285519d3d51a4e550248d50255150261550279d5029e9502c35502dbd502925
theorem h1109_2 : d1109.checked b1109_2=true := by decide +kernel

def b1109_3 : List Nat := wordBlock 23 60 0x27fb284fe3f09fff0140168280458500bc09a3bc934b4d26223a4c56d50e95aa2b3cd6037f8c0c5b1842d22f5984602411705a76e10aadc2c0db57f3b6b07a6e1b62dc3911b882fb711546d3e1eda7e89b4fe9b6a0046d412eda8321b507cb6a0356d6a86dad139b5aeb36b6386d9130db6d69b76c4b6ec946ddc38dbb9f9b806f37130d6e2430dc4e81b8a0136a2816d4318da8c51b51bb3702f9425b70854cf108387290b15524ce8a45981 ++
      wordBlock 23 40 0x5a8638b52e216a6262e33845c7c78b923d1726c62d64cc5acb20b599516b3ee2d69645ad450b5b1d16b4502e08a47a4f32f5bb35eb7c8bd70557ad902f5ca85eb9b2bd74297aeceaf03481e08dc3bcf1c77a2d12df806558cacb88b994370b2d58c41306802abd8041c404da7409fce013fb48
theorem h1109_3 : d1109.checked b1109_3=true := by decide +kernel

def b1109_4 : List Nat := wordBlock 22 23 0x115c9847caa2e135cb87852e21e8b9a472e6cf0b65a42dddc4b764b2de198b78972e28ccb890d2e2ca0b8b592e73d4b9bcf2e77a8b9e1b2ec2b0bc36e2d47b4
theorem h1109_4 : d1109.checked b1109_4=true := by decide +kernel

def bad1109 : List Nat := ((b1109_0 ++ b1109_1) ++ (b1109_2 ++ (b1109_3 ++ b1109_4)))
theorem ok1109 : d1109.checked bad1109=true :=
  (PointBits.Chart.checked_append _ (PointBits.Chart.checked_append _ h1109_0 h1109_1) (PointBits.Chart.checked_append _ h1109_2 (PointBits.Chart.checked_append _ h1109_3 h1109_4)))

end Seven.GateBits.Sparsealpha1betaRevPlan26
