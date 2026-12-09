module

public import Draft.Core.GateRowsData.Suffix311111
public import Draft.Core.GateRankedSpan
public import Draft.Core.GateRowsData.BetaIrreducible25Modes
public import Draft.Core.GateRowsData.BetaPrefixLists

@[expose] public section

/-! # Scalar-representative centre-word blocks -/

namespace Seven.GateBits.BetaIrreducible25Rows32

def input0 : Chunk := ⟨3,
      wordBlock 18 60 0x29e84ab182ae90c429310b4c4c831400c631318d8c6f231e48c7aa458b916d646101191046461195a476b126354a065281d4a10128704b1812d64518c5467051b294749521014872525294c2d5352a121e848ba12ae84b4212d684bda1a1e870b61cd08734a1cd5888d6226088bda2c1d8b2b6423692a264ac892b2a4cad25c58a6312a86642f0 ++
      wordBlock 18 60 0x31224c4c9313c0c54931c40c79132d251992471811d12475891daa4a0792d5c523414900524414d128491a12608499a1d5c876aa226688d9223a48a87a2a608ab222acc8abd22b5c8b2162c8d8b5924235928c64ace92bc64af2930a64c8d933224cd093648942d258b8963625e489b1e26d709ba429064a41d290b4a50029460a5a1296a4a635 ++
      wordBlock 18 8 0x84e8926cd93568941e29320a4cd293c0ab64⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h0 : BetaIrreducible25Modes.m1084.check models[3]! input0=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input1 : Chunk := ⟨7,
      wordBlock 18 60 0x29680a5a5296b4ab1b2ad84aba02ae90c48831320c5ad31bc8cb4b45b5919104656d199047651267649d2527614a56d4670519d946ca51d2147495210148425252d495b84a02128484aa212ac84b5a12f6872b61cd287652226088bda23608aa262da590bca42f6932ae4cd2256a097162ac64c5a84656129584b1954672872b222f090bc24a8b ++
      wordBlock 18 56 0x2558128c890e40979525ea097ac29234a54829bc0c50131a24c71131ea0cb1332c691842471891d12499d128454a4012d584b58d49105244d4990534494d4b536a14dad8491212608499a13a086d6e1d9088a122a648aa322af08ad622b5b90902428392b3a4af092d6e4ca925c489b1b26c789ba429400a50129460a519⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h1 : BetaIrreducible25Modes.m1084.check models[3]! input1=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input2 : Chunk := ⟨8,
      wordBlock 18 60 0x29404a51829684a5a9298d4a63629e84ab182ac6caba4310a4c42d31220c500318c4c63631ea8cb4b458b9163645b59181e46441195a4656d1dac498d527494a56d2c2d4b5812d64518c546ca51d21474952521494b5256d4c2d536aa121e848ba12d484b5a12f68687a1c2d872a21cd28735622f588bda23608abc62c1d8b2b529588a8664a8b ++
      wordBlock 18 56 0x49b31499149b3548359356897aa25eb0a4cd2ad90c4c931c40c79132c4d18d6466491d10475811d6249d2127604a0d52d6351b2549105244d499284d821d5c8764a221d88d9223a48a87a2acc8abd22ccd8b592428390bd64a3192b3a4af29335494a82546095ac25b58971025e489b1826c6c9ba429064a42d290d4a500⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h2 : BetaIrreducible25Modes.m1084.check models[3]! input2=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input3 : Chunk := ⟨10,
      wordBlock 18 60 0x29694a5ad298d8aa1c2ac60ab1b31220c548316acc5ad318d8c712328cd162e459d9181a4607919104656d1c2a475711d64499d927494a06d2c1d4b1912d614b695462a51d21474951d39481b520c948335210d494884872123684a021b5c870b61ca8888d22235888da23608a86e2c1d8b6964233928ce4a8892a264ca82ac652958870b24a8b ++
      wordBlock 18 56 0x256ac9b1029520ab6431404c68931c40c71132e4d16664644d1992474491d15475811d92476a9263449999267449d2128355264d4d4b8491212468499a135884d821366869921b5e86d921c1a8764a221d88d9a2a638a9922b608ad922d618b592422b908d64a3293648942e2540095ad25e489b18290d4a50029414a51d⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h3 : BetaIrreducible25Modes.m1084.check models[3]! input3=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input4 : Chunk := ⟨14,
      wordBlock 18 60 0x46079195e470711c2a470b51d64498d526764a065281d4a56d2c2d4b5912da5518a94631518d94676520a948325210d4873530b5901e6457991ab666499993680d5a1a56a865aa646aa25aba3700cdc843721cdc99372a25cb4ba40ba90d6a446e9c64a744aa01da9326a4cda93d6a505ab192c076b1326c4cd470b12631642b9c073a8476c073 ++
      wordBlock 18 55 0x148d145ea99ba268571ca31a8192ccd1458a9176645e4918d649d992c1c51b254c29536499066646a9984666449991a66c6d9b5e68235a15e6a475aa1b6a871ab1b6ad71c19372409ca8ea419a94aea819aa074a9206a48da92b6acadab336ad05ab6b6c0f1b044ec489b1236c4a9b12b6c505b16aecd15458b916d6⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h4 : BetaIrreducible25Modes.m1084.check models[3]! input4=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input5 : Chunk := ⟨15,
      wordBlock 18 60 0x4606d181e461012636499d92918519c146ca5206d4833521014842521c148725252d902e641d9915e646b59910668719b94681cda1a56a461aa636a991aba0700adc0337210dc87372201c888722a1c990729cdca8872d2e901ea435a94a8a56a29c64a74429daca8196a11ea9322a518b1222cd12470b12c6566641a075a81d6ac65b01cec4c8 ++
      wordBlock 18 41 0x117a851c414790a807118d2464491c624764126604b07146c8523414d4b536a1906666e81a15e6a1d5a8856aa31ab5b6ad71c14b7056dc9107286e9c62a76b6a48da9696ac63b10aec4adb16b6ccadb3342cd02b3441162e45b591716⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h5 : BetaIrreducible25Modes.m1084.check models[3]! input5=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input6 : Chunk := ⟨16,
      wordBlock 18 60 0x521c1494b5256d4c2d6407991ac664419b9466e91a01d68695a1ad6a101aa196a981aa646aa25ab596ad85aba0701d5c08b702b9c8707220dc888722a1c99072d2e902ea435a911ba510294a8a54029518a56a29c64a74429daca8076a065a83daa11ba9116a465a9326a4cda9462ac64b01d6c0f6b11c2c4cd4a5612c65642b99990681d5ca8b ++
      wordBlock 18 53 0x117a847101ca31a546ea06445c411790463591d10476a146c9535219a6066e81aa746aa31ab637052dc91372a39cb5ba52ba9c60ab2b6c0f1b044ec48db133ac503b16b6ccadb3356cd10b344ecda8458b916d64607918404656d1c2d476b12636499d528194a1c1295b4b0752d604b5854631518d94748⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h6 : BetaIrreducible25Modes.m1084.check models[3]! input6=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input7 : Chunk := ⟨17,
      wordBlock 18 60 0x4a07528404a1c129184b0752c604b5914631519c146ca51d254842521c1487252529495a530b54daa641d990ad646b19840666499b5c66e51a01d680d5a0766a101a9186a865aa606ad65aba4702b5c84072a26901ea435a9500a734a9cd5a8076a076a847aa460a91c2a4c8a9336a500a9462c072b11c2c4f0498c5467251d2990aea447aa0f5 ++
      wordBlock 18 60 0xb323518d2471811daa4a0d52d5951b2146c95232148d0524419194664499916664799a60669999b1e68235a8856a999ab5c706a5c910729c1cb49a419a94aea56b29c60a718a9daaa9216a48da9686acadab336ad18ab686ada4b03c6c429b1226c48db12b6c5a9b340acd10458b916d645c59181e463411910470b51d64476511dac498d92761 ++
      wordBlock 18 8 0x70646a1a445ea9479153441c031728c6ac8d⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h7 : BetaIrreducible25Modes.m1084.check models[3]! input7=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

theorem span1084 : BetaIrreducible25Modes.m1084.Ranked models[3]! BetaPrefixes.p331 2 10 :=
  ((((ModeRow.Ranked.leaf (j:=2) (ids:=BetaPrefixes.p331) input0 (by decide +kernel) h0).append (ModeRow.Ranked.leaf (j:=3) (ids:=BetaPrefixes.p331) input1 (by decide +kernel) h1)).append ((ModeRow.Ranked.leaf (j:=4) (ids:=BetaPrefixes.p331) input2 (by decide +kernel) h2).append (ModeRow.Ranked.leaf (j:=5) (ids:=BetaPrefixes.p331) input3 (by decide +kernel) h3))).append (((ModeRow.Ranked.leaf (j:=6) (ids:=BetaPrefixes.p331) input4 (by decide +kernel) h4).append (ModeRow.Ranked.leaf (j:=7) (ids:=BetaPrefixes.p331) input5 (by decide +kernel) h5)).append ((ModeRow.Ranked.leaf (j:=8) (ids:=BetaPrefixes.p331) input6 (by decide +kernel) h6).append (ModeRow.Ranked.leaf (j:=9) (ids:=BetaPrefixes.p331) input7 (by decide +kernel) h7))))


end Seven.GateBits.BetaIrreducible25Rows32
