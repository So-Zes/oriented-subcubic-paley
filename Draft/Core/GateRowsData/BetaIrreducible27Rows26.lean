module

public import Draft.Core.GateRowsData.Suffix311111
public import Draft.Core.GateRankedSpan
public import Draft.Core.GateRowsData.BetaIrreducible27Modes
public import Draft.Core.GateRowsData.BetaPrefixLists

@[expose] public section

/-! # Scalar-representative centre-word blocks -/

namespace Seven.GateBits.BetaIrreducible27Rows26

def input0 : Chunk := ⟨345,
      wordBlock 18 60 0x36e90dd9438074e40d39400e50d39614e60a3a868ea1b3ae30eb9c3ae9132464c99936764dd25374a4e10138464e5093b614f0b53c6a4f591567655d2557715604d581b561015d5457591660a59d2569425b0a96c2d5b5896d64cc4bb3362ccd933712ced87511bd4c0f5344d4dd35712d5c5b5751d846b6305d8d90b5a92ee8538425a10b674a ++
      wordBlock 18 56 0x4c8d4b0354d8d4b5852f694dd933a40cea0b3ae2ceda53b6b530764c98139414e9993c254f181524656d71660d5b1ab3136ccc173541cdcdb3751cddc7511ed45735174d5d535b49d6d335b5cd84b76159d8c0f6903da4636b4a2d414b5812d8c8b7162de48b902340ccd5003540cd58135c58d9133664cda1b36c6cdba3⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h0 : BetaIrreducible27Modes.m2524.check models[3]! input0=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input1 : Chunk := ⟨346,
      wordBlock 18 60 0x3686cda1c36c6cdba338074e40d39400e50d39614e70a39e28e7923a068e9023a830eb194c0b932664d9d9374e4e1193b614f0893c64548d15244558c9563455d4558135614d59435715162445982968435a5616c2a5b19330a9ccd1b3360ccd933481cdc4b3b61d42cf511bd44cf5280d4c0f5481d5d276302d8c176364d9d30b50135405681a ++
      wordBlock 18 45 0xb985581acb5852dcc4bda53a82cedaa4c1d939414e999584656d715d535a50d6c6ccc5db3305cdac73881cea8750b1d457b5489d5d535756d6a275b5cd82af612dd8c0f6548dad2cb02e2d414b6362dc44b7922e408bda22f6a8d632358d8d7123644cd993⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h1 : BetaIrreducible27Modes.m2524.check models[3]! input1=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input2 : Chunk := ⟨347,
      wordBlock 18 60 0x358d8d79235e50da1b36870dba136e90e5ad39e48ea0c3a86ceba44c0b932664d8d936764dd3938404e11939424f1953d64541cd5244558d1574955dc558135614d5943570515d545a06d68405a10d69425ad316c645b58b30adccd1b3362ccd933b61d456f5751d82b7615ad8a176364d9a33668d2ee853d6259d29695accd9b5284d8a13674a ++
      wordBlock 18 53 0xe42b580ad606dd952cd99039620e99a3a82cedaa3b6b530764d83938454e5055756561195b5c5754d62455ad2d6c55cc5db3285cd2033485cd2b73541cddc7515ed45d352b0d52135541d5d3b5756d5dcb5b4bd6d7360acd92336688dad2cb02e2d604b5a82d8d8b7912de48bba22ee90bdaa340ccd581⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h2 : BetaIrreducible27Modes.m2524.check models[3]! input2=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input3 : Chunk := ⟨348,
      wordBlock 18 60 0x35e50d9033664cda1b36c6cdba337650e01d39434e58d39c28e71239e28ea193ac68eb8c3ae70eba44c0b936314e1013c644f19552745584556365604d581b571515c6458075624459829681b5a10168455b0b730adcca9b3302cd2073689cda3b511bd44cf5280d4a1b52b4d4c0f5903d82b76285d8c0b6a8c2d0a4e505558c5681acca1b5284 ++
      wordBlock 18 54 0x2e614d01e4d9d5606dcc4d75486d84acba262f694db9c3764ce50339e34ea0b3ae2cedaa4d84538454f1815074558595654559c16609598356c555b1b730b6ccadb3305cd2173881cea875484d52275881d6a276488d92276688da40cb5052d6a0b6362dc48b7922e408ba212f688d0333540cd611358d8d712⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h3 : BetaIrreducible27Modes.m2524.check models[3]! input3=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input4 : Chunk := ⟨349,
      wordBlock 18 60 0x3a408ea0c3a864ea1b3ac69302e4d8c536364dd3938404e1193c2d4f1915073558455634558d956725604d58405614d59435654d5c1457551601d5a06d68435a56d6b4c5b0b16c2d5b1896c64cc2b7312ecca9b3364cd20734a9cda3b3712d456f5286d4c035306d4d135481d5a275712d827760add8a176302d8d936485d9d3138425a10b3306 ++
      wordBlock 18 45 0xe42b5890f30b5d5513654b3604cda093a82d30764e9993b6656d715b645754d660d5a50d6c6acc4db3176cca173485cdcdb3881cea875136d457b5174d5c435754d95336b4b2d8d8b7162e408ba21340ccd50035844d7163686cda1c38074e42d39400e70a⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h4 : BetaIrreducible27Modes.m2524.check models[3]! input4=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input5 : Chunk := ⟨0,
      wordBlock 18 60 0x2ac6caba3310a4c5ad318c4c63631cc8c7923282ccb0b32d2ccb8b458591656459d916d645d59181a4656d1c2a471511c64471b11d54498d926764a0752c254b1912da551829463151d39481b5210d495b536aa128684bda1c14870aa1c2d87356223488bd622f68a8722c258b2962ce58b69642339282e4a8992d2e4cad318c91c2c868722a19 ++
      wordBlock 18 60 0x4a6762a0c90dcc94ae29234a4cd29434a6892ad70ab6431234c68931a38c6f132b251913464691c2b474491d15476491daa4a475295e51b2546f15214d49025244d49435264e126684a9a136686d6e1d92876aa2266889d223668a87a2a638a9922b5c8ad92427390bd64a8e933564dab250b896d625c48979226c6ca505296b4a6352a86caa1c ++
      wordBlock 18 3 0x94ee318451c22⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h5 : BetaIrreducible27Modes.m1066.check models[3]! input5=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input6 : Chunk := ⟨1,
      wordBlock 18 60 0x2a86caa1c2ac60aba02ae90c42b31220c50031420c588316b4c63631cc8ca0b32d2d16164595916d645d59184046441195b465791c14499d526764a4612c644b5912da5519c146ca5206d48435256d4c2b531aa123484a1212f68687a1b5c8734a1d9488982228088ac222e08a8722ca5908ce42b09282e4b4b930ac95a825c591c2c4b19642f0 ++
      wordBlock 18 50 0x4a6754d1090dcc96d226e80a48d29320a50829634ab1e313a0c70831e20c790470ad295e4a66148135214d4910524694953526414d128489a12608499a12a084e821cea88a1623668a87a2a638aa622ac88ad92427390b024cd0250b894a8258589712268789b1e26e90a500296b4a636⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h6 : BetaIrreducible27Modes.m1066.check models[3]! input6=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input7 : Chunk := ⟨3,
      wordBlock 18 60 0x31420c528316a4c631318d8c6f231e291616458d91656459d9181e46101185846341191046461195a475511dac498d5263649d2527714a07528404a46129594b1812d64519c1474951dc94842530b54daa848da128684bda1b5c870b61cd08734a1cd5873b21d94888d6226088b8222f68b0962ca58b2b64a8992b224cd225c58aba18a86642f0 ++
      wordBlock 18 46 0x526449ba249d3094e829234a4c829420ab5c2ae70c68931b24c791471811d6251bc547715214149105344a12268499a12a684b9a1cea876aa2a1e8a9822acc8ad92423590b024cd093648942e2540095ac25b58979226c789ba429bc4aba4310a4c42d31320c500⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h7 : BetaIrreducible27Modes.m1066.check models[3]! input7=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

theorem span2524 : BetaIrreducible27Modes.m2524.Ranked models[3]! BetaPrefixes.p331 131 136 :=
  (((ModeRow.Ranked.leaf (j:=131) (ids:=BetaPrefixes.p331) input0 (by decide +kernel) h0).append (ModeRow.Ranked.leaf (j:=132) (ids:=BetaPrefixes.p331) input1 (by decide +kernel) h1)).append ((ModeRow.Ranked.leaf (j:=133) (ids:=BetaPrefixes.p331) input2 (by decide +kernel) h2).append ((ModeRow.Ranked.leaf (j:=134) (ids:=BetaPrefixes.p331) input3 (by decide +kernel) h3).append (ModeRow.Ranked.leaf (j:=135) (ids:=BetaPrefixes.p331) input4 (by decide +kernel) h4))))

theorem span1066 : BetaIrreducible27Modes.m1066.Ranked models[3]! BetaPrefixes.p331 0 3 :=
  ((ModeRow.Ranked.leaf (j:=0) (ids:=BetaPrefixes.p331) input5 (by decide +kernel) h5).append ((ModeRow.Ranked.leaf (j:=1) (ids:=BetaPrefixes.p331) input6 (by decide +kernel) h6).append (ModeRow.Ranked.leaf (j:=2) (ids:=BetaPrefixes.p331) input7 (by decide +kernel) h7)))


end Seven.GateBits.BetaIrreducible27Rows26
