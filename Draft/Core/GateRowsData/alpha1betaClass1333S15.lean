module

public import Draft.Core.GateClassMaskBank
public import Draft.Core.GateChunkBits

@[expose] public section

/-! # Signed named exceptions of the alpha1beta gate -/

namespace Seven.GateCore.alpha1betaClass1333S15

open GateTable

def small : List ℕ := GateBits.wordBlock 26 60 0xa4646668fff8ca3ffd8a8f8f00a3e3b5a8f86f6a3e1b328e17d8a385eba8dcf7aa3607228d819ea35f1b28d7c42a35e6fa8d7994a35ddbe8d7761a35dc428d76e6a3160ea8c581ea2dc43e8b7101a2db1aa8b6c4ea257d3a895f24a203e86880f69a1f2c2e87cafda1f2ab287ca82a1dfe92877f7a9df300277cbe49dc3ed6770fa79d682ce75a07b9d4c52e7531059cec64273b1749cc5ab67316679c57b22715e9e9c4e68e7139959bcb1ae6f2c5d9bb760e6edd759b5af4e6d6b9b9b4f13a6d3c24 ++
      GateBits.wordBlock 26 60 0xac19136b05effac17bc6b05c51ac1710eb05a5aac168fab059a3ac16656aeec29ab9d2e6ae7481ab40bb6ad02b5ab112aeac4473ab0f716ac3d7faac4fd2ab13a0aac451aab10f2aabb9c2aaee1caaa8da2aaa314aa8dd5eaa3749aa8cb72aa3288aa0a87ea82a11a9bed46a6fb43a98739ea61cd9a9868e6a61a2ba93bb42a4eeb4a93b866a4ee0ba921b26a486bba916026a457fba50fd92943f48a4fb45a9272dba49cac6924d57a4934b6920a59a4828be92024fa48089691942ea4650129191c3 ++
      GateBits.wordBlock 26 60 0xb7879eede1e35b36c10acbea22b2fa73acbc49eb2f112acb9f1ab2e7b1acb99beb2e65aacb5412b2d4efacb5289b27705ec9dbd1b276dfac9910fb264326c92083b2480f6c8faffb23eae6c8f916b23e3b2c8f851b23e02ec6e98fb1ba606c57d1fb15f446c4e9bdb13a6bec4e461b13914ec4e32fb138c86c34507b0d13e6c2d16eb0b4512c1a7e0b069f12c189afb062686c11a55b04691ec11119b04442ec0ec9fb03b1a2c0ec3eb033d36c0cf3fb0327c6c0c9e3ac3debab081d5ac2071eb0645b ++
      GateBits.wordBlock 26 60 0xbeb525efad374beabd2efaaf3dbe98f92fa63babe97746fa5d99be8e136fa3815be8d67efa3567baac916eab1ffbaa3306ea8c7bbaa1d96ea871fba906e6ea4173ba744b6e9d0e7ba72956e9ca0fba0562ee81545b9f9feee7ca83b9f28f6e7c7d5b9f1e3ee7c527b9f1386e7c403b9f0f2ee7bd1db9ef35ee5afe5b96be7ee3fb0db8febfee3d08fb8979bee25e29b868b6ee1a295b8655d6e1952fb7ff85edffe09b7e29fadf8a54b7e20bedf8821b799932de6630b790ffede43b9b790b6ede42a3 ++
      GateBits.wordBlock 26 60 0xc64084f190127c64046717b4fbc5ed30f17909bc5e4157178d64c5e3523176869c5da08f174515c5d114f174445c5bdd5316f738c5bb27316ec80c1dbc2f076ee1c1bf9ff06fe55c1b63ef06d8d1c1b593706d623c1acddf06b34dc1acadb047d13c11f36f032e1dc0cb7970268f5c09a2bf00b225bfbbbbafeee9abfb25aafec916bfb1f0efea3e6bfa8e4afe58debf9622afe4e85bf938fefe4e26bf9374afc9897bf2617efc4585bf11536fc438ebf10d92fc42d7bf10a7efb1a1cbec67cafad4dd ++
      GateBits.wordBlock 26 36 0xc8cfa6b233e7ec85648f1f4c5cc7d31031f2c34c7cb0631f2205c7c86ff1f217cc7c85831ddc95c77713f1db711c76db2f1db6adc7646371d9147c751a171d463fc74ef371d3b87c6fd62b1bf56ec6c397f1b0e51c670cb719c303c6709771952a1c6549df192d1dc64b3cf190799c641dbf19023d

def bans : List PortPair := [(1,2),(2,3),(1,4),(2,4),(3,4),(0,5),(0,6),(1,6),(2,6),(5,6),(0,7),(3,7),(5,7)]

def plans : List (ℕ × ClassPlan) := [
  (1984180736,⟨1,(0,4),[],[]⟩),
  (609497600,⟨0,(0,0),[(2,3)],[]⟩),
  (1951674880,⟨1,(0,5),[],[]⟩),
  (643052032,⟨0,(0,0),[(2,3)],[]⟩),
  (1985229312,⟨1,(0,5),[],[]⟩),
  (1984172048,⟨1,(0,4),[],[]⟩),
  (1951666192,⟨0,(0,0),[(4,5)],[]⟩),
  (1985220624,⟨0,(0,0),[(4,5)],[]⟩),
  (1947480080,⟨0,(0,0),[(1,4)],[]⟩),
  (1981034512,⟨1,(0,1),[],[]⟩),
  (373567504,⟨1,(0,1),[],[]⟩),
  (1984180240,⟨1,(0,4),[],[]⟩),
  (341061648,⟨0,(0,0),[(0,3)],[]⟩),
  (1951674384,⟨1,(0,5),[],[]⟩),
  (374616080,⟨1,(0,1),[],[]⟩),
  (1985228816,⟨1,(0,5),[],[]⟩),
  (1947468304,⟨1,(0,1),[],[]⟩),
  (1712587280,⟨1,(0,1),[],[]⟩),
  (1981022736,⟨1,(0,1),[],[]⟩),
  (1948516880,⟨1,(0,2),[],[]⟩),
  (1982071312,⟨1,(0,2),[],[]⟩),
  (373555728,⟨1,(0,1),[],[]⟩),
  (1715733008,⟨0,(0,0),[(1,4)],[]⟩),
  (1984168464,⟨1,(0,4),[],[]⟩),
  (341049872,⟨1,(0,1),[],[]⟩),
  (1951662608,⟨1,(0,5),[],[]⟩),
  (374604304,⟨1,(0,1),[],[]⟩),
  (643039760,⟨1,(0,2),[],[]⟩),
  (1716781584,⟨1,(0,5),[],[]⟩),
  (1985217040,⟨1,(0,5),[],[]⟩),
  (1984172560,⟨0,(0,0),[(0,2)],[]⟩),
  (1951666704,⟨0,(0,0),[(0,2)],[]⟩),
  (1179914768,⟨0,(0,0),[(1,4)],[]⟩),
  (1985221136,⟨1,(0,5),[],[]⟩),
  (1930703376,⟨0,(0,0),[(0,3)],[]⟩),
  (1947480592,⟨1,(0,1),[],[]⟩),
  (1712599568,⟨1,(0,1),[],[]⟩),
  (1981035024,⟨1,(0,1),[],[]⟩),
  (1931751952,⟨0,(0,0),[(1,4)],[]⟩),
  (1948529168,⟨0,(0,0),[(0,3)],[]⟩),
  (1713648144,⟨1,(0,2),[],[]⟩),
  (1982083600,⟨1,(0,2),[],[]⟩),
  (1714696720,⟨0,(0,0),[(1,4)],[]⟩),
  (1983132176,⟨0,(0,0),[(1,4)],[]⟩),
  (1933849104,⟨0,(0,0),[(0,3)],[]⟩),
  (373568016,⟨1,(0,1),[],[]⟩),
  (642003472,⟨1,(0,2),[],[]⟩),
  (1715745296,⟨0,(0,0),[(1,4)],[]⟩),
  (1984180752,⟨1,(0,4),[],[]⟩),
  (324284944,⟨1,(0,1),[],[]⟩),
  (1934897680,⟨1,(0,5),[],[]⟩),
  (341062160,⟨1,(0,1),[],[]⟩),
  (609497616,⟨1,(0,2),[],[]⟩),
  (1951674896,⟨1,(0,5),[],[]⟩),
  (374616592,⟨1,(0,1),[],[]⟩),
  (643052048,⟨1,(0,2),[],[]⟩),
  (1179922960,⟨0,(0,0),[(3,4)],[]⟩),
  (1716793872,⟨1,(0,5),[],[]⟩),
  (1985229328,⟨1,(0,7),[(5,6)],[]⟩)]

private theorem positive : 0 < (portList (packedStencil 1 1333).kinds).length := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem separated : ClassPlan.separated (packedStencil 1 1333) positive bans=true := by decide +kernel

theorem signatures : small.all (signatureFits (packedStencil 1 1333).kinds 15)=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem computed : ClassPlan.masked (packedStencil 1 1333) positive 4 small 15 bans plans=true := by decide +kernel

theorem extension (bad : List ℕ) (directions : ℕ)
    (incl : ∀ w ∈ bad, signatureFits (packedStencil 1 1333).kinds directions w=true → w ∈ small) :
    ByClass (packedStencil 1 1333) bad directions := by
  apply ClassPlan.bank_masked separated _ computed
  intro w hw sig
  have found := incl w hw sig
  exact ⟨found,List.all_eq_true.1 signatures w found⟩

end Seven.GateCore.alpha1betaClass1333S15
