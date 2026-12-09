module

public import Draft.Core.GatePointBits
public import Draft.Core.GateChunkBits

@[expose] public section

/-! # Single-request tests for the signed exterior colours -/

namespace Seven.GateBits.Sparsebeta1betaPlan224

open GateTable PointBits

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def codes3267 : Array Nat := (wordBlock 8 60 0x810081000000000000000061a3610761a3610700000000810081000000000000000000000000000000000061a3000061c300000000000000000000 ++
      wordBlock 8 60 0x610761070000000000000000000000000000000000000000000000000000000061a30000000000000000000000000000 ++
      wordBlock 8 8 0x0).toArray
def d3267 : Chart :=
  let commands : Array Action := #[.empty, .directed (.low 1) (.low 6), .directed .zero (.low 3), .directed (.low 1) (.low 5), .directed .zero (.low 4), .directed (.low 3) .zero]
  ⟨[.tip,.tip,.mark,.mark,.mark,.mark,.mark],[2,14,14,14,14,14,14],(wordBlock 3 60 0x1040000004d54d50008200000000000004c0440000000 ++
      wordBlock 3 60 0x5550000000000000000000004c0000000000 ++
      wordBlock 3 8 0x0).toArray.map (fun i => commands[i]!)⟩

def b3267_0 : List Nat := wordBlock 23 60 0x7756c2eeac6ddd586b6fb086df5ded9937da4a09b48fae691f20d23e05a47bdb40c9f66ed6acddaa19bb47afd30e5fa5b8ba9af1672652ce4be59c918ad2b415a0ffab41c356834aad06814fb1e279e2f4bcffa92bf7d2130523a2e13eeaee76cd40ed9a39c825638f5f871ebb4e3d589c7aae37e2546fc480df88b9a2ee72e68b0589e30a231512a32c23f41037ca746a4c90b876214dcaa248ae41ee1203dc1a06a4c00d496811cc1823977 ++
      wordBlock 23 40 0xa894a751284e97f454ef05d9b700736dfae697354d2e2d983d293055c660ab24c15559829cb305326438cc45836a8b069113f89a27ccc44f98e89f31513e3c227c7143e07f87c08500f31a01e0f3f30157e5ebefa1ae5f4316bd4e767a9c60f53819ea6f53cc4897988bef310d5e6205bbabb5
theorem h3267_0 : d3267.checked b3267_0=true := by decide +kernel

def b3267_1 : List Nat := wordBlock 24 60 0x914f47914f0e9022ee8f8cde8f57468f371e8f21ae8e60fc8e60f78e60be8dd31a8c88a98c889c891a68862c188453d78453b98453aa8453a48057c57df74c7df7427df72e7df71f7cd36579c68f78b08a7822d675c25c749e8e73e9d1717a027179da704de26e8bb26e8b8d6c3f8a6b9d62695148678f23678f1865ccf965cce8654a07640ab860035d5e297c5e220a5e21e05e21d45e218c5e21545d97fe5d97dc5c7f155c7efd57ceb357ce6e5738a354e063 ++
      wordBlock 24 40 0xb5910ab590c0af3497af3486ae10ddae10b8ad5c27ad5c05ab03a7ab0397a8ab57a82b7ba77f37a75f0fa73ee7a71ebfa5dbdca5dbd0a52711a52707a526f7a12b48a12b28a095189f4a589ecad89ecace9e3cd89dfc889dc6f09dbc389da6ee9da6e89da6c89a99e995724795723b9572389571fc94bd49
theorem h3267_1 : d3267.checked b3267_1=true := by decide +kernel

def b3267_2 : List Nat := wordBlock 24 60 0xdb2b18db2ad2d83ce4d83cc8d83c58d83c3cd6646fd66451d2f634d2f60cd1ca14d13404d0fe6cd0de44d0c8d4d007e4d007c6cf7a40ce2f7fce2f75ce2f71ce2f39ce2f2bcbd76bcbd6dfca3396c6af4ec6af36c5facbc5faa1c5fa4dc5fa15c1feecc1fea7c168dcc01e1cbf9e3cbf9e12bf9e0dbf9de8bf9dbebf109cbed04cbe9ab4be8ffcbe7a8cbe7a53bb6daabb6d5ab9156ab8958eb7e94ab7c922b7a8fab788d2b645aab645a4b6458eb64564b6451e ++
      wordBlock 24 10 0xe35feae2d26ee2d21ae071bce0719adf4e1cdf4e0edf4d74df4d66dc410f
theorem h3267_2 : d3267.checked b3267_2=true := by decide +kernel

def bad3267 : List Nat := (b3267_0 ++ (b3267_1 ++ b3267_2))
theorem ok3267 : d3267.checked bad3267=true :=
  (PointBits.Chart.checked_append _ h3267_0 (PointBits.Chart.checked_append _ h3267_1 h3267_2))

end Seven.GateBits.Sparsebeta1betaPlan224
