module

public import Draft.Core.OverlapProducts
public import Draft.Core.PentLimbWide26

@[expose] public section

/-! Coverage by the 21 hub products for both port layouts. -/

namespace Seven.PentagonUnion.Overlap

set_option maxRecDepth 16000

private theorem row104_0 : ∀ u, bothCovered 104 ThreeLimb.wide104 (chunkIndex 0 u) = true :=
  by decide +kernel

private theorem row104_1 : ∀ u, bothCovered 104 ThreeLimb.wide104 (chunkIndex 1 u) = true :=
  by decide +kernel

private theorem row104_2 : ∀ u, bothCovered 104 ThreeLimb.wide104 (chunkIndex 2 u) = true :=
  by decide +kernel

private theorem row104_3 : ∀ u, bothCovered 104 ThreeLimb.wide104 (chunkIndex 3 u) = true :=
  by decide +kernel

private theorem row104_4 : ∀ u, bothCovered 104 ThreeLimb.wide104 (chunkIndex 4 u) = true :=
  by decide +kernel

private theorem row104_5 : ∀ u, bothCovered 104 ThreeLimb.wide104 (chunkIndex 5 u) = true :=
  by decide +kernel

private theorem row104_6 : ∀ u, bothCovered 104 ThreeLimb.wide104 (chunkIndex 6 u) = true :=
  by decide +kernel

private theorem row104_7 : ∀ u, bothCovered 104 ThreeLimb.wide104 (chunkIndex 7 u) = true :=
  by decide +kernel

theorem covered104 : ∀ t : Fin 128, bothCovered 104 ThreeLimb.wide104 t = true :=
  coverChunks (fun t => bothCovered 104 ThreeLimb.wide104 t = true)
    row104_0 row104_1 row104_2 row104_3 row104_4 row104_5 row104_6 row104_7

private theorem row105_0 : ∀ u, bothCovered 105 ThreeLimb.wide105 (chunkIndex 0 u) = true :=
  by decide +kernel

private theorem row105_1 : ∀ u, bothCovered 105 ThreeLimb.wide105 (chunkIndex 1 u) = true :=
  by decide +kernel

private theorem row105_2 : ∀ u, bothCovered 105 ThreeLimb.wide105 (chunkIndex 2 u) = true :=
  by decide +kernel

private theorem row105_3 : ∀ u, bothCovered 105 ThreeLimb.wide105 (chunkIndex 3 u) = true :=
  by decide +kernel

private theorem row105_4 : ∀ u, bothCovered 105 ThreeLimb.wide105 (chunkIndex 4 u) = true :=
  by decide +kernel

private theorem row105_5 : ∀ u, bothCovered 105 ThreeLimb.wide105 (chunkIndex 5 u) = true :=
  by decide +kernel

private theorem row105_6 : ∀ u, bothCovered 105 ThreeLimb.wide105 (chunkIndex 6 u) = true :=
  by decide +kernel

private theorem row105_7 : ∀ u, bothCovered 105 ThreeLimb.wide105 (chunkIndex 7 u) = true :=
  by decide +kernel

theorem covered105 : ∀ t : Fin 128, bothCovered 105 ThreeLimb.wide105 t = true :=
  coverChunks (fun t => bothCovered 105 ThreeLimb.wide105 t = true)
    row105_0 row105_1 row105_2 row105_3 row105_4 row105_5 row105_6 row105_7

private theorem row106_0 : ∀ u, bothCovered 106 ThreeLimb.wide106 (chunkIndex 0 u) = true :=
  by decide +kernel

private theorem row106_1 : ∀ u, bothCovered 106 ThreeLimb.wide106 (chunkIndex 1 u) = true :=
  by decide +kernel

private theorem row106_2 : ∀ u, bothCovered 106 ThreeLimb.wide106 (chunkIndex 2 u) = true :=
  by decide +kernel

private theorem row106_3 : ∀ u, bothCovered 106 ThreeLimb.wide106 (chunkIndex 3 u) = true :=
  by decide +kernel

private theorem row106_4 : ∀ u, bothCovered 106 ThreeLimb.wide106 (chunkIndex 4 u) = true :=
  by decide +kernel

private theorem row106_5 : ∀ u, bothCovered 106 ThreeLimb.wide106 (chunkIndex 5 u) = true :=
  by decide +kernel

private theorem row106_6 : ∀ u, bothCovered 106 ThreeLimb.wide106 (chunkIndex 6 u) = true :=
  by decide +kernel

private theorem row106_7 : ∀ u, bothCovered 106 ThreeLimb.wide106 (chunkIndex 7 u) = true :=
  by decide +kernel

theorem covered106 : ∀ t : Fin 128, bothCovered 106 ThreeLimb.wide106 t = true :=
  coverChunks (fun t => bothCovered 106 ThreeLimb.wide106 t = true)
    row106_0 row106_1 row106_2 row106_3 row106_4 row106_5 row106_6 row106_7

private theorem row107_0 : ∀ u, bothCovered 107 ThreeLimb.wide107 (chunkIndex 0 u) = true :=
  by decide +kernel

private theorem row107_1 : ∀ u, bothCovered 107 ThreeLimb.wide107 (chunkIndex 1 u) = true :=
  by decide +kernel

private theorem row107_2 : ∀ u, bothCovered 107 ThreeLimb.wide107 (chunkIndex 2 u) = true :=
  by decide +kernel

private theorem row107_3 : ∀ u, bothCovered 107 ThreeLimb.wide107 (chunkIndex 3 u) = true :=
  by decide +kernel

private theorem row107_4 : ∀ u, bothCovered 107 ThreeLimb.wide107 (chunkIndex 4 u) = true :=
  by decide +kernel

private theorem row107_5 : ∀ u, bothCovered 107 ThreeLimb.wide107 (chunkIndex 5 u) = true :=
  by decide +kernel

private theorem row107_6 : ∀ u, bothCovered 107 ThreeLimb.wide107 (chunkIndex 6 u) = true :=
  by decide +kernel

private theorem row107_7 : ∀ u, bothCovered 107 ThreeLimb.wide107 (chunkIndex 7 u) = true :=
  by decide +kernel

theorem covered107 : ∀ t : Fin 128, bothCovered 107 ThreeLimb.wide107 t = true :=
  coverChunks (fun t => bothCovered 107 ThreeLimb.wide107 t = true)
    row107_0 row107_1 row107_2 row107_3 row107_4 row107_5 row107_6 row107_7

end Seven.PentagonUnion.Overlap
