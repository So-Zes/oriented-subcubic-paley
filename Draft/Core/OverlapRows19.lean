module

public import Draft.Core.OverlapProducts
public import Draft.Core.PentLimbWide19

@[expose] public section

/-! Coverage by the 21 hub products for both port layouts. -/

namespace Seven.PentagonUnion.Overlap

set_option maxRecDepth 16000

private theorem row76_0 : ∀ u, bothCovered 76 ThreeLimb.wide76 (chunkIndex 0 u) = true :=
  by decide +kernel

private theorem row76_1 : ∀ u, bothCovered 76 ThreeLimb.wide76 (chunkIndex 1 u) = true :=
  by decide +kernel

private theorem row76_2 : ∀ u, bothCovered 76 ThreeLimb.wide76 (chunkIndex 2 u) = true :=
  by decide +kernel

private theorem row76_3 : ∀ u, bothCovered 76 ThreeLimb.wide76 (chunkIndex 3 u) = true :=
  by decide +kernel

private theorem row76_4 : ∀ u, bothCovered 76 ThreeLimb.wide76 (chunkIndex 4 u) = true :=
  by decide +kernel

private theorem row76_5 : ∀ u, bothCovered 76 ThreeLimb.wide76 (chunkIndex 5 u) = true :=
  by decide +kernel

private theorem row76_6 : ∀ u, bothCovered 76 ThreeLimb.wide76 (chunkIndex 6 u) = true :=
  by decide +kernel

private theorem row76_7 : ∀ u, bothCovered 76 ThreeLimb.wide76 (chunkIndex 7 u) = true :=
  by decide +kernel

theorem covered76 : ∀ t : Fin 128, bothCovered 76 ThreeLimb.wide76 t = true :=
  coverChunks (fun t => bothCovered 76 ThreeLimb.wide76 t = true)
    row76_0 row76_1 row76_2 row76_3 row76_4 row76_5 row76_6 row76_7

private theorem row77_0 : ∀ u, bothCovered 77 ThreeLimb.wide77 (chunkIndex 0 u) = true :=
  by decide +kernel

private theorem row77_1 : ∀ u, bothCovered 77 ThreeLimb.wide77 (chunkIndex 1 u) = true :=
  by decide +kernel

private theorem row77_2 : ∀ u, bothCovered 77 ThreeLimb.wide77 (chunkIndex 2 u) = true :=
  by decide +kernel

private theorem row77_3 : ∀ u, bothCovered 77 ThreeLimb.wide77 (chunkIndex 3 u) = true :=
  by decide +kernel

private theorem row77_4 : ∀ u, bothCovered 77 ThreeLimb.wide77 (chunkIndex 4 u) = true :=
  by decide +kernel

private theorem row77_5 : ∀ u, bothCovered 77 ThreeLimb.wide77 (chunkIndex 5 u) = true :=
  by decide +kernel

private theorem row77_6 : ∀ u, bothCovered 77 ThreeLimb.wide77 (chunkIndex 6 u) = true :=
  by decide +kernel

private theorem row77_7 : ∀ u, bothCovered 77 ThreeLimb.wide77 (chunkIndex 7 u) = true :=
  by decide +kernel

theorem covered77 : ∀ t : Fin 128, bothCovered 77 ThreeLimb.wide77 t = true :=
  coverChunks (fun t => bothCovered 77 ThreeLimb.wide77 t = true)
    row77_0 row77_1 row77_2 row77_3 row77_4 row77_5 row77_6 row77_7

private theorem row78_0 : ∀ u, bothCovered 78 ThreeLimb.wide78 (chunkIndex 0 u) = true :=
  by decide +kernel

private theorem row78_1 : ∀ u, bothCovered 78 ThreeLimb.wide78 (chunkIndex 1 u) = true :=
  by decide +kernel

private theorem row78_2 : ∀ u, bothCovered 78 ThreeLimb.wide78 (chunkIndex 2 u) = true :=
  by decide +kernel

private theorem row78_3 : ∀ u, bothCovered 78 ThreeLimb.wide78 (chunkIndex 3 u) = true :=
  by decide +kernel

private theorem row78_4 : ∀ u, bothCovered 78 ThreeLimb.wide78 (chunkIndex 4 u) = true :=
  by decide +kernel

private theorem row78_5 : ∀ u, bothCovered 78 ThreeLimb.wide78 (chunkIndex 5 u) = true :=
  by decide +kernel

private theorem row78_6 : ∀ u, bothCovered 78 ThreeLimb.wide78 (chunkIndex 6 u) = true :=
  by decide +kernel

private theorem row78_7 : ∀ u, bothCovered 78 ThreeLimb.wide78 (chunkIndex 7 u) = true :=
  by decide +kernel

theorem covered78 : ∀ t : Fin 128, bothCovered 78 ThreeLimb.wide78 t = true :=
  coverChunks (fun t => bothCovered 78 ThreeLimb.wide78 t = true)
    row78_0 row78_1 row78_2 row78_3 row78_4 row78_5 row78_6 row78_7

private theorem row79_0 : ∀ u, bothCovered 79 ThreeLimb.wide79 (chunkIndex 0 u) = true :=
  by decide +kernel

private theorem row79_1 : ∀ u, bothCovered 79 ThreeLimb.wide79 (chunkIndex 1 u) = true :=
  by decide +kernel

private theorem row79_2 : ∀ u, bothCovered 79 ThreeLimb.wide79 (chunkIndex 2 u) = true :=
  by decide +kernel

private theorem row79_3 : ∀ u, bothCovered 79 ThreeLimb.wide79 (chunkIndex 3 u) = true :=
  by decide +kernel

private theorem row79_4 : ∀ u, bothCovered 79 ThreeLimb.wide79 (chunkIndex 4 u) = true :=
  by decide +kernel

private theorem row79_5 : ∀ u, bothCovered 79 ThreeLimb.wide79 (chunkIndex 5 u) = true :=
  by decide +kernel

private theorem row79_6 : ∀ u, bothCovered 79 ThreeLimb.wide79 (chunkIndex 6 u) = true :=
  by decide +kernel

private theorem row79_7 : ∀ u, bothCovered 79 ThreeLimb.wide79 (chunkIndex 7 u) = true :=
  by decide +kernel

theorem covered79 : ∀ t : Fin 128, bothCovered 79 ThreeLimb.wide79 t = true :=
  coverChunks (fun t => bothCovered 79 ThreeLimb.wide79 t = true)
    row79_0 row79_1 row79_2 row79_3 row79_4 row79_5 row79_6 row79_7

end Seven.PentagonUnion.Overlap
