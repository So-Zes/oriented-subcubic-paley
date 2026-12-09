module

public import Draft.Core.OverlapProducts
public import Draft.Core.PentLimbWide28

@[expose] public section

/-! Coverage by the 21 hub products for both port layouts. -/

namespace Seven.PentagonUnion.Overlap

set_option maxRecDepth 16000

private theorem row112_0 : ∀ u, bothCovered 112 ThreeLimb.wide112 (chunkIndex 0 u) = true :=
  by decide +kernel

private theorem row112_1 : ∀ u, bothCovered 112 ThreeLimb.wide112 (chunkIndex 1 u) = true :=
  by decide +kernel

private theorem row112_2 : ∀ u, bothCovered 112 ThreeLimb.wide112 (chunkIndex 2 u) = true :=
  by decide +kernel

private theorem row112_3 : ∀ u, bothCovered 112 ThreeLimb.wide112 (chunkIndex 3 u) = true :=
  by decide +kernel

private theorem row112_4 : ∀ u, bothCovered 112 ThreeLimb.wide112 (chunkIndex 4 u) = true :=
  by decide +kernel

private theorem row112_5 : ∀ u, bothCovered 112 ThreeLimb.wide112 (chunkIndex 5 u) = true :=
  by decide +kernel

private theorem row112_6 : ∀ u, bothCovered 112 ThreeLimb.wide112 (chunkIndex 6 u) = true :=
  by decide +kernel

private theorem row112_7 : ∀ u, bothCovered 112 ThreeLimb.wide112 (chunkIndex 7 u) = true :=
  by decide +kernel

theorem covered112 : ∀ t : Fin 128, bothCovered 112 ThreeLimb.wide112 t = true :=
  coverChunks (fun t => bothCovered 112 ThreeLimb.wide112 t = true)
    row112_0 row112_1 row112_2 row112_3 row112_4 row112_5 row112_6 row112_7

private theorem row113_0 : ∀ u, bothCovered 113 ThreeLimb.wide113 (chunkIndex 0 u) = true :=
  by decide +kernel

private theorem row113_1 : ∀ u, bothCovered 113 ThreeLimb.wide113 (chunkIndex 1 u) = true :=
  by decide +kernel

private theorem row113_2 : ∀ u, bothCovered 113 ThreeLimb.wide113 (chunkIndex 2 u) = true :=
  by decide +kernel

private theorem row113_3 : ∀ u, bothCovered 113 ThreeLimb.wide113 (chunkIndex 3 u) = true :=
  by decide +kernel

private theorem row113_4 : ∀ u, bothCovered 113 ThreeLimb.wide113 (chunkIndex 4 u) = true :=
  by decide +kernel

private theorem row113_5 : ∀ u, bothCovered 113 ThreeLimb.wide113 (chunkIndex 5 u) = true :=
  by decide +kernel

private theorem row113_6 : ∀ u, bothCovered 113 ThreeLimb.wide113 (chunkIndex 6 u) = true :=
  by decide +kernel

private theorem row113_7 : ∀ u, bothCovered 113 ThreeLimb.wide113 (chunkIndex 7 u) = true :=
  by decide +kernel

theorem covered113 : ∀ t : Fin 128, bothCovered 113 ThreeLimb.wide113 t = true :=
  coverChunks (fun t => bothCovered 113 ThreeLimb.wide113 t = true)
    row113_0 row113_1 row113_2 row113_3 row113_4 row113_5 row113_6 row113_7

private theorem row114_0 : ∀ u, bothCovered 114 ThreeLimb.wide114 (chunkIndex 0 u) = true :=
  by decide +kernel

private theorem row114_1 : ∀ u, bothCovered 114 ThreeLimb.wide114 (chunkIndex 1 u) = true :=
  by decide +kernel

private theorem row114_2 : ∀ u, bothCovered 114 ThreeLimb.wide114 (chunkIndex 2 u) = true :=
  by decide +kernel

private theorem row114_3 : ∀ u, bothCovered 114 ThreeLimb.wide114 (chunkIndex 3 u) = true :=
  by decide +kernel

private theorem row114_4 : ∀ u, bothCovered 114 ThreeLimb.wide114 (chunkIndex 4 u) = true :=
  by decide +kernel

private theorem row114_5 : ∀ u, bothCovered 114 ThreeLimb.wide114 (chunkIndex 5 u) = true :=
  by decide +kernel

private theorem row114_6 : ∀ u, bothCovered 114 ThreeLimb.wide114 (chunkIndex 6 u) = true :=
  by decide +kernel

private theorem row114_7 : ∀ u, bothCovered 114 ThreeLimb.wide114 (chunkIndex 7 u) = true :=
  by decide +kernel

theorem covered114 : ∀ t : Fin 128, bothCovered 114 ThreeLimb.wide114 t = true :=
  coverChunks (fun t => bothCovered 114 ThreeLimb.wide114 t = true)
    row114_0 row114_1 row114_2 row114_3 row114_4 row114_5 row114_6 row114_7

private theorem row115_0 : ∀ u, bothCovered 115 ThreeLimb.wide115 (chunkIndex 0 u) = true :=
  by decide +kernel

private theorem row115_1 : ∀ u, bothCovered 115 ThreeLimb.wide115 (chunkIndex 1 u) = true :=
  by decide +kernel

private theorem row115_2 : ∀ u, bothCovered 115 ThreeLimb.wide115 (chunkIndex 2 u) = true :=
  by decide +kernel

private theorem row115_3 : ∀ u, bothCovered 115 ThreeLimb.wide115 (chunkIndex 3 u) = true :=
  by decide +kernel

private theorem row115_4 : ∀ u, bothCovered 115 ThreeLimb.wide115 (chunkIndex 4 u) = true :=
  by decide +kernel

private theorem row115_5 : ∀ u, bothCovered 115 ThreeLimb.wide115 (chunkIndex 5 u) = true :=
  by decide +kernel

private theorem row115_6 : ∀ u, bothCovered 115 ThreeLimb.wide115 (chunkIndex 6 u) = true :=
  by decide +kernel

private theorem row115_7 : ∀ u, bothCovered 115 ThreeLimb.wide115 (chunkIndex 7 u) = true :=
  by decide +kernel

theorem covered115 : ∀ t : Fin 128, bothCovered 115 ThreeLimb.wide115 t = true :=
  coverChunks (fun t => bothCovered 115 ThreeLimb.wide115 t = true)
    row115_0 row115_1 row115_2 row115_3 row115_4 row115_5 row115_6 row115_7

end Seven.PentagonUnion.Overlap
