module

public import Draft.Core.OverlapProducts
public import Draft.Core.PentLimbWide0

@[expose] public section

/-! Coverage by the 21 hub products for both port layouts. -/

namespace Seven.PentagonUnion.Overlap

set_option maxRecDepth 16000

private theorem row0_0 : ∀ u, bothCovered 0 ThreeLimb.wide0 (chunkIndex 0 u) = true :=
  by decide +kernel

private theorem row0_1 : ∀ u, bothCovered 0 ThreeLimb.wide0 (chunkIndex 1 u) = true :=
  by decide +kernel

private theorem row0_2 : ∀ u, bothCovered 0 ThreeLimb.wide0 (chunkIndex 2 u) = true :=
  by decide +kernel

private theorem row0_3 : ∀ u, bothCovered 0 ThreeLimb.wide0 (chunkIndex 3 u) = true :=
  by decide +kernel

private theorem row0_4 : ∀ u, bothCovered 0 ThreeLimb.wide0 (chunkIndex 4 u) = true :=
  by decide +kernel

private theorem row0_5 : ∀ u, bothCovered 0 ThreeLimb.wide0 (chunkIndex 5 u) = true :=
  by decide +kernel

private theorem row0_6 : ∀ u, bothCovered 0 ThreeLimb.wide0 (chunkIndex 6 u) = true :=
  by decide +kernel

private theorem row0_7 : ∀ u, bothCovered 0 ThreeLimb.wide0 (chunkIndex 7 u) = true :=
  by decide +kernel

theorem covered0 : ∀ t : Fin 128, bothCovered 0 ThreeLimb.wide0 t = true :=
  coverChunks (fun t => bothCovered 0 ThreeLimb.wide0 t = true)
    row0_0 row0_1 row0_2 row0_3 row0_4 row0_5 row0_6 row0_7

private theorem row1_0 : ∀ u, bothCovered 1 ThreeLimb.wide1 (chunkIndex 0 u) = true :=
  by decide +kernel

private theorem row1_1 : ∀ u, bothCovered 1 ThreeLimb.wide1 (chunkIndex 1 u) = true :=
  by decide +kernel

private theorem row1_2 : ∀ u, bothCovered 1 ThreeLimb.wide1 (chunkIndex 2 u) = true :=
  by decide +kernel

private theorem row1_3 : ∀ u, bothCovered 1 ThreeLimb.wide1 (chunkIndex 3 u) = true :=
  by decide +kernel

private theorem row1_4 : ∀ u, bothCovered 1 ThreeLimb.wide1 (chunkIndex 4 u) = true :=
  by decide +kernel

private theorem row1_5 : ∀ u, bothCovered 1 ThreeLimb.wide1 (chunkIndex 5 u) = true :=
  by decide +kernel

private theorem row1_6 : ∀ u, bothCovered 1 ThreeLimb.wide1 (chunkIndex 6 u) = true :=
  by decide +kernel

private theorem row1_7 : ∀ u, bothCovered 1 ThreeLimb.wide1 (chunkIndex 7 u) = true :=
  by decide +kernel

theorem covered1 : ∀ t : Fin 128, bothCovered 1 ThreeLimb.wide1 t = true :=
  coverChunks (fun t => bothCovered 1 ThreeLimb.wide1 t = true)
    row1_0 row1_1 row1_2 row1_3 row1_4 row1_5 row1_6 row1_7

private theorem row2_0 : ∀ u, bothCovered 2 ThreeLimb.wide2 (chunkIndex 0 u) = true :=
  by decide +kernel

private theorem row2_1 : ∀ u, bothCovered 2 ThreeLimb.wide2 (chunkIndex 1 u) = true :=
  by decide +kernel

private theorem row2_2 : ∀ u, bothCovered 2 ThreeLimb.wide2 (chunkIndex 2 u) = true :=
  by decide +kernel

private theorem row2_3 : ∀ u, bothCovered 2 ThreeLimb.wide2 (chunkIndex 3 u) = true :=
  by decide +kernel

private theorem row2_4 : ∀ u, bothCovered 2 ThreeLimb.wide2 (chunkIndex 4 u) = true :=
  by decide +kernel

private theorem row2_5 : ∀ u, bothCovered 2 ThreeLimb.wide2 (chunkIndex 5 u) = true :=
  by decide +kernel

private theorem row2_6 : ∀ u, bothCovered 2 ThreeLimb.wide2 (chunkIndex 6 u) = true :=
  by decide +kernel

private theorem row2_7 : ∀ u, bothCovered 2 ThreeLimb.wide2 (chunkIndex 7 u) = true :=
  by decide +kernel

theorem covered2 : ∀ t : Fin 128, bothCovered 2 ThreeLimb.wide2 t = true :=
  coverChunks (fun t => bothCovered 2 ThreeLimb.wide2 t = true)
    row2_0 row2_1 row2_2 row2_3 row2_4 row2_5 row2_6 row2_7

private theorem row3_0 : ∀ u, bothCovered 3 ThreeLimb.wide3 (chunkIndex 0 u) = true :=
  by decide +kernel

private theorem row3_1 : ∀ u, bothCovered 3 ThreeLimb.wide3 (chunkIndex 1 u) = true :=
  by decide +kernel

private theorem row3_2 : ∀ u, bothCovered 3 ThreeLimb.wide3 (chunkIndex 2 u) = true :=
  by decide +kernel

private theorem row3_3 : ∀ u, bothCovered 3 ThreeLimb.wide3 (chunkIndex 3 u) = true :=
  by decide +kernel

private theorem row3_4 : ∀ u, bothCovered 3 ThreeLimb.wide3 (chunkIndex 4 u) = true :=
  by decide +kernel

private theorem row3_5 : ∀ u, bothCovered 3 ThreeLimb.wide3 (chunkIndex 5 u) = true :=
  by decide +kernel

private theorem row3_6 : ∀ u, bothCovered 3 ThreeLimb.wide3 (chunkIndex 6 u) = true :=
  by decide +kernel

private theorem row3_7 : ∀ u, bothCovered 3 ThreeLimb.wide3 (chunkIndex 7 u) = true :=
  by decide +kernel

theorem covered3 : ∀ t : Fin 128, bothCovered 3 ThreeLimb.wide3 t = true :=
  coverChunks (fun t => bothCovered 3 ThreeLimb.wide3 t = true)
    row3_0 row3_1 row3_2 row3_3 row3_4 row3_5 row3_6 row3_7

end Seven.PentagonUnion.Overlap
