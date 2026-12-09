module

public import Draft.Core.OverlapProducts
public import Draft.Core.PentLimbWide3

@[expose] public section

/-! Coverage by the 21 hub products for both port layouts. -/

namespace Seven.PentagonUnion.Overlap

set_option maxRecDepth 16000

private theorem row12_0 : ∀ u, bothCovered 12 ThreeLimb.wide12 (chunkIndex 0 u) = true :=
  by decide +kernel

private theorem row12_1 : ∀ u, bothCovered 12 ThreeLimb.wide12 (chunkIndex 1 u) = true :=
  by decide +kernel

private theorem row12_2 : ∀ u, bothCovered 12 ThreeLimb.wide12 (chunkIndex 2 u) = true :=
  by decide +kernel

private theorem row12_3 : ∀ u, bothCovered 12 ThreeLimb.wide12 (chunkIndex 3 u) = true :=
  by decide +kernel

private theorem row12_4 : ∀ u, bothCovered 12 ThreeLimb.wide12 (chunkIndex 4 u) = true :=
  by decide +kernel

private theorem row12_5 : ∀ u, bothCovered 12 ThreeLimb.wide12 (chunkIndex 5 u) = true :=
  by decide +kernel

private theorem row12_6 : ∀ u, bothCovered 12 ThreeLimb.wide12 (chunkIndex 6 u) = true :=
  by decide +kernel

private theorem row12_7 : ∀ u, bothCovered 12 ThreeLimb.wide12 (chunkIndex 7 u) = true :=
  by decide +kernel

theorem covered12 : ∀ t : Fin 128, bothCovered 12 ThreeLimb.wide12 t = true :=
  coverChunks (fun t => bothCovered 12 ThreeLimb.wide12 t = true)
    row12_0 row12_1 row12_2 row12_3 row12_4 row12_5 row12_6 row12_7

private theorem row13_0 : ∀ u, bothCovered 13 ThreeLimb.wide13 (chunkIndex 0 u) = true :=
  by decide +kernel

private theorem row13_1 : ∀ u, bothCovered 13 ThreeLimb.wide13 (chunkIndex 1 u) = true :=
  by decide +kernel

private theorem row13_2 : ∀ u, bothCovered 13 ThreeLimb.wide13 (chunkIndex 2 u) = true :=
  by decide +kernel

private theorem row13_3 : ∀ u, bothCovered 13 ThreeLimb.wide13 (chunkIndex 3 u) = true :=
  by decide +kernel

private theorem row13_4 : ∀ u, bothCovered 13 ThreeLimb.wide13 (chunkIndex 4 u) = true :=
  by decide +kernel

private theorem row13_5 : ∀ u, bothCovered 13 ThreeLimb.wide13 (chunkIndex 5 u) = true :=
  by decide +kernel

private theorem row13_6 : ∀ u, bothCovered 13 ThreeLimb.wide13 (chunkIndex 6 u) = true :=
  by decide +kernel

private theorem row13_7 : ∀ u, bothCovered 13 ThreeLimb.wide13 (chunkIndex 7 u) = true :=
  by decide +kernel

theorem covered13 : ∀ t : Fin 128, bothCovered 13 ThreeLimb.wide13 t = true :=
  coverChunks (fun t => bothCovered 13 ThreeLimb.wide13 t = true)
    row13_0 row13_1 row13_2 row13_3 row13_4 row13_5 row13_6 row13_7

private theorem row14_0 : ∀ u, bothCovered 14 ThreeLimb.wide14 (chunkIndex 0 u) = true :=
  by decide +kernel

private theorem row14_1 : ∀ u, bothCovered 14 ThreeLimb.wide14 (chunkIndex 1 u) = true :=
  by decide +kernel

private theorem row14_2 : ∀ u, bothCovered 14 ThreeLimb.wide14 (chunkIndex 2 u) = true :=
  by decide +kernel

private theorem row14_3 : ∀ u, bothCovered 14 ThreeLimb.wide14 (chunkIndex 3 u) = true :=
  by decide +kernel

private theorem row14_4 : ∀ u, bothCovered 14 ThreeLimb.wide14 (chunkIndex 4 u) = true :=
  by decide +kernel

private theorem row14_5 : ∀ u, bothCovered 14 ThreeLimb.wide14 (chunkIndex 5 u) = true :=
  by decide +kernel

private theorem row14_6 : ∀ u, bothCovered 14 ThreeLimb.wide14 (chunkIndex 6 u) = true :=
  by decide +kernel

private theorem row14_7 : ∀ u, bothCovered 14 ThreeLimb.wide14 (chunkIndex 7 u) = true :=
  by decide +kernel

theorem covered14 : ∀ t : Fin 128, bothCovered 14 ThreeLimb.wide14 t = true :=
  coverChunks (fun t => bothCovered 14 ThreeLimb.wide14 t = true)
    row14_0 row14_1 row14_2 row14_3 row14_4 row14_5 row14_6 row14_7

private theorem row15_0 : ∀ u, bothCovered 15 ThreeLimb.wide15 (chunkIndex 0 u) = true :=
  by decide +kernel

private theorem row15_1 : ∀ u, bothCovered 15 ThreeLimb.wide15 (chunkIndex 1 u) = true :=
  by decide +kernel

private theorem row15_2 : ∀ u, bothCovered 15 ThreeLimb.wide15 (chunkIndex 2 u) = true :=
  by decide +kernel

private theorem row15_3 : ∀ u, bothCovered 15 ThreeLimb.wide15 (chunkIndex 3 u) = true :=
  by decide +kernel

private theorem row15_4 : ∀ u, bothCovered 15 ThreeLimb.wide15 (chunkIndex 4 u) = true :=
  by decide +kernel

private theorem row15_5 : ∀ u, bothCovered 15 ThreeLimb.wide15 (chunkIndex 5 u) = true :=
  by decide +kernel

private theorem row15_6 : ∀ u, bothCovered 15 ThreeLimb.wide15 (chunkIndex 6 u) = true :=
  by decide +kernel

private theorem row15_7 : ∀ u, bothCovered 15 ThreeLimb.wide15 (chunkIndex 7 u) = true :=
  by decide +kernel

theorem covered15 : ∀ t : Fin 128, bothCovered 15 ThreeLimb.wide15 t = true :=
  coverChunks (fun t => bothCovered 15 ThreeLimb.wide15 t = true)
    row15_0 row15_1 row15_2 row15_3 row15_4 row15_5 row15_6 row15_7

end Seven.PentagonUnion.Overlap
