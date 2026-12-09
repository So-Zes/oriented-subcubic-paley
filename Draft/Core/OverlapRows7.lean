module

public import Draft.Core.OverlapProducts
public import Draft.Core.PentLimbWide7

@[expose] public section

/-! Coverage by the 21 hub products for both port layouts. -/

namespace Seven.PentagonUnion.Overlap

set_option maxRecDepth 16000

private theorem row28_0 : ∀ u, bothCovered 28 ThreeLimb.wide28 (chunkIndex 0 u) = true :=
  by decide +kernel

private theorem row28_1 : ∀ u, bothCovered 28 ThreeLimb.wide28 (chunkIndex 1 u) = true :=
  by decide +kernel

private theorem row28_2 : ∀ u, bothCovered 28 ThreeLimb.wide28 (chunkIndex 2 u) = true :=
  by decide +kernel

private theorem row28_3 : ∀ u, bothCovered 28 ThreeLimb.wide28 (chunkIndex 3 u) = true :=
  by decide +kernel

private theorem row28_4 : ∀ u, bothCovered 28 ThreeLimb.wide28 (chunkIndex 4 u) = true :=
  by decide +kernel

private theorem row28_5 : ∀ u, bothCovered 28 ThreeLimb.wide28 (chunkIndex 5 u) = true :=
  by decide +kernel

private theorem row28_6 : ∀ u, bothCovered 28 ThreeLimb.wide28 (chunkIndex 6 u) = true :=
  by decide +kernel

private theorem row28_7 : ∀ u, bothCovered 28 ThreeLimb.wide28 (chunkIndex 7 u) = true :=
  by decide +kernel

theorem covered28 : ∀ t : Fin 128, bothCovered 28 ThreeLimb.wide28 t = true :=
  coverChunks (fun t => bothCovered 28 ThreeLimb.wide28 t = true)
    row28_0 row28_1 row28_2 row28_3 row28_4 row28_5 row28_6 row28_7

private theorem row29_0 : ∀ u, bothCovered 29 ThreeLimb.wide29 (chunkIndex 0 u) = true :=
  by decide +kernel

private theorem row29_1 : ∀ u, bothCovered 29 ThreeLimb.wide29 (chunkIndex 1 u) = true :=
  by decide +kernel

private theorem row29_2 : ∀ u, bothCovered 29 ThreeLimb.wide29 (chunkIndex 2 u) = true :=
  by decide +kernel

private theorem row29_3 : ∀ u, bothCovered 29 ThreeLimb.wide29 (chunkIndex 3 u) = true :=
  by decide +kernel

private theorem row29_4 : ∀ u, bothCovered 29 ThreeLimb.wide29 (chunkIndex 4 u) = true :=
  by decide +kernel

private theorem row29_5 : ∀ u, bothCovered 29 ThreeLimb.wide29 (chunkIndex 5 u) = true :=
  by decide +kernel

private theorem row29_6 : ∀ u, bothCovered 29 ThreeLimb.wide29 (chunkIndex 6 u) = true :=
  by decide +kernel

private theorem row29_7 : ∀ u, bothCovered 29 ThreeLimb.wide29 (chunkIndex 7 u) = true :=
  by decide +kernel

theorem covered29 : ∀ t : Fin 128, bothCovered 29 ThreeLimb.wide29 t = true :=
  coverChunks (fun t => bothCovered 29 ThreeLimb.wide29 t = true)
    row29_0 row29_1 row29_2 row29_3 row29_4 row29_5 row29_6 row29_7

private theorem row30_0 : ∀ u, bothCovered 30 ThreeLimb.wide30 (chunkIndex 0 u) = true :=
  by decide +kernel

private theorem row30_1 : ∀ u, bothCovered 30 ThreeLimb.wide30 (chunkIndex 1 u) = true :=
  by decide +kernel

private theorem row30_2 : ∀ u, bothCovered 30 ThreeLimb.wide30 (chunkIndex 2 u) = true :=
  by decide +kernel

private theorem row30_3 : ∀ u, bothCovered 30 ThreeLimb.wide30 (chunkIndex 3 u) = true :=
  by decide +kernel

private theorem row30_4 : ∀ u, bothCovered 30 ThreeLimb.wide30 (chunkIndex 4 u) = true :=
  by decide +kernel

private theorem row30_5 : ∀ u, bothCovered 30 ThreeLimb.wide30 (chunkIndex 5 u) = true :=
  by decide +kernel

private theorem row30_6 : ∀ u, bothCovered 30 ThreeLimb.wide30 (chunkIndex 6 u) = true :=
  by decide +kernel

private theorem row30_7 : ∀ u, bothCovered 30 ThreeLimb.wide30 (chunkIndex 7 u) = true :=
  by decide +kernel

theorem covered30 : ∀ t : Fin 128, bothCovered 30 ThreeLimb.wide30 t = true :=
  coverChunks (fun t => bothCovered 30 ThreeLimb.wide30 t = true)
    row30_0 row30_1 row30_2 row30_3 row30_4 row30_5 row30_6 row30_7

private theorem row31_0 : ∀ u, bothCovered 31 ThreeLimb.wide31 (chunkIndex 0 u) = true :=
  by decide +kernel

private theorem row31_1 : ∀ u, bothCovered 31 ThreeLimb.wide31 (chunkIndex 1 u) = true :=
  by decide +kernel

private theorem row31_2 : ∀ u, bothCovered 31 ThreeLimb.wide31 (chunkIndex 2 u) = true :=
  by decide +kernel

private theorem row31_3 : ∀ u, bothCovered 31 ThreeLimb.wide31 (chunkIndex 3 u) = true :=
  by decide +kernel

private theorem row31_4 : ∀ u, bothCovered 31 ThreeLimb.wide31 (chunkIndex 4 u) = true :=
  by decide +kernel

private theorem row31_5 : ∀ u, bothCovered 31 ThreeLimb.wide31 (chunkIndex 5 u) = true :=
  by decide +kernel

private theorem row31_6 : ∀ u, bothCovered 31 ThreeLimb.wide31 (chunkIndex 6 u) = true :=
  by decide +kernel

private theorem row31_7 : ∀ u, bothCovered 31 ThreeLimb.wide31 (chunkIndex 7 u) = true :=
  by decide +kernel

theorem covered31 : ∀ t : Fin 128, bothCovered 31 ThreeLimb.wide31 t = true :=
  coverChunks (fun t => bothCovered 31 ThreeLimb.wide31 t = true)
    row31_0 row31_1 row31_2 row31_3 row31_4 row31_5 row31_6 row31_7

end Seven.PentagonUnion.Overlap
