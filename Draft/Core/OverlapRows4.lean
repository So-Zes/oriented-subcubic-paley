module

public import Draft.Core.OverlapProducts
public import Draft.Core.PentLimbWide4

@[expose] public section

/-! Coverage by the 21 hub products for both port layouts. -/

namespace Seven.PentagonUnion.Overlap

set_option maxRecDepth 16000

private theorem row16_0 : ∀ u, bothCovered 16 ThreeLimb.wide16 (chunkIndex 0 u) = true :=
  by decide +kernel

private theorem row16_1 : ∀ u, bothCovered 16 ThreeLimb.wide16 (chunkIndex 1 u) = true :=
  by decide +kernel

private theorem row16_2 : ∀ u, bothCovered 16 ThreeLimb.wide16 (chunkIndex 2 u) = true :=
  by decide +kernel

private theorem row16_3 : ∀ u, bothCovered 16 ThreeLimb.wide16 (chunkIndex 3 u) = true :=
  by decide +kernel

private theorem row16_4 : ∀ u, bothCovered 16 ThreeLimb.wide16 (chunkIndex 4 u) = true :=
  by decide +kernel

private theorem row16_5 : ∀ u, bothCovered 16 ThreeLimb.wide16 (chunkIndex 5 u) = true :=
  by decide +kernel

private theorem row16_6 : ∀ u, bothCovered 16 ThreeLimb.wide16 (chunkIndex 6 u) = true :=
  by decide +kernel

private theorem row16_7 : ∀ u, bothCovered 16 ThreeLimb.wide16 (chunkIndex 7 u) = true :=
  by decide +kernel

theorem covered16 : ∀ t : Fin 128, bothCovered 16 ThreeLimb.wide16 t = true :=
  coverChunks (fun t => bothCovered 16 ThreeLimb.wide16 t = true)
    row16_0 row16_1 row16_2 row16_3 row16_4 row16_5 row16_6 row16_7

private theorem row17_0 : ∀ u, bothCovered 17 ThreeLimb.wide17 (chunkIndex 0 u) = true :=
  by decide +kernel

private theorem row17_1 : ∀ u, bothCovered 17 ThreeLimb.wide17 (chunkIndex 1 u) = true :=
  by decide +kernel

private theorem row17_2 : ∀ u, bothCovered 17 ThreeLimb.wide17 (chunkIndex 2 u) = true :=
  by decide +kernel

private theorem row17_3 : ∀ u, bothCovered 17 ThreeLimb.wide17 (chunkIndex 3 u) = true :=
  by decide +kernel

private theorem row17_4 : ∀ u, bothCovered 17 ThreeLimb.wide17 (chunkIndex 4 u) = true :=
  by decide +kernel

private theorem row17_5 : ∀ u, bothCovered 17 ThreeLimb.wide17 (chunkIndex 5 u) = true :=
  by decide +kernel

private theorem row17_6 : ∀ u, bothCovered 17 ThreeLimb.wide17 (chunkIndex 6 u) = true :=
  by decide +kernel

private theorem row17_7 : ∀ u, bothCovered 17 ThreeLimb.wide17 (chunkIndex 7 u) = true :=
  by decide +kernel

theorem covered17 : ∀ t : Fin 128, bothCovered 17 ThreeLimb.wide17 t = true :=
  coverChunks (fun t => bothCovered 17 ThreeLimb.wide17 t = true)
    row17_0 row17_1 row17_2 row17_3 row17_4 row17_5 row17_6 row17_7

private theorem row18_0 : ∀ u, bothCovered 18 ThreeLimb.wide18 (chunkIndex 0 u) = true :=
  by decide +kernel

private theorem row18_1 : ∀ u, bothCovered 18 ThreeLimb.wide18 (chunkIndex 1 u) = true :=
  by decide +kernel

private theorem row18_2 : ∀ u, bothCovered 18 ThreeLimb.wide18 (chunkIndex 2 u) = true :=
  by decide +kernel

private theorem row18_3 : ∀ u, bothCovered 18 ThreeLimb.wide18 (chunkIndex 3 u) = true :=
  by decide +kernel

private theorem row18_4 : ∀ u, bothCovered 18 ThreeLimb.wide18 (chunkIndex 4 u) = true :=
  by decide +kernel

private theorem row18_5 : ∀ u, bothCovered 18 ThreeLimb.wide18 (chunkIndex 5 u) = true :=
  by decide +kernel

private theorem row18_6 : ∀ u, bothCovered 18 ThreeLimb.wide18 (chunkIndex 6 u) = true :=
  by decide +kernel

private theorem row18_7 : ∀ u, bothCovered 18 ThreeLimb.wide18 (chunkIndex 7 u) = true :=
  by decide +kernel

theorem covered18 : ∀ t : Fin 128, bothCovered 18 ThreeLimb.wide18 t = true :=
  coverChunks (fun t => bothCovered 18 ThreeLimb.wide18 t = true)
    row18_0 row18_1 row18_2 row18_3 row18_4 row18_5 row18_6 row18_7

private theorem row19_0 : ∀ u, bothCovered 19 ThreeLimb.wide19 (chunkIndex 0 u) = true :=
  by decide +kernel

private theorem row19_1 : ∀ u, bothCovered 19 ThreeLimb.wide19 (chunkIndex 1 u) = true :=
  by decide +kernel

private theorem row19_2 : ∀ u, bothCovered 19 ThreeLimb.wide19 (chunkIndex 2 u) = true :=
  by decide +kernel

private theorem row19_3 : ∀ u, bothCovered 19 ThreeLimb.wide19 (chunkIndex 3 u) = true :=
  by decide +kernel

private theorem row19_4 : ∀ u, bothCovered 19 ThreeLimb.wide19 (chunkIndex 4 u) = true :=
  by decide +kernel

private theorem row19_5 : ∀ u, bothCovered 19 ThreeLimb.wide19 (chunkIndex 5 u) = true :=
  by decide +kernel

private theorem row19_6 : ∀ u, bothCovered 19 ThreeLimb.wide19 (chunkIndex 6 u) = true :=
  by decide +kernel

private theorem row19_7 : ∀ u, bothCovered 19 ThreeLimb.wide19 (chunkIndex 7 u) = true :=
  by decide +kernel

theorem covered19 : ∀ t : Fin 128, bothCovered 19 ThreeLimb.wide19 t = true :=
  coverChunks (fun t => bothCovered 19 ThreeLimb.wide19 t = true)
    row19_0 row19_1 row19_2 row19_3 row19_4 row19_5 row19_6 row19_7

end Seven.PentagonUnion.Overlap
