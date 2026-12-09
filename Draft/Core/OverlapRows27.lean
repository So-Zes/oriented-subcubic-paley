module

public import Draft.Core.OverlapProducts
public import Draft.Core.PentLimbWide27

@[expose] public section

/-! Coverage by the 21 hub products for both port layouts. -/

namespace Seven.PentagonUnion.Overlap

set_option maxRecDepth 16000

private theorem row108_0 : ∀ u, bothCovered 108 ThreeLimb.wide108 (chunkIndex 0 u) = true :=
  by decide +kernel

private theorem row108_1 : ∀ u, bothCovered 108 ThreeLimb.wide108 (chunkIndex 1 u) = true :=
  by decide +kernel

private theorem row108_2 : ∀ u, bothCovered 108 ThreeLimb.wide108 (chunkIndex 2 u) = true :=
  by decide +kernel

private theorem row108_3 : ∀ u, bothCovered 108 ThreeLimb.wide108 (chunkIndex 3 u) = true :=
  by decide +kernel

private theorem row108_4 : ∀ u, bothCovered 108 ThreeLimb.wide108 (chunkIndex 4 u) = true :=
  by decide +kernel

private theorem row108_5 : ∀ u, bothCovered 108 ThreeLimb.wide108 (chunkIndex 5 u) = true :=
  by decide +kernel

private theorem row108_6 : ∀ u, bothCovered 108 ThreeLimb.wide108 (chunkIndex 6 u) = true :=
  by decide +kernel

private theorem row108_7 : ∀ u, bothCovered 108 ThreeLimb.wide108 (chunkIndex 7 u) = true :=
  by decide +kernel

theorem covered108 : ∀ t : Fin 128, bothCovered 108 ThreeLimb.wide108 t = true :=
  coverChunks (fun t => bothCovered 108 ThreeLimb.wide108 t = true)
    row108_0 row108_1 row108_2 row108_3 row108_4 row108_5 row108_6 row108_7

private theorem row109_0 : ∀ u, bothCovered 109 ThreeLimb.wide109 (chunkIndex 0 u) = true :=
  by decide +kernel

private theorem row109_1 : ∀ u, bothCovered 109 ThreeLimb.wide109 (chunkIndex 1 u) = true :=
  by decide +kernel

private theorem row109_2 : ∀ u, bothCovered 109 ThreeLimb.wide109 (chunkIndex 2 u) = true :=
  by decide +kernel

private theorem row109_3 : ∀ u, bothCovered 109 ThreeLimb.wide109 (chunkIndex 3 u) = true :=
  by decide +kernel

private theorem row109_4 : ∀ u, bothCovered 109 ThreeLimb.wide109 (chunkIndex 4 u) = true :=
  by decide +kernel

private theorem row109_5 : ∀ u, bothCovered 109 ThreeLimb.wide109 (chunkIndex 5 u) = true :=
  by decide +kernel

private theorem row109_6 : ∀ u, bothCovered 109 ThreeLimb.wide109 (chunkIndex 6 u) = true :=
  by decide +kernel

private theorem row109_7 : ∀ u, bothCovered 109 ThreeLimb.wide109 (chunkIndex 7 u) = true :=
  by decide +kernel

theorem covered109 : ∀ t : Fin 128, bothCovered 109 ThreeLimb.wide109 t = true :=
  coverChunks (fun t => bothCovered 109 ThreeLimb.wide109 t = true)
    row109_0 row109_1 row109_2 row109_3 row109_4 row109_5 row109_6 row109_7

private theorem row110_0 : ∀ u, bothCovered 110 ThreeLimb.wide110 (chunkIndex 0 u) = true :=
  by decide +kernel

private theorem row110_1 : ∀ u, bothCovered 110 ThreeLimb.wide110 (chunkIndex 1 u) = true :=
  by decide +kernel

private theorem row110_2 : ∀ u, bothCovered 110 ThreeLimb.wide110 (chunkIndex 2 u) = true :=
  by decide +kernel

private theorem row110_3 : ∀ u, bothCovered 110 ThreeLimb.wide110 (chunkIndex 3 u) = true :=
  by decide +kernel

private theorem row110_4 : ∀ u, bothCovered 110 ThreeLimb.wide110 (chunkIndex 4 u) = true :=
  by decide +kernel

private theorem row110_5 : ∀ u, bothCovered 110 ThreeLimb.wide110 (chunkIndex 5 u) = true :=
  by decide +kernel

private theorem row110_6 : ∀ u, bothCovered 110 ThreeLimb.wide110 (chunkIndex 6 u) = true :=
  by decide +kernel

private theorem row110_7 : ∀ u, bothCovered 110 ThreeLimb.wide110 (chunkIndex 7 u) = true :=
  by decide +kernel

theorem covered110 : ∀ t : Fin 128, bothCovered 110 ThreeLimb.wide110 t = true :=
  coverChunks (fun t => bothCovered 110 ThreeLimb.wide110 t = true)
    row110_0 row110_1 row110_2 row110_3 row110_4 row110_5 row110_6 row110_7

private theorem row111_0 : ∀ u, bothCovered 111 ThreeLimb.wide111 (chunkIndex 0 u) = true :=
  by decide +kernel

private theorem row111_1 : ∀ u, bothCovered 111 ThreeLimb.wide111 (chunkIndex 1 u) = true :=
  by decide +kernel

private theorem row111_2 : ∀ u, bothCovered 111 ThreeLimb.wide111 (chunkIndex 2 u) = true :=
  by decide +kernel

private theorem row111_3 : ∀ u, bothCovered 111 ThreeLimb.wide111 (chunkIndex 3 u) = true :=
  by decide +kernel

private theorem row111_4 : ∀ u, bothCovered 111 ThreeLimb.wide111 (chunkIndex 4 u) = true :=
  by decide +kernel

private theorem row111_5 : ∀ u, bothCovered 111 ThreeLimb.wide111 (chunkIndex 5 u) = true :=
  by decide +kernel

private theorem row111_6 : ∀ u, bothCovered 111 ThreeLimb.wide111 (chunkIndex 6 u) = true :=
  by decide +kernel

private theorem row111_7 : ∀ u, bothCovered 111 ThreeLimb.wide111 (chunkIndex 7 u) = true :=
  by decide +kernel

theorem covered111 : ∀ t : Fin 128, bothCovered 111 ThreeLimb.wide111 t = true :=
  coverChunks (fun t => bothCovered 111 ThreeLimb.wide111 t = true)
    row111_0 row111_1 row111_2 row111_3 row111_4 row111_5 row111_6 row111_7

end Seven.PentagonUnion.Overlap
