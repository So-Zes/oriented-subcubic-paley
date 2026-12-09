module

public import Draft.Core.OverlapProducts
public import Draft.Core.PentLimbWide18

@[expose] public section

/-! Coverage by the 21 hub products for both port layouts. -/

namespace Seven.PentagonUnion.Overlap

set_option maxRecDepth 16000

private theorem row72_0 : ∀ u, bothCovered 72 ThreeLimb.wide72 (chunkIndex 0 u) = true :=
  by decide +kernel

private theorem row72_1 : ∀ u, bothCovered 72 ThreeLimb.wide72 (chunkIndex 1 u) = true :=
  by decide +kernel

private theorem row72_2 : ∀ u, bothCovered 72 ThreeLimb.wide72 (chunkIndex 2 u) = true :=
  by decide +kernel

private theorem row72_3 : ∀ u, bothCovered 72 ThreeLimb.wide72 (chunkIndex 3 u) = true :=
  by decide +kernel

private theorem row72_4 : ∀ u, bothCovered 72 ThreeLimb.wide72 (chunkIndex 4 u) = true :=
  by decide +kernel

private theorem row72_5 : ∀ u, bothCovered 72 ThreeLimb.wide72 (chunkIndex 5 u) = true :=
  by decide +kernel

private theorem row72_6 : ∀ u, bothCovered 72 ThreeLimb.wide72 (chunkIndex 6 u) = true :=
  by decide +kernel

private theorem row72_7 : ∀ u, bothCovered 72 ThreeLimb.wide72 (chunkIndex 7 u) = true :=
  by decide +kernel

theorem covered72 : ∀ t : Fin 128, bothCovered 72 ThreeLimb.wide72 t = true :=
  coverChunks (fun t => bothCovered 72 ThreeLimb.wide72 t = true)
    row72_0 row72_1 row72_2 row72_3 row72_4 row72_5 row72_6 row72_7

private theorem row73_0 : ∀ u, bothCovered 73 ThreeLimb.wide73 (chunkIndex 0 u) = true :=
  by decide +kernel

private theorem row73_1 : ∀ u, bothCovered 73 ThreeLimb.wide73 (chunkIndex 1 u) = true :=
  by decide +kernel

private theorem row73_2 : ∀ u, bothCovered 73 ThreeLimb.wide73 (chunkIndex 2 u) = true :=
  by decide +kernel

private theorem row73_3 : ∀ u, bothCovered 73 ThreeLimb.wide73 (chunkIndex 3 u) = true :=
  by decide +kernel

private theorem row73_4 : ∀ u, bothCovered 73 ThreeLimb.wide73 (chunkIndex 4 u) = true :=
  by decide +kernel

private theorem row73_5 : ∀ u, bothCovered 73 ThreeLimb.wide73 (chunkIndex 5 u) = true :=
  by decide +kernel

private theorem row73_6 : ∀ u, bothCovered 73 ThreeLimb.wide73 (chunkIndex 6 u) = true :=
  by decide +kernel

private theorem row73_7 : ∀ u, bothCovered 73 ThreeLimb.wide73 (chunkIndex 7 u) = true :=
  by decide +kernel

theorem covered73 : ∀ t : Fin 128, bothCovered 73 ThreeLimb.wide73 t = true :=
  coverChunks (fun t => bothCovered 73 ThreeLimb.wide73 t = true)
    row73_0 row73_1 row73_2 row73_3 row73_4 row73_5 row73_6 row73_7

private theorem row74_0 : ∀ u, bothCovered 74 ThreeLimb.wide74 (chunkIndex 0 u) = true :=
  by decide +kernel

private theorem row74_1 : ∀ u, bothCovered 74 ThreeLimb.wide74 (chunkIndex 1 u) = true :=
  by decide +kernel

private theorem row74_2 : ∀ u, bothCovered 74 ThreeLimb.wide74 (chunkIndex 2 u) = true :=
  by decide +kernel

private theorem row74_3 : ∀ u, bothCovered 74 ThreeLimb.wide74 (chunkIndex 3 u) = true :=
  by decide +kernel

private theorem row74_4 : ∀ u, bothCovered 74 ThreeLimb.wide74 (chunkIndex 4 u) = true :=
  by decide +kernel

private theorem row74_5 : ∀ u, bothCovered 74 ThreeLimb.wide74 (chunkIndex 5 u) = true :=
  by decide +kernel

private theorem row74_6 : ∀ u, bothCovered 74 ThreeLimb.wide74 (chunkIndex 6 u) = true :=
  by decide +kernel

private theorem row74_7 : ∀ u, bothCovered 74 ThreeLimb.wide74 (chunkIndex 7 u) = true :=
  by decide +kernel

theorem covered74 : ∀ t : Fin 128, bothCovered 74 ThreeLimb.wide74 t = true :=
  coverChunks (fun t => bothCovered 74 ThreeLimb.wide74 t = true)
    row74_0 row74_1 row74_2 row74_3 row74_4 row74_5 row74_6 row74_7

private theorem row75_0 : ∀ u, bothCovered 75 ThreeLimb.wide75 (chunkIndex 0 u) = true :=
  by decide +kernel

private theorem row75_1 : ∀ u, bothCovered 75 ThreeLimb.wide75 (chunkIndex 1 u) = true :=
  by decide +kernel

private theorem row75_2 : ∀ u, bothCovered 75 ThreeLimb.wide75 (chunkIndex 2 u) = true :=
  by decide +kernel

private theorem row75_3 : ∀ u, bothCovered 75 ThreeLimb.wide75 (chunkIndex 3 u) = true :=
  by decide +kernel

private theorem row75_4 : ∀ u, bothCovered 75 ThreeLimb.wide75 (chunkIndex 4 u) = true :=
  by decide +kernel

private theorem row75_5 : ∀ u, bothCovered 75 ThreeLimb.wide75 (chunkIndex 5 u) = true :=
  by decide +kernel

private theorem row75_6 : ∀ u, bothCovered 75 ThreeLimb.wide75 (chunkIndex 6 u) = true :=
  by decide +kernel

private theorem row75_7 : ∀ u, bothCovered 75 ThreeLimb.wide75 (chunkIndex 7 u) = true :=
  by decide +kernel

theorem covered75 : ∀ t : Fin 128, bothCovered 75 ThreeLimb.wide75 t = true :=
  coverChunks (fun t => bothCovered 75 ThreeLimb.wide75 t = true)
    row75_0 row75_1 row75_2 row75_3 row75_4 row75_5 row75_6 row75_7

end Seven.PentagonUnion.Overlap
