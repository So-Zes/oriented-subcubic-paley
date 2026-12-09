module

public import Draft.Core.OverlapProducts
public import Draft.Core.PentLimbWide16

@[expose] public section

/-! Coverage by the 21 hub products for both port layouts. -/

namespace Seven.PentagonUnion.Overlap

set_option maxRecDepth 16000

private theorem row64_0 : ∀ u, bothCovered 64 ThreeLimb.wide64 (chunkIndex 0 u) = true :=
  by decide +kernel

private theorem row64_1 : ∀ u, bothCovered 64 ThreeLimb.wide64 (chunkIndex 1 u) = true :=
  by decide +kernel

private theorem row64_2 : ∀ u, bothCovered 64 ThreeLimb.wide64 (chunkIndex 2 u) = true :=
  by decide +kernel

private theorem row64_3 : ∀ u, bothCovered 64 ThreeLimb.wide64 (chunkIndex 3 u) = true :=
  by decide +kernel

private theorem row64_4 : ∀ u, bothCovered 64 ThreeLimb.wide64 (chunkIndex 4 u) = true :=
  by decide +kernel

private theorem row64_5 : ∀ u, bothCovered 64 ThreeLimb.wide64 (chunkIndex 5 u) = true :=
  by decide +kernel

private theorem row64_6 : ∀ u, bothCovered 64 ThreeLimb.wide64 (chunkIndex 6 u) = true :=
  by decide +kernel

private theorem row64_7 : ∀ u, bothCovered 64 ThreeLimb.wide64 (chunkIndex 7 u) = true :=
  by decide +kernel

theorem covered64 : ∀ t : Fin 128, bothCovered 64 ThreeLimb.wide64 t = true :=
  coverChunks (fun t => bothCovered 64 ThreeLimb.wide64 t = true)
    row64_0 row64_1 row64_2 row64_3 row64_4 row64_5 row64_6 row64_7

private theorem row65_0 : ∀ u, bothCovered 65 ThreeLimb.wide65 (chunkIndex 0 u) = true :=
  by decide +kernel

private theorem row65_1 : ∀ u, bothCovered 65 ThreeLimb.wide65 (chunkIndex 1 u) = true :=
  by decide +kernel

private theorem row65_2 : ∀ u, bothCovered 65 ThreeLimb.wide65 (chunkIndex 2 u) = true :=
  by decide +kernel

private theorem row65_3 : ∀ u, bothCovered 65 ThreeLimb.wide65 (chunkIndex 3 u) = true :=
  by decide +kernel

private theorem row65_4 : ∀ u, bothCovered 65 ThreeLimb.wide65 (chunkIndex 4 u) = true :=
  by decide +kernel

private theorem row65_5 : ∀ u, bothCovered 65 ThreeLimb.wide65 (chunkIndex 5 u) = true :=
  by decide +kernel

private theorem row65_6 : ∀ u, bothCovered 65 ThreeLimb.wide65 (chunkIndex 6 u) = true :=
  by decide +kernel

private theorem row65_7 : ∀ u, bothCovered 65 ThreeLimb.wide65 (chunkIndex 7 u) = true :=
  by decide +kernel

theorem covered65 : ∀ t : Fin 128, bothCovered 65 ThreeLimb.wide65 t = true :=
  coverChunks (fun t => bothCovered 65 ThreeLimb.wide65 t = true)
    row65_0 row65_1 row65_2 row65_3 row65_4 row65_5 row65_6 row65_7

private theorem row66_0 : ∀ u, bothCovered 66 ThreeLimb.wide66 (chunkIndex 0 u) = true :=
  by decide +kernel

private theorem row66_1 : ∀ u, bothCovered 66 ThreeLimb.wide66 (chunkIndex 1 u) = true :=
  by decide +kernel

private theorem row66_2 : ∀ u, bothCovered 66 ThreeLimb.wide66 (chunkIndex 2 u) = true :=
  by decide +kernel

private theorem row66_3 : ∀ u, bothCovered 66 ThreeLimb.wide66 (chunkIndex 3 u) = true :=
  by decide +kernel

private theorem row66_4 : ∀ u, bothCovered 66 ThreeLimb.wide66 (chunkIndex 4 u) = true :=
  by decide +kernel

private theorem row66_5 : ∀ u, bothCovered 66 ThreeLimb.wide66 (chunkIndex 5 u) = true :=
  by decide +kernel

private theorem row66_6 : ∀ u, bothCovered 66 ThreeLimb.wide66 (chunkIndex 6 u) = true :=
  by decide +kernel

private theorem row66_7 : ∀ u, bothCovered 66 ThreeLimb.wide66 (chunkIndex 7 u) = true :=
  by decide +kernel

theorem covered66 : ∀ t : Fin 128, bothCovered 66 ThreeLimb.wide66 t = true :=
  coverChunks (fun t => bothCovered 66 ThreeLimb.wide66 t = true)
    row66_0 row66_1 row66_2 row66_3 row66_4 row66_5 row66_6 row66_7

private theorem row67_0 : ∀ u, bothCovered 67 ThreeLimb.wide67 (chunkIndex 0 u) = true :=
  by decide +kernel

private theorem row67_1 : ∀ u, bothCovered 67 ThreeLimb.wide67 (chunkIndex 1 u) = true :=
  by decide +kernel

private theorem row67_2 : ∀ u, bothCovered 67 ThreeLimb.wide67 (chunkIndex 2 u) = true :=
  by decide +kernel

private theorem row67_3 : ∀ u, bothCovered 67 ThreeLimb.wide67 (chunkIndex 3 u) = true :=
  by decide +kernel

private theorem row67_4 : ∀ u, bothCovered 67 ThreeLimb.wide67 (chunkIndex 4 u) = true :=
  by decide +kernel

private theorem row67_5 : ∀ u, bothCovered 67 ThreeLimb.wide67 (chunkIndex 5 u) = true :=
  by decide +kernel

private theorem row67_6 : ∀ u, bothCovered 67 ThreeLimb.wide67 (chunkIndex 6 u) = true :=
  by decide +kernel

private theorem row67_7 : ∀ u, bothCovered 67 ThreeLimb.wide67 (chunkIndex 7 u) = true :=
  by decide +kernel

theorem covered67 : ∀ t : Fin 128, bothCovered 67 ThreeLimb.wide67 t = true :=
  coverChunks (fun t => bothCovered 67 ThreeLimb.wide67 t = true)
    row67_0 row67_1 row67_2 row67_3 row67_4 row67_5 row67_6 row67_7

end Seven.PentagonUnion.Overlap
