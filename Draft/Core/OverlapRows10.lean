module

public import Draft.Core.OverlapProducts
public import Draft.Core.PentLimbWide10

@[expose] public section

/-! Coverage by the 21 hub products for both port layouts. -/

namespace Seven.PentagonUnion.Overlap

set_option maxRecDepth 16000

private theorem row40_0 : ∀ u, bothCovered 40 ThreeLimb.wide40 (chunkIndex 0 u) = true :=
  by decide +kernel

private theorem row40_1 : ∀ u, bothCovered 40 ThreeLimb.wide40 (chunkIndex 1 u) = true :=
  by decide +kernel

private theorem row40_2 : ∀ u, bothCovered 40 ThreeLimb.wide40 (chunkIndex 2 u) = true :=
  by decide +kernel

private theorem row40_3 : ∀ u, bothCovered 40 ThreeLimb.wide40 (chunkIndex 3 u) = true :=
  by decide +kernel

private theorem row40_4 : ∀ u, bothCovered 40 ThreeLimb.wide40 (chunkIndex 4 u) = true :=
  by decide +kernel

private theorem row40_5 : ∀ u, bothCovered 40 ThreeLimb.wide40 (chunkIndex 5 u) = true :=
  by decide +kernel

private theorem row40_6 : ∀ u, bothCovered 40 ThreeLimb.wide40 (chunkIndex 6 u) = true :=
  by decide +kernel

private theorem row40_7 : ∀ u, bothCovered 40 ThreeLimb.wide40 (chunkIndex 7 u) = true :=
  by decide +kernel

theorem covered40 : ∀ t : Fin 128, bothCovered 40 ThreeLimb.wide40 t = true :=
  coverChunks (fun t => bothCovered 40 ThreeLimb.wide40 t = true)
    row40_0 row40_1 row40_2 row40_3 row40_4 row40_5 row40_6 row40_7

private theorem row41_0 : ∀ u, bothCovered 41 ThreeLimb.wide41 (chunkIndex 0 u) = true :=
  by decide +kernel

private theorem row41_1 : ∀ u, bothCovered 41 ThreeLimb.wide41 (chunkIndex 1 u) = true :=
  by decide +kernel

private theorem row41_2 : ∀ u, bothCovered 41 ThreeLimb.wide41 (chunkIndex 2 u) = true :=
  by decide +kernel

private theorem row41_3 : ∀ u, bothCovered 41 ThreeLimb.wide41 (chunkIndex 3 u) = true :=
  by decide +kernel

private theorem row41_4 : ∀ u, bothCovered 41 ThreeLimb.wide41 (chunkIndex 4 u) = true :=
  by decide +kernel

private theorem row41_5 : ∀ u, bothCovered 41 ThreeLimb.wide41 (chunkIndex 5 u) = true :=
  by decide +kernel

private theorem row41_6 : ∀ u, bothCovered 41 ThreeLimb.wide41 (chunkIndex 6 u) = true :=
  by decide +kernel

private theorem row41_7 : ∀ u, bothCovered 41 ThreeLimb.wide41 (chunkIndex 7 u) = true :=
  by decide +kernel

theorem covered41 : ∀ t : Fin 128, bothCovered 41 ThreeLimb.wide41 t = true :=
  coverChunks (fun t => bothCovered 41 ThreeLimb.wide41 t = true)
    row41_0 row41_1 row41_2 row41_3 row41_4 row41_5 row41_6 row41_7

private theorem row42_0 : ∀ u, bothCovered 42 ThreeLimb.wide42 (chunkIndex 0 u) = true :=
  by decide +kernel

private theorem row42_1 : ∀ u, bothCovered 42 ThreeLimb.wide42 (chunkIndex 1 u) = true :=
  by decide +kernel

private theorem row42_2 : ∀ u, bothCovered 42 ThreeLimb.wide42 (chunkIndex 2 u) = true :=
  by decide +kernel

private theorem row42_3 : ∀ u, bothCovered 42 ThreeLimb.wide42 (chunkIndex 3 u) = true :=
  by decide +kernel

private theorem row42_4 : ∀ u, bothCovered 42 ThreeLimb.wide42 (chunkIndex 4 u) = true :=
  by decide +kernel

private theorem row42_5 : ∀ u, bothCovered 42 ThreeLimb.wide42 (chunkIndex 5 u) = true :=
  by decide +kernel

private theorem row42_6 : ∀ u, bothCovered 42 ThreeLimb.wide42 (chunkIndex 6 u) = true :=
  by decide +kernel

private theorem row42_7 : ∀ u, bothCovered 42 ThreeLimb.wide42 (chunkIndex 7 u) = true :=
  by decide +kernel

theorem covered42 : ∀ t : Fin 128, bothCovered 42 ThreeLimb.wide42 t = true :=
  coverChunks (fun t => bothCovered 42 ThreeLimb.wide42 t = true)
    row42_0 row42_1 row42_2 row42_3 row42_4 row42_5 row42_6 row42_7

private theorem row43_0 : ∀ u, bothCovered 43 ThreeLimb.wide43 (chunkIndex 0 u) = true :=
  by decide +kernel

private theorem row43_1 : ∀ u, bothCovered 43 ThreeLimb.wide43 (chunkIndex 1 u) = true :=
  by decide +kernel

private theorem row43_2 : ∀ u, bothCovered 43 ThreeLimb.wide43 (chunkIndex 2 u) = true :=
  by decide +kernel

private theorem row43_3 : ∀ u, bothCovered 43 ThreeLimb.wide43 (chunkIndex 3 u) = true :=
  by decide +kernel

private theorem row43_4 : ∀ u, bothCovered 43 ThreeLimb.wide43 (chunkIndex 4 u) = true :=
  by decide +kernel

private theorem row43_5 : ∀ u, bothCovered 43 ThreeLimb.wide43 (chunkIndex 5 u) = true :=
  by decide +kernel

private theorem row43_6 : ∀ u, bothCovered 43 ThreeLimb.wide43 (chunkIndex 6 u) = true :=
  by decide +kernel

private theorem row43_7 : ∀ u, bothCovered 43 ThreeLimb.wide43 (chunkIndex 7 u) = true :=
  by decide +kernel

theorem covered43 : ∀ t : Fin 128, bothCovered 43 ThreeLimb.wide43 t = true :=
  coverChunks (fun t => bothCovered 43 ThreeLimb.wide43 t = true)
    row43_0 row43_1 row43_2 row43_3 row43_4 row43_5 row43_6 row43_7

end Seven.PentagonUnion.Overlap
