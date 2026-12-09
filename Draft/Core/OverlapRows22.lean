module

public import Draft.Core.OverlapProducts
public import Draft.Core.PentLimbWide22

@[expose] public section

/-! Coverage by the 21 hub products for both port layouts. -/

namespace Seven.PentagonUnion.Overlap

set_option maxRecDepth 16000

private theorem row88_0 : ∀ u, bothCovered 88 ThreeLimb.wide88 (chunkIndex 0 u) = true :=
  by decide +kernel

private theorem row88_1 : ∀ u, bothCovered 88 ThreeLimb.wide88 (chunkIndex 1 u) = true :=
  by decide +kernel

private theorem row88_2 : ∀ u, bothCovered 88 ThreeLimb.wide88 (chunkIndex 2 u) = true :=
  by decide +kernel

private theorem row88_3 : ∀ u, bothCovered 88 ThreeLimb.wide88 (chunkIndex 3 u) = true :=
  by decide +kernel

private theorem row88_4 : ∀ u, bothCovered 88 ThreeLimb.wide88 (chunkIndex 4 u) = true :=
  by decide +kernel

private theorem row88_5 : ∀ u, bothCovered 88 ThreeLimb.wide88 (chunkIndex 5 u) = true :=
  by decide +kernel

private theorem row88_6 : ∀ u, bothCovered 88 ThreeLimb.wide88 (chunkIndex 6 u) = true :=
  by decide +kernel

private theorem row88_7 : ∀ u, bothCovered 88 ThreeLimb.wide88 (chunkIndex 7 u) = true :=
  by decide +kernel

theorem covered88 : ∀ t : Fin 128, bothCovered 88 ThreeLimb.wide88 t = true :=
  coverChunks (fun t => bothCovered 88 ThreeLimb.wide88 t = true)
    row88_0 row88_1 row88_2 row88_3 row88_4 row88_5 row88_6 row88_7

private theorem row89_0 : ∀ u, bothCovered 89 ThreeLimb.wide89 (chunkIndex 0 u) = true :=
  by decide +kernel

private theorem row89_1 : ∀ u, bothCovered 89 ThreeLimb.wide89 (chunkIndex 1 u) = true :=
  by decide +kernel

private theorem row89_2 : ∀ u, bothCovered 89 ThreeLimb.wide89 (chunkIndex 2 u) = true :=
  by decide +kernel

private theorem row89_3 : ∀ u, bothCovered 89 ThreeLimb.wide89 (chunkIndex 3 u) = true :=
  by decide +kernel

private theorem row89_4 : ∀ u, bothCovered 89 ThreeLimb.wide89 (chunkIndex 4 u) = true :=
  by decide +kernel

private theorem row89_5 : ∀ u, bothCovered 89 ThreeLimb.wide89 (chunkIndex 5 u) = true :=
  by decide +kernel

private theorem row89_6 : ∀ u, bothCovered 89 ThreeLimb.wide89 (chunkIndex 6 u) = true :=
  by decide +kernel

private theorem row89_7 : ∀ u, bothCovered 89 ThreeLimb.wide89 (chunkIndex 7 u) = true :=
  by decide +kernel

theorem covered89 : ∀ t : Fin 128, bothCovered 89 ThreeLimb.wide89 t = true :=
  coverChunks (fun t => bothCovered 89 ThreeLimb.wide89 t = true)
    row89_0 row89_1 row89_2 row89_3 row89_4 row89_5 row89_6 row89_7

private theorem row90_0 : ∀ u, bothCovered 90 ThreeLimb.wide90 (chunkIndex 0 u) = true :=
  by decide +kernel

private theorem row90_1 : ∀ u, bothCovered 90 ThreeLimb.wide90 (chunkIndex 1 u) = true :=
  by decide +kernel

private theorem row90_2 : ∀ u, bothCovered 90 ThreeLimb.wide90 (chunkIndex 2 u) = true :=
  by decide +kernel

private theorem row90_3 : ∀ u, bothCovered 90 ThreeLimb.wide90 (chunkIndex 3 u) = true :=
  by decide +kernel

private theorem row90_4 : ∀ u, bothCovered 90 ThreeLimb.wide90 (chunkIndex 4 u) = true :=
  by decide +kernel

private theorem row90_5 : ∀ u, bothCovered 90 ThreeLimb.wide90 (chunkIndex 5 u) = true :=
  by decide +kernel

private theorem row90_6 : ∀ u, bothCovered 90 ThreeLimb.wide90 (chunkIndex 6 u) = true :=
  by decide +kernel

private theorem row90_7 : ∀ u, bothCovered 90 ThreeLimb.wide90 (chunkIndex 7 u) = true :=
  by decide +kernel

theorem covered90 : ∀ t : Fin 128, bothCovered 90 ThreeLimb.wide90 t = true :=
  coverChunks (fun t => bothCovered 90 ThreeLimb.wide90 t = true)
    row90_0 row90_1 row90_2 row90_3 row90_4 row90_5 row90_6 row90_7

private theorem row91_0 : ∀ u, bothCovered 91 ThreeLimb.wide91 (chunkIndex 0 u) = true :=
  by decide +kernel

private theorem row91_1 : ∀ u, bothCovered 91 ThreeLimb.wide91 (chunkIndex 1 u) = true :=
  by decide +kernel

private theorem row91_2 : ∀ u, bothCovered 91 ThreeLimb.wide91 (chunkIndex 2 u) = true :=
  by decide +kernel

private theorem row91_3 : ∀ u, bothCovered 91 ThreeLimb.wide91 (chunkIndex 3 u) = true :=
  by decide +kernel

private theorem row91_4 : ∀ u, bothCovered 91 ThreeLimb.wide91 (chunkIndex 4 u) = true :=
  by decide +kernel

private theorem row91_5 : ∀ u, bothCovered 91 ThreeLimb.wide91 (chunkIndex 5 u) = true :=
  by decide +kernel

private theorem row91_6 : ∀ u, bothCovered 91 ThreeLimb.wide91 (chunkIndex 6 u) = true :=
  by decide +kernel

private theorem row91_7 : ∀ u, bothCovered 91 ThreeLimb.wide91 (chunkIndex 7 u) = true :=
  by decide +kernel

theorem covered91 : ∀ t : Fin 128, bothCovered 91 ThreeLimb.wide91 t = true :=
  coverChunks (fun t => bothCovered 91 ThreeLimb.wide91 t = true)
    row91_0 row91_1 row91_2 row91_3 row91_4 row91_5 row91_6 row91_7

end Seven.PentagonUnion.Overlap
