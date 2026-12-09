module

public import Draft.Core.OverlapProducts
public import Draft.Core.PentLimbWide6

@[expose] public section

/-! Coverage by the 21 hub products for both port layouts. -/

namespace Seven.PentagonUnion.Overlap

set_option maxRecDepth 16000

private theorem row24_0 : ∀ u, bothCovered 24 ThreeLimb.wide24 (chunkIndex 0 u) = true :=
  by decide +kernel

private theorem row24_1 : ∀ u, bothCovered 24 ThreeLimb.wide24 (chunkIndex 1 u) = true :=
  by decide +kernel

private theorem row24_2 : ∀ u, bothCovered 24 ThreeLimb.wide24 (chunkIndex 2 u) = true :=
  by decide +kernel

private theorem row24_3 : ∀ u, bothCovered 24 ThreeLimb.wide24 (chunkIndex 3 u) = true :=
  by decide +kernel

private theorem row24_4 : ∀ u, bothCovered 24 ThreeLimb.wide24 (chunkIndex 4 u) = true :=
  by decide +kernel

private theorem row24_5 : ∀ u, bothCovered 24 ThreeLimb.wide24 (chunkIndex 5 u) = true :=
  by decide +kernel

private theorem row24_6 : ∀ u, bothCovered 24 ThreeLimb.wide24 (chunkIndex 6 u) = true :=
  by decide +kernel

private theorem row24_7 : ∀ u, bothCovered 24 ThreeLimb.wide24 (chunkIndex 7 u) = true :=
  by decide +kernel

theorem covered24 : ∀ t : Fin 128, bothCovered 24 ThreeLimb.wide24 t = true :=
  coverChunks (fun t => bothCovered 24 ThreeLimb.wide24 t = true)
    row24_0 row24_1 row24_2 row24_3 row24_4 row24_5 row24_6 row24_7

private theorem row25_0 : ∀ u, bothCovered 25 ThreeLimb.wide25 (chunkIndex 0 u) = true :=
  by decide +kernel

private theorem row25_1 : ∀ u, bothCovered 25 ThreeLimb.wide25 (chunkIndex 1 u) = true :=
  by decide +kernel

private theorem row25_2 : ∀ u, bothCovered 25 ThreeLimb.wide25 (chunkIndex 2 u) = true :=
  by decide +kernel

private theorem row25_3 : ∀ u, bothCovered 25 ThreeLimb.wide25 (chunkIndex 3 u) = true :=
  by decide +kernel

private theorem row25_4 : ∀ u, bothCovered 25 ThreeLimb.wide25 (chunkIndex 4 u) = true :=
  by decide +kernel

private theorem row25_5 : ∀ u, bothCovered 25 ThreeLimb.wide25 (chunkIndex 5 u) = true :=
  by decide +kernel

private theorem row25_6 : ∀ u, bothCovered 25 ThreeLimb.wide25 (chunkIndex 6 u) = true :=
  by decide +kernel

private theorem row25_7 : ∀ u, bothCovered 25 ThreeLimb.wide25 (chunkIndex 7 u) = true :=
  by decide +kernel

theorem covered25 : ∀ t : Fin 128, bothCovered 25 ThreeLimb.wide25 t = true :=
  coverChunks (fun t => bothCovered 25 ThreeLimb.wide25 t = true)
    row25_0 row25_1 row25_2 row25_3 row25_4 row25_5 row25_6 row25_7

private theorem row26_0 : ∀ u, bothCovered 26 ThreeLimb.wide26 (chunkIndex 0 u) = true :=
  by decide +kernel

private theorem row26_1 : ∀ u, bothCovered 26 ThreeLimb.wide26 (chunkIndex 1 u) = true :=
  by decide +kernel

private theorem row26_2 : ∀ u, bothCovered 26 ThreeLimb.wide26 (chunkIndex 2 u) = true :=
  by decide +kernel

private theorem row26_3 : ∀ u, bothCovered 26 ThreeLimb.wide26 (chunkIndex 3 u) = true :=
  by decide +kernel

private theorem row26_4 : ∀ u, bothCovered 26 ThreeLimb.wide26 (chunkIndex 4 u) = true :=
  by decide +kernel

private theorem row26_5 : ∀ u, bothCovered 26 ThreeLimb.wide26 (chunkIndex 5 u) = true :=
  by decide +kernel

private theorem row26_6 : ∀ u, bothCovered 26 ThreeLimb.wide26 (chunkIndex 6 u) = true :=
  by decide +kernel

private theorem row26_7 : ∀ u, bothCovered 26 ThreeLimb.wide26 (chunkIndex 7 u) = true :=
  by decide +kernel

theorem covered26 : ∀ t : Fin 128, bothCovered 26 ThreeLimb.wide26 t = true :=
  coverChunks (fun t => bothCovered 26 ThreeLimb.wide26 t = true)
    row26_0 row26_1 row26_2 row26_3 row26_4 row26_5 row26_6 row26_7

private theorem row27_0 : ∀ u, bothCovered 27 ThreeLimb.wide27 (chunkIndex 0 u) = true :=
  by decide +kernel

private theorem row27_1 : ∀ u, bothCovered 27 ThreeLimb.wide27 (chunkIndex 1 u) = true :=
  by decide +kernel

private theorem row27_2 : ∀ u, bothCovered 27 ThreeLimb.wide27 (chunkIndex 2 u) = true :=
  by decide +kernel

private theorem row27_3 : ∀ u, bothCovered 27 ThreeLimb.wide27 (chunkIndex 3 u) = true :=
  by decide +kernel

private theorem row27_4 : ∀ u, bothCovered 27 ThreeLimb.wide27 (chunkIndex 4 u) = true :=
  by decide +kernel

private theorem row27_5 : ∀ u, bothCovered 27 ThreeLimb.wide27 (chunkIndex 5 u) = true :=
  by decide +kernel

private theorem row27_6 : ∀ u, bothCovered 27 ThreeLimb.wide27 (chunkIndex 6 u) = true :=
  by decide +kernel

private theorem row27_7 : ∀ u, bothCovered 27 ThreeLimb.wide27 (chunkIndex 7 u) = true :=
  by decide +kernel

theorem covered27 : ∀ t : Fin 128, bothCovered 27 ThreeLimb.wide27 t = true :=
  coverChunks (fun t => bothCovered 27 ThreeLimb.wide27 t = true)
    row27_0 row27_1 row27_2 row27_3 row27_4 row27_5 row27_6 row27_7

end Seven.PentagonUnion.Overlap
