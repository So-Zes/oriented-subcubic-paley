module

public import Draft.Core.OverlapProducts
public import Draft.Core.PentLimbWide2

@[expose] public section

/-! Coverage by the 21 hub products for both port layouts. -/

namespace Seven.PentagonUnion.Overlap

set_option maxRecDepth 16000

private theorem row8_0 : ∀ u, bothCovered 8 ThreeLimb.wide8 (chunkIndex 0 u) = true :=
  by decide +kernel

private theorem row8_1 : ∀ u, bothCovered 8 ThreeLimb.wide8 (chunkIndex 1 u) = true :=
  by decide +kernel

private theorem row8_2 : ∀ u, bothCovered 8 ThreeLimb.wide8 (chunkIndex 2 u) = true :=
  by decide +kernel

private theorem row8_3 : ∀ u, bothCovered 8 ThreeLimb.wide8 (chunkIndex 3 u) = true :=
  by decide +kernel

private theorem row8_4 : ∀ u, bothCovered 8 ThreeLimb.wide8 (chunkIndex 4 u) = true :=
  by decide +kernel

private theorem row8_5 : ∀ u, bothCovered 8 ThreeLimb.wide8 (chunkIndex 5 u) = true :=
  by decide +kernel

private theorem row8_6 : ∀ u, bothCovered 8 ThreeLimb.wide8 (chunkIndex 6 u) = true :=
  by decide +kernel

private theorem row8_7 : ∀ u, bothCovered 8 ThreeLimb.wide8 (chunkIndex 7 u) = true :=
  by decide +kernel

theorem covered8 : ∀ t : Fin 128, bothCovered 8 ThreeLimb.wide8 t = true :=
  coverChunks (fun t => bothCovered 8 ThreeLimb.wide8 t = true)
    row8_0 row8_1 row8_2 row8_3 row8_4 row8_5 row8_6 row8_7

private theorem row9_0 : ∀ u, bothCovered 9 ThreeLimb.wide9 (chunkIndex 0 u) = true :=
  by decide +kernel

private theorem row9_1 : ∀ u, bothCovered 9 ThreeLimb.wide9 (chunkIndex 1 u) = true :=
  by decide +kernel

private theorem row9_2 : ∀ u, bothCovered 9 ThreeLimb.wide9 (chunkIndex 2 u) = true :=
  by decide +kernel

private theorem row9_3 : ∀ u, bothCovered 9 ThreeLimb.wide9 (chunkIndex 3 u) = true :=
  by decide +kernel

private theorem row9_4 : ∀ u, bothCovered 9 ThreeLimb.wide9 (chunkIndex 4 u) = true :=
  by decide +kernel

private theorem row9_5 : ∀ u, bothCovered 9 ThreeLimb.wide9 (chunkIndex 5 u) = true :=
  by decide +kernel

private theorem row9_6 : ∀ u, bothCovered 9 ThreeLimb.wide9 (chunkIndex 6 u) = true :=
  by decide +kernel

private theorem row9_7 : ∀ u, bothCovered 9 ThreeLimb.wide9 (chunkIndex 7 u) = true :=
  by decide +kernel

theorem covered9 : ∀ t : Fin 128, bothCovered 9 ThreeLimb.wide9 t = true :=
  coverChunks (fun t => bothCovered 9 ThreeLimb.wide9 t = true)
    row9_0 row9_1 row9_2 row9_3 row9_4 row9_5 row9_6 row9_7

private theorem row10_0 : ∀ u, bothCovered 10 ThreeLimb.wide10 (chunkIndex 0 u) = true :=
  by decide +kernel

private theorem row10_1 : ∀ u, bothCovered 10 ThreeLimb.wide10 (chunkIndex 1 u) = true :=
  by decide +kernel

private theorem row10_2 : ∀ u, bothCovered 10 ThreeLimb.wide10 (chunkIndex 2 u) = true :=
  by decide +kernel

private theorem row10_3 : ∀ u, bothCovered 10 ThreeLimb.wide10 (chunkIndex 3 u) = true :=
  by decide +kernel

private theorem row10_4 : ∀ u, bothCovered 10 ThreeLimb.wide10 (chunkIndex 4 u) = true :=
  by decide +kernel

private theorem row10_5 : ∀ u, bothCovered 10 ThreeLimb.wide10 (chunkIndex 5 u) = true :=
  by decide +kernel

private theorem row10_6 : ∀ u, bothCovered 10 ThreeLimb.wide10 (chunkIndex 6 u) = true :=
  by decide +kernel

private theorem row10_7 : ∀ u, bothCovered 10 ThreeLimb.wide10 (chunkIndex 7 u) = true :=
  by decide +kernel

theorem covered10 : ∀ t : Fin 128, bothCovered 10 ThreeLimb.wide10 t = true :=
  coverChunks (fun t => bothCovered 10 ThreeLimb.wide10 t = true)
    row10_0 row10_1 row10_2 row10_3 row10_4 row10_5 row10_6 row10_7

private theorem row11_0 : ∀ u, bothCovered 11 ThreeLimb.wide11 (chunkIndex 0 u) = true :=
  by decide +kernel

private theorem row11_1 : ∀ u, bothCovered 11 ThreeLimb.wide11 (chunkIndex 1 u) = true :=
  by decide +kernel

private theorem row11_2 : ∀ u, bothCovered 11 ThreeLimb.wide11 (chunkIndex 2 u) = true :=
  by decide +kernel

private theorem row11_3 : ∀ u, bothCovered 11 ThreeLimb.wide11 (chunkIndex 3 u) = true :=
  by decide +kernel

private theorem row11_4 : ∀ u, bothCovered 11 ThreeLimb.wide11 (chunkIndex 4 u) = true :=
  by decide +kernel

private theorem row11_5 : ∀ u, bothCovered 11 ThreeLimb.wide11 (chunkIndex 5 u) = true :=
  by decide +kernel

private theorem row11_6 : ∀ u, bothCovered 11 ThreeLimb.wide11 (chunkIndex 6 u) = true :=
  by decide +kernel

private theorem row11_7 : ∀ u, bothCovered 11 ThreeLimb.wide11 (chunkIndex 7 u) = true :=
  by decide +kernel

theorem covered11 : ∀ t : Fin 128, bothCovered 11 ThreeLimb.wide11 t = true :=
  coverChunks (fun t => bothCovered 11 ThreeLimb.wide11 t = true)
    row11_0 row11_1 row11_2 row11_3 row11_4 row11_5 row11_6 row11_7

end Seven.PentagonUnion.Overlap
