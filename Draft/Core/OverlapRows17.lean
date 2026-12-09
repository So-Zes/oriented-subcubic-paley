module

public import Draft.Core.OverlapProducts
public import Draft.Core.PentLimbWide17

@[expose] public section

/-! Coverage by the 21 hub products for both port layouts. -/

namespace Seven.PentagonUnion.Overlap

set_option maxRecDepth 16000

private theorem row68_0 : ∀ u, bothCovered 68 ThreeLimb.wide68 (chunkIndex 0 u) = true :=
  by decide +kernel

private theorem row68_1 : ∀ u, bothCovered 68 ThreeLimb.wide68 (chunkIndex 1 u) = true :=
  by decide +kernel

private theorem row68_2 : ∀ u, bothCovered 68 ThreeLimb.wide68 (chunkIndex 2 u) = true :=
  by decide +kernel

private theorem row68_3 : ∀ u, bothCovered 68 ThreeLimb.wide68 (chunkIndex 3 u) = true :=
  by decide +kernel

private theorem row68_4 : ∀ u, bothCovered 68 ThreeLimb.wide68 (chunkIndex 4 u) = true :=
  by decide +kernel

private theorem row68_5 : ∀ u, bothCovered 68 ThreeLimb.wide68 (chunkIndex 5 u) = true :=
  by decide +kernel

private theorem row68_6 : ∀ u, bothCovered 68 ThreeLimb.wide68 (chunkIndex 6 u) = true :=
  by decide +kernel

private theorem row68_7 : ∀ u, bothCovered 68 ThreeLimb.wide68 (chunkIndex 7 u) = true :=
  by decide +kernel

theorem covered68 : ∀ t : Fin 128, bothCovered 68 ThreeLimb.wide68 t = true :=
  coverChunks (fun t => bothCovered 68 ThreeLimb.wide68 t = true)
    row68_0 row68_1 row68_2 row68_3 row68_4 row68_5 row68_6 row68_7

private theorem row69_0 : ∀ u, bothCovered 69 ThreeLimb.wide69 (chunkIndex 0 u) = true :=
  by decide +kernel

private theorem row69_1 : ∀ u, bothCovered 69 ThreeLimb.wide69 (chunkIndex 1 u) = true :=
  by decide +kernel

private theorem row69_2 : ∀ u, bothCovered 69 ThreeLimb.wide69 (chunkIndex 2 u) = true :=
  by decide +kernel

private theorem row69_3 : ∀ u, bothCovered 69 ThreeLimb.wide69 (chunkIndex 3 u) = true :=
  by decide +kernel

private theorem row69_4 : ∀ u, bothCovered 69 ThreeLimb.wide69 (chunkIndex 4 u) = true :=
  by decide +kernel

private theorem row69_5 : ∀ u, bothCovered 69 ThreeLimb.wide69 (chunkIndex 5 u) = true :=
  by decide +kernel

private theorem row69_6 : ∀ u, bothCovered 69 ThreeLimb.wide69 (chunkIndex 6 u) = true :=
  by decide +kernel

private theorem row69_7 : ∀ u, bothCovered 69 ThreeLimb.wide69 (chunkIndex 7 u) = true :=
  by decide +kernel

theorem covered69 : ∀ t : Fin 128, bothCovered 69 ThreeLimb.wide69 t = true :=
  coverChunks (fun t => bothCovered 69 ThreeLimb.wide69 t = true)
    row69_0 row69_1 row69_2 row69_3 row69_4 row69_5 row69_6 row69_7

private theorem row70_0 : ∀ u, bothCovered 70 ThreeLimb.wide70 (chunkIndex 0 u) = true :=
  by decide +kernel

private theorem row70_1 : ∀ u, bothCovered 70 ThreeLimb.wide70 (chunkIndex 1 u) = true :=
  by decide +kernel

private theorem row70_2 : ∀ u, bothCovered 70 ThreeLimb.wide70 (chunkIndex 2 u) = true :=
  by decide +kernel

private theorem row70_3 : ∀ u, bothCovered 70 ThreeLimb.wide70 (chunkIndex 3 u) = true :=
  by decide +kernel

private theorem row70_4 : ∀ u, bothCovered 70 ThreeLimb.wide70 (chunkIndex 4 u) = true :=
  by decide +kernel

private theorem row70_5 : ∀ u, bothCovered 70 ThreeLimb.wide70 (chunkIndex 5 u) = true :=
  by decide +kernel

private theorem row70_6 : ∀ u, bothCovered 70 ThreeLimb.wide70 (chunkIndex 6 u) = true :=
  by decide +kernel

private theorem row70_7 : ∀ u, bothCovered 70 ThreeLimb.wide70 (chunkIndex 7 u) = true :=
  by decide +kernel

theorem covered70 : ∀ t : Fin 128, bothCovered 70 ThreeLimb.wide70 t = true :=
  coverChunks (fun t => bothCovered 70 ThreeLimb.wide70 t = true)
    row70_0 row70_1 row70_2 row70_3 row70_4 row70_5 row70_6 row70_7

private theorem row71_0 : ∀ u, bothCovered 71 ThreeLimb.wide71 (chunkIndex 0 u) = true :=
  by decide +kernel

private theorem row71_1 : ∀ u, bothCovered 71 ThreeLimb.wide71 (chunkIndex 1 u) = true :=
  by decide +kernel

private theorem row71_2 : ∀ u, bothCovered 71 ThreeLimb.wide71 (chunkIndex 2 u) = true :=
  by decide +kernel

private theorem row71_3 : ∀ u, bothCovered 71 ThreeLimb.wide71 (chunkIndex 3 u) = true :=
  by decide +kernel

private theorem row71_4 : ∀ u, bothCovered 71 ThreeLimb.wide71 (chunkIndex 4 u) = true :=
  by decide +kernel

private theorem row71_5 : ∀ u, bothCovered 71 ThreeLimb.wide71 (chunkIndex 5 u) = true :=
  by decide +kernel

private theorem row71_6 : ∀ u, bothCovered 71 ThreeLimb.wide71 (chunkIndex 6 u) = true :=
  by decide +kernel

private theorem row71_7 : ∀ u, bothCovered 71 ThreeLimb.wide71 (chunkIndex 7 u) = true :=
  by decide +kernel

theorem covered71 : ∀ t : Fin 128, bothCovered 71 ThreeLimb.wide71 t = true :=
  coverChunks (fun t => bothCovered 71 ThreeLimb.wide71 t = true)
    row71_0 row71_1 row71_2 row71_3 row71_4 row71_5 row71_6 row71_7

end Seven.PentagonUnion.Overlap
