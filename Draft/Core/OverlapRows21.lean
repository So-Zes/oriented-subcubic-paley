module

public import Draft.Core.OverlapProducts
public import Draft.Core.PentLimbWide21

@[expose] public section

/-! Coverage by the 21 hub products for both port layouts. -/

namespace Seven.PentagonUnion.Overlap

set_option maxRecDepth 16000

private theorem row84_0 : ∀ u, bothCovered 84 ThreeLimb.wide84 (chunkIndex 0 u) = true :=
  by decide +kernel

private theorem row84_1 : ∀ u, bothCovered 84 ThreeLimb.wide84 (chunkIndex 1 u) = true :=
  by decide +kernel

private theorem row84_2 : ∀ u, bothCovered 84 ThreeLimb.wide84 (chunkIndex 2 u) = true :=
  by decide +kernel

private theorem row84_3 : ∀ u, bothCovered 84 ThreeLimb.wide84 (chunkIndex 3 u) = true :=
  by decide +kernel

private theorem row84_4 : ∀ u, bothCovered 84 ThreeLimb.wide84 (chunkIndex 4 u) = true :=
  by decide +kernel

private theorem row84_5 : ∀ u, bothCovered 84 ThreeLimb.wide84 (chunkIndex 5 u) = true :=
  by decide +kernel

private theorem row84_6 : ∀ u, bothCovered 84 ThreeLimb.wide84 (chunkIndex 6 u) = true :=
  by decide +kernel

private theorem row84_7 : ∀ u, bothCovered 84 ThreeLimb.wide84 (chunkIndex 7 u) = true :=
  by decide +kernel

theorem covered84 : ∀ t : Fin 128, bothCovered 84 ThreeLimb.wide84 t = true :=
  coverChunks (fun t => bothCovered 84 ThreeLimb.wide84 t = true)
    row84_0 row84_1 row84_2 row84_3 row84_4 row84_5 row84_6 row84_7

private theorem row85_0 : ∀ u, bothCovered 85 ThreeLimb.wide85 (chunkIndex 0 u) = true :=
  by decide +kernel

private theorem row85_1 : ∀ u, bothCovered 85 ThreeLimb.wide85 (chunkIndex 1 u) = true :=
  by decide +kernel

private theorem row85_2 : ∀ u, bothCovered 85 ThreeLimb.wide85 (chunkIndex 2 u) = true :=
  by decide +kernel

private theorem row85_3 : ∀ u, bothCovered 85 ThreeLimb.wide85 (chunkIndex 3 u) = true :=
  by decide +kernel

private theorem row85_4 : ∀ u, bothCovered 85 ThreeLimb.wide85 (chunkIndex 4 u) = true :=
  by decide +kernel

private theorem row85_5 : ∀ u, bothCovered 85 ThreeLimb.wide85 (chunkIndex 5 u) = true :=
  by decide +kernel

private theorem row85_6 : ∀ u, bothCovered 85 ThreeLimb.wide85 (chunkIndex 6 u) = true :=
  by decide +kernel

private theorem row85_7 : ∀ u, bothCovered 85 ThreeLimb.wide85 (chunkIndex 7 u) = true :=
  by decide +kernel

theorem covered85 : ∀ t : Fin 128, bothCovered 85 ThreeLimb.wide85 t = true :=
  coverChunks (fun t => bothCovered 85 ThreeLimb.wide85 t = true)
    row85_0 row85_1 row85_2 row85_3 row85_4 row85_5 row85_6 row85_7

private theorem row86_0 : ∀ u, bothCovered 86 ThreeLimb.wide86 (chunkIndex 0 u) = true :=
  by decide +kernel

private theorem row86_1 : ∀ u, bothCovered 86 ThreeLimb.wide86 (chunkIndex 1 u) = true :=
  by decide +kernel

private theorem row86_2 : ∀ u, bothCovered 86 ThreeLimb.wide86 (chunkIndex 2 u) = true :=
  by decide +kernel

private theorem row86_3 : ∀ u, bothCovered 86 ThreeLimb.wide86 (chunkIndex 3 u) = true :=
  by decide +kernel

private theorem row86_4 : ∀ u, bothCovered 86 ThreeLimb.wide86 (chunkIndex 4 u) = true :=
  by decide +kernel

private theorem row86_5 : ∀ u, bothCovered 86 ThreeLimb.wide86 (chunkIndex 5 u) = true :=
  by decide +kernel

private theorem row86_6 : ∀ u, bothCovered 86 ThreeLimb.wide86 (chunkIndex 6 u) = true :=
  by decide +kernel

private theorem row86_7 : ∀ u, bothCovered 86 ThreeLimb.wide86 (chunkIndex 7 u) = true :=
  by decide +kernel

theorem covered86 : ∀ t : Fin 128, bothCovered 86 ThreeLimb.wide86 t = true :=
  coverChunks (fun t => bothCovered 86 ThreeLimb.wide86 t = true)
    row86_0 row86_1 row86_2 row86_3 row86_4 row86_5 row86_6 row86_7

private theorem row87_0 : ∀ u, bothCovered 87 ThreeLimb.wide87 (chunkIndex 0 u) = true :=
  by decide +kernel

private theorem row87_1 : ∀ u, bothCovered 87 ThreeLimb.wide87 (chunkIndex 1 u) = true :=
  by decide +kernel

private theorem row87_2 : ∀ u, bothCovered 87 ThreeLimb.wide87 (chunkIndex 2 u) = true :=
  by decide +kernel

private theorem row87_3 : ∀ u, bothCovered 87 ThreeLimb.wide87 (chunkIndex 3 u) = true :=
  by decide +kernel

private theorem row87_4 : ∀ u, bothCovered 87 ThreeLimb.wide87 (chunkIndex 4 u) = true :=
  by decide +kernel

private theorem row87_5 : ∀ u, bothCovered 87 ThreeLimb.wide87 (chunkIndex 5 u) = true :=
  by decide +kernel

private theorem row87_6 : ∀ u, bothCovered 87 ThreeLimb.wide87 (chunkIndex 6 u) = true :=
  by decide +kernel

private theorem row87_7 : ∀ u, bothCovered 87 ThreeLimb.wide87 (chunkIndex 7 u) = true :=
  by decide +kernel

theorem covered87 : ∀ t : Fin 128, bothCovered 87 ThreeLimb.wide87 t = true :=
  coverChunks (fun t => bothCovered 87 ThreeLimb.wide87 t = true)
    row87_0 row87_1 row87_2 row87_3 row87_4 row87_5 row87_6 row87_7

end Seven.PentagonUnion.Overlap
