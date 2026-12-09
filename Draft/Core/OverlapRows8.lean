module

public import Draft.Core.OverlapProducts
public import Draft.Core.PentLimbWide8

@[expose] public section

/-! Coverage by the 21 hub products for both port layouts. -/

namespace Seven.PentagonUnion.Overlap

set_option maxRecDepth 16000

private theorem row32_0 : ∀ u, bothCovered 32 ThreeLimb.wide32 (chunkIndex 0 u) = true :=
  by decide +kernel

private theorem row32_1 : ∀ u, bothCovered 32 ThreeLimb.wide32 (chunkIndex 1 u) = true :=
  by decide +kernel

private theorem row32_2 : ∀ u, bothCovered 32 ThreeLimb.wide32 (chunkIndex 2 u) = true :=
  by decide +kernel

private theorem row32_3 : ∀ u, bothCovered 32 ThreeLimb.wide32 (chunkIndex 3 u) = true :=
  by decide +kernel

private theorem row32_4 : ∀ u, bothCovered 32 ThreeLimb.wide32 (chunkIndex 4 u) = true :=
  by decide +kernel

private theorem row32_5 : ∀ u, bothCovered 32 ThreeLimb.wide32 (chunkIndex 5 u) = true :=
  by decide +kernel

private theorem row32_6 : ∀ u, bothCovered 32 ThreeLimb.wide32 (chunkIndex 6 u) = true :=
  by decide +kernel

private theorem row32_7 : ∀ u, bothCovered 32 ThreeLimb.wide32 (chunkIndex 7 u) = true :=
  by decide +kernel

theorem covered32 : ∀ t : Fin 128, bothCovered 32 ThreeLimb.wide32 t = true :=
  coverChunks (fun t => bothCovered 32 ThreeLimb.wide32 t = true)
    row32_0 row32_1 row32_2 row32_3 row32_4 row32_5 row32_6 row32_7

private theorem row33_0 : ∀ u, bothCovered 33 ThreeLimb.wide33 (chunkIndex 0 u) = true :=
  by decide +kernel

private theorem row33_1 : ∀ u, bothCovered 33 ThreeLimb.wide33 (chunkIndex 1 u) = true :=
  by decide +kernel

private theorem row33_2 : ∀ u, bothCovered 33 ThreeLimb.wide33 (chunkIndex 2 u) = true :=
  by decide +kernel

private theorem row33_3 : ∀ u, bothCovered 33 ThreeLimb.wide33 (chunkIndex 3 u) = true :=
  by decide +kernel

private theorem row33_4 : ∀ u, bothCovered 33 ThreeLimb.wide33 (chunkIndex 4 u) = true :=
  by decide +kernel

private theorem row33_5 : ∀ u, bothCovered 33 ThreeLimb.wide33 (chunkIndex 5 u) = true :=
  by decide +kernel

private theorem row33_6 : ∀ u, bothCovered 33 ThreeLimb.wide33 (chunkIndex 6 u) = true :=
  by decide +kernel

private theorem row33_7 : ∀ u, bothCovered 33 ThreeLimb.wide33 (chunkIndex 7 u) = true :=
  by decide +kernel

theorem covered33 : ∀ t : Fin 128, bothCovered 33 ThreeLimb.wide33 t = true :=
  coverChunks (fun t => bothCovered 33 ThreeLimb.wide33 t = true)
    row33_0 row33_1 row33_2 row33_3 row33_4 row33_5 row33_6 row33_7

private theorem row34_0 : ∀ u, bothCovered 34 ThreeLimb.wide34 (chunkIndex 0 u) = true :=
  by decide +kernel

private theorem row34_1 : ∀ u, bothCovered 34 ThreeLimb.wide34 (chunkIndex 1 u) = true :=
  by decide +kernel

private theorem row34_2 : ∀ u, bothCovered 34 ThreeLimb.wide34 (chunkIndex 2 u) = true :=
  by decide +kernel

private theorem row34_3 : ∀ u, bothCovered 34 ThreeLimb.wide34 (chunkIndex 3 u) = true :=
  by decide +kernel

private theorem row34_4 : ∀ u, bothCovered 34 ThreeLimb.wide34 (chunkIndex 4 u) = true :=
  by decide +kernel

private theorem row34_5 : ∀ u, bothCovered 34 ThreeLimb.wide34 (chunkIndex 5 u) = true :=
  by decide +kernel

private theorem row34_6 : ∀ u, bothCovered 34 ThreeLimb.wide34 (chunkIndex 6 u) = true :=
  by decide +kernel

private theorem row34_7 : ∀ u, bothCovered 34 ThreeLimb.wide34 (chunkIndex 7 u) = true :=
  by decide +kernel

theorem covered34 : ∀ t : Fin 128, bothCovered 34 ThreeLimb.wide34 t = true :=
  coverChunks (fun t => bothCovered 34 ThreeLimb.wide34 t = true)
    row34_0 row34_1 row34_2 row34_3 row34_4 row34_5 row34_6 row34_7

private theorem row35_0 : ∀ u, bothCovered 35 ThreeLimb.wide35 (chunkIndex 0 u) = true :=
  by decide +kernel

private theorem row35_1 : ∀ u, bothCovered 35 ThreeLimb.wide35 (chunkIndex 1 u) = true :=
  by decide +kernel

private theorem row35_2 : ∀ u, bothCovered 35 ThreeLimb.wide35 (chunkIndex 2 u) = true :=
  by decide +kernel

private theorem row35_3 : ∀ u, bothCovered 35 ThreeLimb.wide35 (chunkIndex 3 u) = true :=
  by decide +kernel

private theorem row35_4 : ∀ u, bothCovered 35 ThreeLimb.wide35 (chunkIndex 4 u) = true :=
  by decide +kernel

private theorem row35_5 : ∀ u, bothCovered 35 ThreeLimb.wide35 (chunkIndex 5 u) = true :=
  by decide +kernel

private theorem row35_6 : ∀ u, bothCovered 35 ThreeLimb.wide35 (chunkIndex 6 u) = true :=
  by decide +kernel

private theorem row35_7 : ∀ u, bothCovered 35 ThreeLimb.wide35 (chunkIndex 7 u) = true :=
  by decide +kernel

theorem covered35 : ∀ t : Fin 128, bothCovered 35 ThreeLimb.wide35 t = true :=
  coverChunks (fun t => bothCovered 35 ThreeLimb.wide35 t = true)
    row35_0 row35_1 row35_2 row35_3 row35_4 row35_5 row35_6 row35_7

end Seven.PentagonUnion.Overlap
