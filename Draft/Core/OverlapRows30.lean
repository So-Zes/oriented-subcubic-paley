module

public import Draft.Core.OverlapProducts
public import Draft.Core.PentLimbWide30

@[expose] public section

/-! Coverage by the 21 hub products for both port layouts. -/

namespace Seven.PentagonUnion.Overlap

set_option maxRecDepth 16000

private theorem row120_0 : ∀ u, bothCovered 120 ThreeLimb.wide120 (chunkIndex 0 u) = true :=
  by decide +kernel

private theorem row120_1 : ∀ u, bothCovered 120 ThreeLimb.wide120 (chunkIndex 1 u) = true :=
  by decide +kernel

private theorem row120_2 : ∀ u, bothCovered 120 ThreeLimb.wide120 (chunkIndex 2 u) = true :=
  by decide +kernel

private theorem row120_3 : ∀ u, bothCovered 120 ThreeLimb.wide120 (chunkIndex 3 u) = true :=
  by decide +kernel

private theorem row120_4 : ∀ u, bothCovered 120 ThreeLimb.wide120 (chunkIndex 4 u) = true :=
  by decide +kernel

private theorem row120_5 : ∀ u, bothCovered 120 ThreeLimb.wide120 (chunkIndex 5 u) = true :=
  by decide +kernel

private theorem row120_6 : ∀ u, bothCovered 120 ThreeLimb.wide120 (chunkIndex 6 u) = true :=
  by decide +kernel

private theorem row120_7 : ∀ u, bothCovered 120 ThreeLimb.wide120 (chunkIndex 7 u) = true :=
  by decide +kernel

theorem covered120 : ∀ t : Fin 128, bothCovered 120 ThreeLimb.wide120 t = true :=
  coverChunks (fun t => bothCovered 120 ThreeLimb.wide120 t = true)
    row120_0 row120_1 row120_2 row120_3 row120_4 row120_5 row120_6 row120_7

private theorem row121_0 : ∀ u, bothCovered 121 ThreeLimb.wide121 (chunkIndex 0 u) = true :=
  by decide +kernel

private theorem row121_1 : ∀ u, bothCovered 121 ThreeLimb.wide121 (chunkIndex 1 u) = true :=
  by decide +kernel

private theorem row121_2 : ∀ u, bothCovered 121 ThreeLimb.wide121 (chunkIndex 2 u) = true :=
  by decide +kernel

private theorem row121_3 : ∀ u, bothCovered 121 ThreeLimb.wide121 (chunkIndex 3 u) = true :=
  by decide +kernel

private theorem row121_4 : ∀ u, bothCovered 121 ThreeLimb.wide121 (chunkIndex 4 u) = true :=
  by decide +kernel

private theorem row121_5 : ∀ u, bothCovered 121 ThreeLimb.wide121 (chunkIndex 5 u) = true :=
  by decide +kernel

private theorem row121_6 : ∀ u, bothCovered 121 ThreeLimb.wide121 (chunkIndex 6 u) = true :=
  by decide +kernel

private theorem row121_7 : ∀ u, bothCovered 121 ThreeLimb.wide121 (chunkIndex 7 u) = true :=
  by decide +kernel

theorem covered121 : ∀ t : Fin 128, bothCovered 121 ThreeLimb.wide121 t = true :=
  coverChunks (fun t => bothCovered 121 ThreeLimb.wide121 t = true)
    row121_0 row121_1 row121_2 row121_3 row121_4 row121_5 row121_6 row121_7

private theorem row122_0 : ∀ u, bothCovered 122 ThreeLimb.wide122 (chunkIndex 0 u) = true :=
  by decide +kernel

private theorem row122_1 : ∀ u, bothCovered 122 ThreeLimb.wide122 (chunkIndex 1 u) = true :=
  by decide +kernel

private theorem row122_2 : ∀ u, bothCovered 122 ThreeLimb.wide122 (chunkIndex 2 u) = true :=
  by decide +kernel

private theorem row122_3 : ∀ u, bothCovered 122 ThreeLimb.wide122 (chunkIndex 3 u) = true :=
  by decide +kernel

private theorem row122_4 : ∀ u, bothCovered 122 ThreeLimb.wide122 (chunkIndex 4 u) = true :=
  by decide +kernel

private theorem row122_5 : ∀ u, bothCovered 122 ThreeLimb.wide122 (chunkIndex 5 u) = true :=
  by decide +kernel

private theorem row122_6 : ∀ u, bothCovered 122 ThreeLimb.wide122 (chunkIndex 6 u) = true :=
  by decide +kernel

private theorem row122_7 : ∀ u, bothCovered 122 ThreeLimb.wide122 (chunkIndex 7 u) = true :=
  by decide +kernel

theorem covered122 : ∀ t : Fin 128, bothCovered 122 ThreeLimb.wide122 t = true :=
  coverChunks (fun t => bothCovered 122 ThreeLimb.wide122 t = true)
    row122_0 row122_1 row122_2 row122_3 row122_4 row122_5 row122_6 row122_7

private theorem row123_0 : ∀ u, bothCovered 123 ThreeLimb.wide123 (chunkIndex 0 u) = true :=
  by decide +kernel

private theorem row123_1 : ∀ u, bothCovered 123 ThreeLimb.wide123 (chunkIndex 1 u) = true :=
  by decide +kernel

private theorem row123_2 : ∀ u, bothCovered 123 ThreeLimb.wide123 (chunkIndex 2 u) = true :=
  by decide +kernel

private theorem row123_3 : ∀ u, bothCovered 123 ThreeLimb.wide123 (chunkIndex 3 u) = true :=
  by decide +kernel

private theorem row123_4 : ∀ u, bothCovered 123 ThreeLimb.wide123 (chunkIndex 4 u) = true :=
  by decide +kernel

private theorem row123_5 : ∀ u, bothCovered 123 ThreeLimb.wide123 (chunkIndex 5 u) = true :=
  by decide +kernel

private theorem row123_6 : ∀ u, bothCovered 123 ThreeLimb.wide123 (chunkIndex 6 u) = true :=
  by decide +kernel

private theorem row123_7 : ∀ u, bothCovered 123 ThreeLimb.wide123 (chunkIndex 7 u) = true :=
  by decide +kernel

theorem covered123 : ∀ t : Fin 128, bothCovered 123 ThreeLimb.wide123 t = true :=
  coverChunks (fun t => bothCovered 123 ThreeLimb.wide123 t = true)
    row123_0 row123_1 row123_2 row123_3 row123_4 row123_5 row123_6 row123_7

end Seven.PentagonUnion.Overlap
