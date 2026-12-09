module

public import Draft.Core.OverlapProducts
public import Draft.Core.PentLimbWide5

@[expose] public section

/-! Coverage by the 21 hub products for both port layouts. -/

namespace Seven.PentagonUnion.Overlap

set_option maxRecDepth 16000

private theorem row20_0 : ∀ u, bothCovered 20 ThreeLimb.wide20 (chunkIndex 0 u) = true :=
  by decide +kernel

private theorem row20_1 : ∀ u, bothCovered 20 ThreeLimb.wide20 (chunkIndex 1 u) = true :=
  by decide +kernel

private theorem row20_2 : ∀ u, bothCovered 20 ThreeLimb.wide20 (chunkIndex 2 u) = true :=
  by decide +kernel

private theorem row20_3 : ∀ u, bothCovered 20 ThreeLimb.wide20 (chunkIndex 3 u) = true :=
  by decide +kernel

private theorem row20_4 : ∀ u, bothCovered 20 ThreeLimb.wide20 (chunkIndex 4 u) = true :=
  by decide +kernel

private theorem row20_5 : ∀ u, bothCovered 20 ThreeLimb.wide20 (chunkIndex 5 u) = true :=
  by decide +kernel

private theorem row20_6 : ∀ u, bothCovered 20 ThreeLimb.wide20 (chunkIndex 6 u) = true :=
  by decide +kernel

private theorem row20_7 : ∀ u, bothCovered 20 ThreeLimb.wide20 (chunkIndex 7 u) = true :=
  by decide +kernel

theorem covered20 : ∀ t : Fin 128, bothCovered 20 ThreeLimb.wide20 t = true :=
  coverChunks (fun t => bothCovered 20 ThreeLimb.wide20 t = true)
    row20_0 row20_1 row20_2 row20_3 row20_4 row20_5 row20_6 row20_7

private theorem row21_0 : ∀ u, bothCovered 21 ThreeLimb.wide21 (chunkIndex 0 u) = true :=
  by decide +kernel

private theorem row21_1 : ∀ u, bothCovered 21 ThreeLimb.wide21 (chunkIndex 1 u) = true :=
  by decide +kernel

private theorem row21_2 : ∀ u, bothCovered 21 ThreeLimb.wide21 (chunkIndex 2 u) = true :=
  by decide +kernel

private theorem row21_3 : ∀ u, bothCovered 21 ThreeLimb.wide21 (chunkIndex 3 u) = true :=
  by decide +kernel

private theorem row21_4 : ∀ u, bothCovered 21 ThreeLimb.wide21 (chunkIndex 4 u) = true :=
  by decide +kernel

private theorem row21_5 : ∀ u, bothCovered 21 ThreeLimb.wide21 (chunkIndex 5 u) = true :=
  by decide +kernel

private theorem row21_6 : ∀ u, bothCovered 21 ThreeLimb.wide21 (chunkIndex 6 u) = true :=
  by decide +kernel

private theorem row21_7 : ∀ u, bothCovered 21 ThreeLimb.wide21 (chunkIndex 7 u) = true :=
  by decide +kernel

theorem covered21 : ∀ t : Fin 128, bothCovered 21 ThreeLimb.wide21 t = true :=
  coverChunks (fun t => bothCovered 21 ThreeLimb.wide21 t = true)
    row21_0 row21_1 row21_2 row21_3 row21_4 row21_5 row21_6 row21_7

private theorem row22_0 : ∀ u, bothCovered 22 ThreeLimb.wide22 (chunkIndex 0 u) = true :=
  by decide +kernel

private theorem row22_1 : ∀ u, bothCovered 22 ThreeLimb.wide22 (chunkIndex 1 u) = true :=
  by decide +kernel

private theorem row22_2 : ∀ u, bothCovered 22 ThreeLimb.wide22 (chunkIndex 2 u) = true :=
  by decide +kernel

private theorem row22_3 : ∀ u, bothCovered 22 ThreeLimb.wide22 (chunkIndex 3 u) = true :=
  by decide +kernel

private theorem row22_4 : ∀ u, bothCovered 22 ThreeLimb.wide22 (chunkIndex 4 u) = true :=
  by decide +kernel

private theorem row22_5 : ∀ u, bothCovered 22 ThreeLimb.wide22 (chunkIndex 5 u) = true :=
  by decide +kernel

private theorem row22_6 : ∀ u, bothCovered 22 ThreeLimb.wide22 (chunkIndex 6 u) = true :=
  by decide +kernel

private theorem row22_7 : ∀ u, bothCovered 22 ThreeLimb.wide22 (chunkIndex 7 u) = true :=
  by decide +kernel

theorem covered22 : ∀ t : Fin 128, bothCovered 22 ThreeLimb.wide22 t = true :=
  coverChunks (fun t => bothCovered 22 ThreeLimb.wide22 t = true)
    row22_0 row22_1 row22_2 row22_3 row22_4 row22_5 row22_6 row22_7

private theorem row23_0 : ∀ u, bothCovered 23 ThreeLimb.wide23 (chunkIndex 0 u) = true :=
  by decide +kernel

private theorem row23_1 : ∀ u, bothCovered 23 ThreeLimb.wide23 (chunkIndex 1 u) = true :=
  by decide +kernel

private theorem row23_2 : ∀ u, bothCovered 23 ThreeLimb.wide23 (chunkIndex 2 u) = true :=
  by decide +kernel

private theorem row23_3 : ∀ u, bothCovered 23 ThreeLimb.wide23 (chunkIndex 3 u) = true :=
  by decide +kernel

private theorem row23_4 : ∀ u, bothCovered 23 ThreeLimb.wide23 (chunkIndex 4 u) = true :=
  by decide +kernel

private theorem row23_5 : ∀ u, bothCovered 23 ThreeLimb.wide23 (chunkIndex 5 u) = true :=
  by decide +kernel

private theorem row23_6 : ∀ u, bothCovered 23 ThreeLimb.wide23 (chunkIndex 6 u) = true :=
  by decide +kernel

private theorem row23_7 : ∀ u, bothCovered 23 ThreeLimb.wide23 (chunkIndex 7 u) = true :=
  by decide +kernel

theorem covered23 : ∀ t : Fin 128, bothCovered 23 ThreeLimb.wide23 t = true :=
  coverChunks (fun t => bothCovered 23 ThreeLimb.wide23 t = true)
    row23_0 row23_1 row23_2 row23_3 row23_4 row23_5 row23_6 row23_7

end Seven.PentagonUnion.Overlap
