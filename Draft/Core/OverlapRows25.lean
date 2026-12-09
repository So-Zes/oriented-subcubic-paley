module

public import Draft.Core.OverlapProducts
public import Draft.Core.PentLimbWide25

@[expose] public section

/-! Coverage by the 21 hub products for both port layouts. -/

namespace Seven.PentagonUnion.Overlap

set_option maxRecDepth 16000

private theorem row100_0 : ∀ u, bothCovered 100 ThreeLimb.wide100 (chunkIndex 0 u) = true :=
  by decide +kernel

private theorem row100_1 : ∀ u, bothCovered 100 ThreeLimb.wide100 (chunkIndex 1 u) = true :=
  by decide +kernel

private theorem row100_2 : ∀ u, bothCovered 100 ThreeLimb.wide100 (chunkIndex 2 u) = true :=
  by decide +kernel

private theorem row100_3 : ∀ u, bothCovered 100 ThreeLimb.wide100 (chunkIndex 3 u) = true :=
  by decide +kernel

private theorem row100_4 : ∀ u, bothCovered 100 ThreeLimb.wide100 (chunkIndex 4 u) = true :=
  by decide +kernel

private theorem row100_5 : ∀ u, bothCovered 100 ThreeLimb.wide100 (chunkIndex 5 u) = true :=
  by decide +kernel

private theorem row100_6 : ∀ u, bothCovered 100 ThreeLimb.wide100 (chunkIndex 6 u) = true :=
  by decide +kernel

private theorem row100_7 : ∀ u, bothCovered 100 ThreeLimb.wide100 (chunkIndex 7 u) = true :=
  by decide +kernel

theorem covered100 : ∀ t : Fin 128, bothCovered 100 ThreeLimb.wide100 t = true :=
  coverChunks (fun t => bothCovered 100 ThreeLimb.wide100 t = true)
    row100_0 row100_1 row100_2 row100_3 row100_4 row100_5 row100_6 row100_7

private theorem row101_0 : ∀ u, bothCovered 101 ThreeLimb.wide101 (chunkIndex 0 u) = true :=
  by decide +kernel

private theorem row101_1 : ∀ u, bothCovered 101 ThreeLimb.wide101 (chunkIndex 1 u) = true :=
  by decide +kernel

private theorem row101_2 : ∀ u, bothCovered 101 ThreeLimb.wide101 (chunkIndex 2 u) = true :=
  by decide +kernel

private theorem row101_3 : ∀ u, bothCovered 101 ThreeLimb.wide101 (chunkIndex 3 u) = true :=
  by decide +kernel

private theorem row101_4 : ∀ u, bothCovered 101 ThreeLimb.wide101 (chunkIndex 4 u) = true :=
  by decide +kernel

private theorem row101_5 : ∀ u, bothCovered 101 ThreeLimb.wide101 (chunkIndex 5 u) = true :=
  by decide +kernel

private theorem row101_6 : ∀ u, bothCovered 101 ThreeLimb.wide101 (chunkIndex 6 u) = true :=
  by decide +kernel

private theorem row101_7 : ∀ u, bothCovered 101 ThreeLimb.wide101 (chunkIndex 7 u) = true :=
  by decide +kernel

theorem covered101 : ∀ t : Fin 128, bothCovered 101 ThreeLimb.wide101 t = true :=
  coverChunks (fun t => bothCovered 101 ThreeLimb.wide101 t = true)
    row101_0 row101_1 row101_2 row101_3 row101_4 row101_5 row101_6 row101_7

private theorem row102_0 : ∀ u, bothCovered 102 ThreeLimb.wide102 (chunkIndex 0 u) = true :=
  by decide +kernel

private theorem row102_1 : ∀ u, bothCovered 102 ThreeLimb.wide102 (chunkIndex 1 u) = true :=
  by decide +kernel

private theorem row102_2 : ∀ u, bothCovered 102 ThreeLimb.wide102 (chunkIndex 2 u) = true :=
  by decide +kernel

private theorem row102_3 : ∀ u, bothCovered 102 ThreeLimb.wide102 (chunkIndex 3 u) = true :=
  by decide +kernel

private theorem row102_4 : ∀ u, bothCovered 102 ThreeLimb.wide102 (chunkIndex 4 u) = true :=
  by decide +kernel

private theorem row102_5 : ∀ u, bothCovered 102 ThreeLimb.wide102 (chunkIndex 5 u) = true :=
  by decide +kernel

private theorem row102_6 : ∀ u, bothCovered 102 ThreeLimb.wide102 (chunkIndex 6 u) = true :=
  by decide +kernel

private theorem row102_7 : ∀ u, bothCovered 102 ThreeLimb.wide102 (chunkIndex 7 u) = true :=
  by decide +kernel

theorem covered102 : ∀ t : Fin 128, bothCovered 102 ThreeLimb.wide102 t = true :=
  coverChunks (fun t => bothCovered 102 ThreeLimb.wide102 t = true)
    row102_0 row102_1 row102_2 row102_3 row102_4 row102_5 row102_6 row102_7

private theorem row103_0 : ∀ u, bothCovered 103 ThreeLimb.wide103 (chunkIndex 0 u) = true :=
  by decide +kernel

private theorem row103_1 : ∀ u, bothCovered 103 ThreeLimb.wide103 (chunkIndex 1 u) = true :=
  by decide +kernel

private theorem row103_2 : ∀ u, bothCovered 103 ThreeLimb.wide103 (chunkIndex 2 u) = true :=
  by decide +kernel

private theorem row103_3 : ∀ u, bothCovered 103 ThreeLimb.wide103 (chunkIndex 3 u) = true :=
  by decide +kernel

private theorem row103_4 : ∀ u, bothCovered 103 ThreeLimb.wide103 (chunkIndex 4 u) = true :=
  by decide +kernel

private theorem row103_5 : ∀ u, bothCovered 103 ThreeLimb.wide103 (chunkIndex 5 u) = true :=
  by decide +kernel

private theorem row103_6 : ∀ u, bothCovered 103 ThreeLimb.wide103 (chunkIndex 6 u) = true :=
  by decide +kernel

private theorem row103_7 : ∀ u, bothCovered 103 ThreeLimb.wide103 (chunkIndex 7 u) = true :=
  by decide +kernel

theorem covered103 : ∀ t : Fin 128, bothCovered 103 ThreeLimb.wide103 t = true :=
  coverChunks (fun t => bothCovered 103 ThreeLimb.wide103 t = true)
    row103_0 row103_1 row103_2 row103_3 row103_4 row103_5 row103_6 row103_7

end Seven.PentagonUnion.Overlap
