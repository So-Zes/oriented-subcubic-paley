module

public import Draft.Core.OverlapProducts
public import Draft.Core.PentLimbWide1

@[expose] public section

/-! Coverage by the 21 hub products for both port layouts. -/

namespace Seven.PentagonUnion.Overlap

set_option maxRecDepth 16000

private theorem row4_0 : ∀ u, bothCovered 4 ThreeLimb.wide4 (chunkIndex 0 u) = true :=
  by decide +kernel

private theorem row4_1 : ∀ u, bothCovered 4 ThreeLimb.wide4 (chunkIndex 1 u) = true :=
  by decide +kernel

private theorem row4_2 : ∀ u, bothCovered 4 ThreeLimb.wide4 (chunkIndex 2 u) = true :=
  by decide +kernel

private theorem row4_3 : ∀ u, bothCovered 4 ThreeLimb.wide4 (chunkIndex 3 u) = true :=
  by decide +kernel

private theorem row4_4 : ∀ u, bothCovered 4 ThreeLimb.wide4 (chunkIndex 4 u) = true :=
  by decide +kernel

private theorem row4_5 : ∀ u, bothCovered 4 ThreeLimb.wide4 (chunkIndex 5 u) = true :=
  by decide +kernel

private theorem row4_6 : ∀ u, bothCovered 4 ThreeLimb.wide4 (chunkIndex 6 u) = true :=
  by decide +kernel

private theorem row4_7 : ∀ u, bothCovered 4 ThreeLimb.wide4 (chunkIndex 7 u) = true :=
  by decide +kernel

theorem covered4 : ∀ t : Fin 128, bothCovered 4 ThreeLimb.wide4 t = true :=
  coverChunks (fun t => bothCovered 4 ThreeLimb.wide4 t = true)
    row4_0 row4_1 row4_2 row4_3 row4_4 row4_5 row4_6 row4_7

private theorem row5_0 : ∀ u, bothCovered 5 ThreeLimb.wide5 (chunkIndex 0 u) = true :=
  by decide +kernel

private theorem row5_1 : ∀ u, bothCovered 5 ThreeLimb.wide5 (chunkIndex 1 u) = true :=
  by decide +kernel

private theorem row5_2 : ∀ u, bothCovered 5 ThreeLimb.wide5 (chunkIndex 2 u) = true :=
  by decide +kernel

private theorem row5_3 : ∀ u, bothCovered 5 ThreeLimb.wide5 (chunkIndex 3 u) = true :=
  by decide +kernel

private theorem row5_4 : ∀ u, bothCovered 5 ThreeLimb.wide5 (chunkIndex 4 u) = true :=
  by decide +kernel

private theorem row5_5 : ∀ u, bothCovered 5 ThreeLimb.wide5 (chunkIndex 5 u) = true :=
  by decide +kernel

private theorem row5_6 : ∀ u, bothCovered 5 ThreeLimb.wide5 (chunkIndex 6 u) = true :=
  by decide +kernel

private theorem row5_7 : ∀ u, bothCovered 5 ThreeLimb.wide5 (chunkIndex 7 u) = true :=
  by decide +kernel

theorem covered5 : ∀ t : Fin 128, bothCovered 5 ThreeLimb.wide5 t = true :=
  coverChunks (fun t => bothCovered 5 ThreeLimb.wide5 t = true)
    row5_0 row5_1 row5_2 row5_3 row5_4 row5_5 row5_6 row5_7

private theorem row6_0 : ∀ u, bothCovered 6 ThreeLimb.wide6 (chunkIndex 0 u) = true :=
  by decide +kernel

private theorem row6_1 : ∀ u, bothCovered 6 ThreeLimb.wide6 (chunkIndex 1 u) = true :=
  by decide +kernel

private theorem row6_2 : ∀ u, bothCovered 6 ThreeLimb.wide6 (chunkIndex 2 u) = true :=
  by decide +kernel

private theorem row6_3 : ∀ u, bothCovered 6 ThreeLimb.wide6 (chunkIndex 3 u) = true :=
  by decide +kernel

private theorem row6_4 : ∀ u, bothCovered 6 ThreeLimb.wide6 (chunkIndex 4 u) = true :=
  by decide +kernel

private theorem row6_5 : ∀ u, bothCovered 6 ThreeLimb.wide6 (chunkIndex 5 u) = true :=
  by decide +kernel

private theorem row6_6 : ∀ u, bothCovered 6 ThreeLimb.wide6 (chunkIndex 6 u) = true :=
  by decide +kernel

private theorem row6_7 : ∀ u, bothCovered 6 ThreeLimb.wide6 (chunkIndex 7 u) = true :=
  by decide +kernel

theorem covered6 : ∀ t : Fin 128, bothCovered 6 ThreeLimb.wide6 t = true :=
  coverChunks (fun t => bothCovered 6 ThreeLimb.wide6 t = true)
    row6_0 row6_1 row6_2 row6_3 row6_4 row6_5 row6_6 row6_7

private theorem row7_0 : ∀ u, bothCovered 7 ThreeLimb.wide7 (chunkIndex 0 u) = true :=
  by decide +kernel

private theorem row7_1 : ∀ u, bothCovered 7 ThreeLimb.wide7 (chunkIndex 1 u) = true :=
  by decide +kernel

private theorem row7_2 : ∀ u, bothCovered 7 ThreeLimb.wide7 (chunkIndex 2 u) = true :=
  by decide +kernel

private theorem row7_3 : ∀ u, bothCovered 7 ThreeLimb.wide7 (chunkIndex 3 u) = true :=
  by decide +kernel

private theorem row7_4 : ∀ u, bothCovered 7 ThreeLimb.wide7 (chunkIndex 4 u) = true :=
  by decide +kernel

private theorem row7_5 : ∀ u, bothCovered 7 ThreeLimb.wide7 (chunkIndex 5 u) = true :=
  by decide +kernel

private theorem row7_6 : ∀ u, bothCovered 7 ThreeLimb.wide7 (chunkIndex 6 u) = true :=
  by decide +kernel

private theorem row7_7 : ∀ u, bothCovered 7 ThreeLimb.wide7 (chunkIndex 7 u) = true :=
  by decide +kernel

theorem covered7 : ∀ t : Fin 128, bothCovered 7 ThreeLimb.wide7 t = true :=
  coverChunks (fun t => bothCovered 7 ThreeLimb.wide7 t = true)
    row7_0 row7_1 row7_2 row7_3 row7_4 row7_5 row7_6 row7_7

end Seven.PentagonUnion.Overlap
