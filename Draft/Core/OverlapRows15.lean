module

public import Draft.Core.OverlapProducts
public import Draft.Core.PentLimbWide15

@[expose] public section

/-! Coverage by the 21 hub products for both port layouts. -/

namespace Seven.PentagonUnion.Overlap

set_option maxRecDepth 16000

private theorem row60_0 : ∀ u, bothCovered 60 ThreeLimb.wide60 (chunkIndex 0 u) = true :=
  by decide +kernel

private theorem row60_1 : ∀ u, bothCovered 60 ThreeLimb.wide60 (chunkIndex 1 u) = true :=
  by decide +kernel

private theorem row60_2 : ∀ u, bothCovered 60 ThreeLimb.wide60 (chunkIndex 2 u) = true :=
  by decide +kernel

private theorem row60_3 : ∀ u, bothCovered 60 ThreeLimb.wide60 (chunkIndex 3 u) = true :=
  by decide +kernel

private theorem row60_4 : ∀ u, bothCovered 60 ThreeLimb.wide60 (chunkIndex 4 u) = true :=
  by decide +kernel

private theorem row60_5 : ∀ u, bothCovered 60 ThreeLimb.wide60 (chunkIndex 5 u) = true :=
  by decide +kernel

private theorem row60_6 : ∀ u, bothCovered 60 ThreeLimb.wide60 (chunkIndex 6 u) = true :=
  by decide +kernel

private theorem row60_7 : ∀ u, bothCovered 60 ThreeLimb.wide60 (chunkIndex 7 u) = true :=
  by decide +kernel

theorem covered60 : ∀ t : Fin 128, bothCovered 60 ThreeLimb.wide60 t = true :=
  coverChunks (fun t => bothCovered 60 ThreeLimb.wide60 t = true)
    row60_0 row60_1 row60_2 row60_3 row60_4 row60_5 row60_6 row60_7

private theorem row61_0 : ∀ u, bothCovered 61 ThreeLimb.wide61 (chunkIndex 0 u) = true :=
  by decide +kernel

private theorem row61_1 : ∀ u, bothCovered 61 ThreeLimb.wide61 (chunkIndex 1 u) = true :=
  by decide +kernel

private theorem row61_2 : ∀ u, bothCovered 61 ThreeLimb.wide61 (chunkIndex 2 u) = true :=
  by decide +kernel

private theorem row61_3 : ∀ u, bothCovered 61 ThreeLimb.wide61 (chunkIndex 3 u) = true :=
  by decide +kernel

private theorem row61_4 : ∀ u, bothCovered 61 ThreeLimb.wide61 (chunkIndex 4 u) = true :=
  by decide +kernel

private theorem row61_5 : ∀ u, bothCovered 61 ThreeLimb.wide61 (chunkIndex 5 u) = true :=
  by decide +kernel

private theorem row61_6 : ∀ u, bothCovered 61 ThreeLimb.wide61 (chunkIndex 6 u) = true :=
  by decide +kernel

private theorem row61_7 : ∀ u, bothCovered 61 ThreeLimb.wide61 (chunkIndex 7 u) = true :=
  by decide +kernel

theorem covered61 : ∀ t : Fin 128, bothCovered 61 ThreeLimb.wide61 t = true :=
  coverChunks (fun t => bothCovered 61 ThreeLimb.wide61 t = true)
    row61_0 row61_1 row61_2 row61_3 row61_4 row61_5 row61_6 row61_7

private theorem row62_0 : ∀ u, bothCovered 62 ThreeLimb.wide62 (chunkIndex 0 u) = true :=
  by decide +kernel

private theorem row62_1 : ∀ u, bothCovered 62 ThreeLimb.wide62 (chunkIndex 1 u) = true :=
  by decide +kernel

private theorem row62_2 : ∀ u, bothCovered 62 ThreeLimb.wide62 (chunkIndex 2 u) = true :=
  by decide +kernel

private theorem row62_3 : ∀ u, bothCovered 62 ThreeLimb.wide62 (chunkIndex 3 u) = true :=
  by decide +kernel

private theorem row62_4 : ∀ u, bothCovered 62 ThreeLimb.wide62 (chunkIndex 4 u) = true :=
  by decide +kernel

private theorem row62_5 : ∀ u, bothCovered 62 ThreeLimb.wide62 (chunkIndex 5 u) = true :=
  by decide +kernel

private theorem row62_6 : ∀ u, bothCovered 62 ThreeLimb.wide62 (chunkIndex 6 u) = true :=
  by decide +kernel

private theorem row62_7 : ∀ u, bothCovered 62 ThreeLimb.wide62 (chunkIndex 7 u) = true :=
  by decide +kernel

theorem covered62 : ∀ t : Fin 128, bothCovered 62 ThreeLimb.wide62 t = true :=
  coverChunks (fun t => bothCovered 62 ThreeLimb.wide62 t = true)
    row62_0 row62_1 row62_2 row62_3 row62_4 row62_5 row62_6 row62_7

private theorem row63_0 : ∀ u, bothCovered 63 ThreeLimb.wide63 (chunkIndex 0 u) = true :=
  by decide +kernel

private theorem row63_1 : ∀ u, bothCovered 63 ThreeLimb.wide63 (chunkIndex 1 u) = true :=
  by decide +kernel

private theorem row63_2 : ∀ u, bothCovered 63 ThreeLimb.wide63 (chunkIndex 2 u) = true :=
  by decide +kernel

private theorem row63_3 : ∀ u, bothCovered 63 ThreeLimb.wide63 (chunkIndex 3 u) = true :=
  by decide +kernel

private theorem row63_4 : ∀ u, bothCovered 63 ThreeLimb.wide63 (chunkIndex 4 u) = true :=
  by decide +kernel

private theorem row63_5 : ∀ u, bothCovered 63 ThreeLimb.wide63 (chunkIndex 5 u) = true :=
  by decide +kernel

private theorem row63_6 : ∀ u, bothCovered 63 ThreeLimb.wide63 (chunkIndex 6 u) = true :=
  by decide +kernel

private theorem row63_7 : ∀ u, bothCovered 63 ThreeLimb.wide63 (chunkIndex 7 u) = true :=
  by decide +kernel

theorem covered63 : ∀ t : Fin 128, bothCovered 63 ThreeLimb.wide63 t = true :=
  coverChunks (fun t => bothCovered 63 ThreeLimb.wide63 t = true)
    row63_0 row63_1 row63_2 row63_3 row63_4 row63_5 row63_6 row63_7

end Seven.PentagonUnion.Overlap
