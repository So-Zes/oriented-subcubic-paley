module

public import Draft.Core.OverlapProducts
public import Draft.Core.PentLimbWide24

@[expose] public section

/-! Coverage by the 21 hub products for both port layouts. -/

namespace Seven.PentagonUnion.Overlap

set_option maxRecDepth 16000

private theorem row96_0 : ∀ u, bothCovered 96 ThreeLimb.wide96 (chunkIndex 0 u) = true :=
  by decide +kernel

private theorem row96_1 : ∀ u, bothCovered 96 ThreeLimb.wide96 (chunkIndex 1 u) = true :=
  by decide +kernel

private theorem row96_2 : ∀ u, bothCovered 96 ThreeLimb.wide96 (chunkIndex 2 u) = true :=
  by decide +kernel

private theorem row96_3 : ∀ u, bothCovered 96 ThreeLimb.wide96 (chunkIndex 3 u) = true :=
  by decide +kernel

private theorem row96_4 : ∀ u, bothCovered 96 ThreeLimb.wide96 (chunkIndex 4 u) = true :=
  by decide +kernel

private theorem row96_5 : ∀ u, bothCovered 96 ThreeLimb.wide96 (chunkIndex 5 u) = true :=
  by decide +kernel

private theorem row96_6 : ∀ u, bothCovered 96 ThreeLimb.wide96 (chunkIndex 6 u) = true :=
  by decide +kernel

private theorem row96_7 : ∀ u, bothCovered 96 ThreeLimb.wide96 (chunkIndex 7 u) = true :=
  by decide +kernel

theorem covered96 : ∀ t : Fin 128, bothCovered 96 ThreeLimb.wide96 t = true :=
  coverChunks (fun t => bothCovered 96 ThreeLimb.wide96 t = true)
    row96_0 row96_1 row96_2 row96_3 row96_4 row96_5 row96_6 row96_7

private theorem row97_0 : ∀ u, bothCovered 97 ThreeLimb.wide97 (chunkIndex 0 u) = true :=
  by decide +kernel

private theorem row97_1 : ∀ u, bothCovered 97 ThreeLimb.wide97 (chunkIndex 1 u) = true :=
  by decide +kernel

private theorem row97_2 : ∀ u, bothCovered 97 ThreeLimb.wide97 (chunkIndex 2 u) = true :=
  by decide +kernel

private theorem row97_3 : ∀ u, bothCovered 97 ThreeLimb.wide97 (chunkIndex 3 u) = true :=
  by decide +kernel

private theorem row97_4 : ∀ u, bothCovered 97 ThreeLimb.wide97 (chunkIndex 4 u) = true :=
  by decide +kernel

private theorem row97_5 : ∀ u, bothCovered 97 ThreeLimb.wide97 (chunkIndex 5 u) = true :=
  by decide +kernel

private theorem row97_6 : ∀ u, bothCovered 97 ThreeLimb.wide97 (chunkIndex 6 u) = true :=
  by decide +kernel

private theorem row97_7 : ∀ u, bothCovered 97 ThreeLimb.wide97 (chunkIndex 7 u) = true :=
  by decide +kernel

theorem covered97 : ∀ t : Fin 128, bothCovered 97 ThreeLimb.wide97 t = true :=
  coverChunks (fun t => bothCovered 97 ThreeLimb.wide97 t = true)
    row97_0 row97_1 row97_2 row97_3 row97_4 row97_5 row97_6 row97_7

private theorem row98_0 : ∀ u, bothCovered 98 ThreeLimb.wide98 (chunkIndex 0 u) = true :=
  by decide +kernel

private theorem row98_1 : ∀ u, bothCovered 98 ThreeLimb.wide98 (chunkIndex 1 u) = true :=
  by decide +kernel

private theorem row98_2 : ∀ u, bothCovered 98 ThreeLimb.wide98 (chunkIndex 2 u) = true :=
  by decide +kernel

private theorem row98_3 : ∀ u, bothCovered 98 ThreeLimb.wide98 (chunkIndex 3 u) = true :=
  by decide +kernel

private theorem row98_4 : ∀ u, bothCovered 98 ThreeLimb.wide98 (chunkIndex 4 u) = true :=
  by decide +kernel

private theorem row98_5 : ∀ u, bothCovered 98 ThreeLimb.wide98 (chunkIndex 5 u) = true :=
  by decide +kernel

private theorem row98_6 : ∀ u, bothCovered 98 ThreeLimb.wide98 (chunkIndex 6 u) = true :=
  by decide +kernel

private theorem row98_7 : ∀ u, bothCovered 98 ThreeLimb.wide98 (chunkIndex 7 u) = true :=
  by decide +kernel

theorem covered98 : ∀ t : Fin 128, bothCovered 98 ThreeLimb.wide98 t = true :=
  coverChunks (fun t => bothCovered 98 ThreeLimb.wide98 t = true)
    row98_0 row98_1 row98_2 row98_3 row98_4 row98_5 row98_6 row98_7

private theorem row99_0 : ∀ u, bothCovered 99 ThreeLimb.wide99 (chunkIndex 0 u) = true :=
  by decide +kernel

private theorem row99_1 : ∀ u, bothCovered 99 ThreeLimb.wide99 (chunkIndex 1 u) = true :=
  by decide +kernel

private theorem row99_2 : ∀ u, bothCovered 99 ThreeLimb.wide99 (chunkIndex 2 u) = true :=
  by decide +kernel

private theorem row99_3 : ∀ u, bothCovered 99 ThreeLimb.wide99 (chunkIndex 3 u) = true :=
  by decide +kernel

private theorem row99_4 : ∀ u, bothCovered 99 ThreeLimb.wide99 (chunkIndex 4 u) = true :=
  by decide +kernel

private theorem row99_5 : ∀ u, bothCovered 99 ThreeLimb.wide99 (chunkIndex 5 u) = true :=
  by decide +kernel

private theorem row99_6 : ∀ u, bothCovered 99 ThreeLimb.wide99 (chunkIndex 6 u) = true :=
  by decide +kernel

private theorem row99_7 : ∀ u, bothCovered 99 ThreeLimb.wide99 (chunkIndex 7 u) = true :=
  by decide +kernel

theorem covered99 : ∀ t : Fin 128, bothCovered 99 ThreeLimb.wide99 t = true :=
  coverChunks (fun t => bothCovered 99 ThreeLimb.wide99 t = true)
    row99_0 row99_1 row99_2 row99_3 row99_4 row99_5 row99_6 row99_7

end Seven.PentagonUnion.Overlap
