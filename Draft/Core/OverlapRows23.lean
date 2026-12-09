module

public import Draft.Core.OverlapProducts
public import Draft.Core.PentLimbWide23

@[expose] public section

/-! Coverage by the 21 hub products for both port layouts. -/

namespace Seven.PentagonUnion.Overlap

set_option maxRecDepth 16000

private theorem row92_0 : ∀ u, bothCovered 92 ThreeLimb.wide92 (chunkIndex 0 u) = true :=
  by decide +kernel

private theorem row92_1 : ∀ u, bothCovered 92 ThreeLimb.wide92 (chunkIndex 1 u) = true :=
  by decide +kernel

private theorem row92_2 : ∀ u, bothCovered 92 ThreeLimb.wide92 (chunkIndex 2 u) = true :=
  by decide +kernel

private theorem row92_3 : ∀ u, bothCovered 92 ThreeLimb.wide92 (chunkIndex 3 u) = true :=
  by decide +kernel

private theorem row92_4 : ∀ u, bothCovered 92 ThreeLimb.wide92 (chunkIndex 4 u) = true :=
  by decide +kernel

private theorem row92_5 : ∀ u, bothCovered 92 ThreeLimb.wide92 (chunkIndex 5 u) = true :=
  by decide +kernel

private theorem row92_6 : ∀ u, bothCovered 92 ThreeLimb.wide92 (chunkIndex 6 u) = true :=
  by decide +kernel

private theorem row92_7 : ∀ u, bothCovered 92 ThreeLimb.wide92 (chunkIndex 7 u) = true :=
  by decide +kernel

theorem covered92 : ∀ t : Fin 128, bothCovered 92 ThreeLimb.wide92 t = true :=
  coverChunks (fun t => bothCovered 92 ThreeLimb.wide92 t = true)
    row92_0 row92_1 row92_2 row92_3 row92_4 row92_5 row92_6 row92_7

private theorem row93_0 : ∀ u, bothCovered 93 ThreeLimb.wide93 (chunkIndex 0 u) = true :=
  by decide +kernel

private theorem row93_1 : ∀ u, bothCovered 93 ThreeLimb.wide93 (chunkIndex 1 u) = true :=
  by decide +kernel

private theorem row93_2 : ∀ u, bothCovered 93 ThreeLimb.wide93 (chunkIndex 2 u) = true :=
  by decide +kernel

private theorem row93_3 : ∀ u, bothCovered 93 ThreeLimb.wide93 (chunkIndex 3 u) = true :=
  by decide +kernel

private theorem row93_4 : ∀ u, bothCovered 93 ThreeLimb.wide93 (chunkIndex 4 u) = true :=
  by decide +kernel

private theorem row93_5 : ∀ u, bothCovered 93 ThreeLimb.wide93 (chunkIndex 5 u) = true :=
  by decide +kernel

private theorem row93_6 : ∀ u, bothCovered 93 ThreeLimb.wide93 (chunkIndex 6 u) = true :=
  by decide +kernel

private theorem row93_7 : ∀ u, bothCovered 93 ThreeLimb.wide93 (chunkIndex 7 u) = true :=
  by decide +kernel

theorem covered93 : ∀ t : Fin 128, bothCovered 93 ThreeLimb.wide93 t = true :=
  coverChunks (fun t => bothCovered 93 ThreeLimb.wide93 t = true)
    row93_0 row93_1 row93_2 row93_3 row93_4 row93_5 row93_6 row93_7

private theorem row94_0 : ∀ u, bothCovered 94 ThreeLimb.wide94 (chunkIndex 0 u) = true :=
  by decide +kernel

private theorem row94_1 : ∀ u, bothCovered 94 ThreeLimb.wide94 (chunkIndex 1 u) = true :=
  by decide +kernel

private theorem row94_2 : ∀ u, bothCovered 94 ThreeLimb.wide94 (chunkIndex 2 u) = true :=
  by decide +kernel

private theorem row94_3 : ∀ u, bothCovered 94 ThreeLimb.wide94 (chunkIndex 3 u) = true :=
  by decide +kernel

private theorem row94_4 : ∀ u, bothCovered 94 ThreeLimb.wide94 (chunkIndex 4 u) = true :=
  by decide +kernel

private theorem row94_5 : ∀ u, bothCovered 94 ThreeLimb.wide94 (chunkIndex 5 u) = true :=
  by decide +kernel

private theorem row94_6 : ∀ u, bothCovered 94 ThreeLimb.wide94 (chunkIndex 6 u) = true :=
  by decide +kernel

private theorem row94_7 : ∀ u, bothCovered 94 ThreeLimb.wide94 (chunkIndex 7 u) = true :=
  by decide +kernel

theorem covered94 : ∀ t : Fin 128, bothCovered 94 ThreeLimb.wide94 t = true :=
  coverChunks (fun t => bothCovered 94 ThreeLimb.wide94 t = true)
    row94_0 row94_1 row94_2 row94_3 row94_4 row94_5 row94_6 row94_7

private theorem row95_0 : ∀ u, bothCovered 95 ThreeLimb.wide95 (chunkIndex 0 u) = true :=
  by decide +kernel

private theorem row95_1 : ∀ u, bothCovered 95 ThreeLimb.wide95 (chunkIndex 1 u) = true :=
  by decide +kernel

private theorem row95_2 : ∀ u, bothCovered 95 ThreeLimb.wide95 (chunkIndex 2 u) = true :=
  by decide +kernel

private theorem row95_3 : ∀ u, bothCovered 95 ThreeLimb.wide95 (chunkIndex 3 u) = true :=
  by decide +kernel

private theorem row95_4 : ∀ u, bothCovered 95 ThreeLimb.wide95 (chunkIndex 4 u) = true :=
  by decide +kernel

private theorem row95_5 : ∀ u, bothCovered 95 ThreeLimb.wide95 (chunkIndex 5 u) = true :=
  by decide +kernel

private theorem row95_6 : ∀ u, bothCovered 95 ThreeLimb.wide95 (chunkIndex 6 u) = true :=
  by decide +kernel

private theorem row95_7 : ∀ u, bothCovered 95 ThreeLimb.wide95 (chunkIndex 7 u) = true :=
  by decide +kernel

theorem covered95 : ∀ t : Fin 128, bothCovered 95 ThreeLimb.wide95 t = true :=
  coverChunks (fun t => bothCovered 95 ThreeLimb.wide95 t = true)
    row95_0 row95_1 row95_2 row95_3 row95_4 row95_5 row95_6 row95_7

end Seven.PentagonUnion.Overlap
