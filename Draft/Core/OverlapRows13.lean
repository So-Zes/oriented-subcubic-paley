module

public import Draft.Core.OverlapProducts
public import Draft.Core.PentLimbWide13

@[expose] public section

/-! Coverage by the 21 hub products for both port layouts. -/

namespace Seven.PentagonUnion.Overlap

set_option maxRecDepth 16000

private theorem row52_0 : ∀ u, bothCovered 52 ThreeLimb.wide52 (chunkIndex 0 u) = true :=
  by decide +kernel

private theorem row52_1 : ∀ u, bothCovered 52 ThreeLimb.wide52 (chunkIndex 1 u) = true :=
  by decide +kernel

private theorem row52_2 : ∀ u, bothCovered 52 ThreeLimb.wide52 (chunkIndex 2 u) = true :=
  by decide +kernel

private theorem row52_3 : ∀ u, bothCovered 52 ThreeLimb.wide52 (chunkIndex 3 u) = true :=
  by decide +kernel

private theorem row52_4 : ∀ u, bothCovered 52 ThreeLimb.wide52 (chunkIndex 4 u) = true :=
  by decide +kernel

private theorem row52_5 : ∀ u, bothCovered 52 ThreeLimb.wide52 (chunkIndex 5 u) = true :=
  by decide +kernel

private theorem row52_6 : ∀ u, bothCovered 52 ThreeLimb.wide52 (chunkIndex 6 u) = true :=
  by decide +kernel

private theorem row52_7 : ∀ u, bothCovered 52 ThreeLimb.wide52 (chunkIndex 7 u) = true :=
  by decide +kernel

theorem covered52 : ∀ t : Fin 128, bothCovered 52 ThreeLimb.wide52 t = true :=
  coverChunks (fun t => bothCovered 52 ThreeLimb.wide52 t = true)
    row52_0 row52_1 row52_2 row52_3 row52_4 row52_5 row52_6 row52_7

private theorem row53_0 : ∀ u, bothCovered 53 ThreeLimb.wide53 (chunkIndex 0 u) = true :=
  by decide +kernel

private theorem row53_1 : ∀ u, bothCovered 53 ThreeLimb.wide53 (chunkIndex 1 u) = true :=
  by decide +kernel

private theorem row53_2 : ∀ u, bothCovered 53 ThreeLimb.wide53 (chunkIndex 2 u) = true :=
  by decide +kernel

private theorem row53_3 : ∀ u, bothCovered 53 ThreeLimb.wide53 (chunkIndex 3 u) = true :=
  by decide +kernel

private theorem row53_4 : ∀ u, bothCovered 53 ThreeLimb.wide53 (chunkIndex 4 u) = true :=
  by decide +kernel

private theorem row53_5 : ∀ u, bothCovered 53 ThreeLimb.wide53 (chunkIndex 5 u) = true :=
  by decide +kernel

private theorem row53_6 : ∀ u, bothCovered 53 ThreeLimb.wide53 (chunkIndex 6 u) = true :=
  by decide +kernel

private theorem row53_7 : ∀ u, bothCovered 53 ThreeLimb.wide53 (chunkIndex 7 u) = true :=
  by decide +kernel

theorem covered53 : ∀ t : Fin 128, bothCovered 53 ThreeLimb.wide53 t = true :=
  coverChunks (fun t => bothCovered 53 ThreeLimb.wide53 t = true)
    row53_0 row53_1 row53_2 row53_3 row53_4 row53_5 row53_6 row53_7

private theorem row54_0 : ∀ u, bothCovered 54 ThreeLimb.wide54 (chunkIndex 0 u) = true :=
  by decide +kernel

private theorem row54_1 : ∀ u, bothCovered 54 ThreeLimb.wide54 (chunkIndex 1 u) = true :=
  by decide +kernel

private theorem row54_2 : ∀ u, bothCovered 54 ThreeLimb.wide54 (chunkIndex 2 u) = true :=
  by decide +kernel

private theorem row54_3 : ∀ u, bothCovered 54 ThreeLimb.wide54 (chunkIndex 3 u) = true :=
  by decide +kernel

private theorem row54_4 : ∀ u, bothCovered 54 ThreeLimb.wide54 (chunkIndex 4 u) = true :=
  by decide +kernel

private theorem row54_5 : ∀ u, bothCovered 54 ThreeLimb.wide54 (chunkIndex 5 u) = true :=
  by decide +kernel

private theorem row54_6 : ∀ u, bothCovered 54 ThreeLimb.wide54 (chunkIndex 6 u) = true :=
  by decide +kernel

private theorem row54_7 : ∀ u, bothCovered 54 ThreeLimb.wide54 (chunkIndex 7 u) = true :=
  by decide +kernel

theorem covered54 : ∀ t : Fin 128, bothCovered 54 ThreeLimb.wide54 t = true :=
  coverChunks (fun t => bothCovered 54 ThreeLimb.wide54 t = true)
    row54_0 row54_1 row54_2 row54_3 row54_4 row54_5 row54_6 row54_7

private theorem row55_0 : ∀ u, bothCovered 55 ThreeLimb.wide55 (chunkIndex 0 u) = true :=
  by decide +kernel

private theorem row55_1 : ∀ u, bothCovered 55 ThreeLimb.wide55 (chunkIndex 1 u) = true :=
  by decide +kernel

private theorem row55_2 : ∀ u, bothCovered 55 ThreeLimb.wide55 (chunkIndex 2 u) = true :=
  by decide +kernel

private theorem row55_3 : ∀ u, bothCovered 55 ThreeLimb.wide55 (chunkIndex 3 u) = true :=
  by decide +kernel

private theorem row55_4 : ∀ u, bothCovered 55 ThreeLimb.wide55 (chunkIndex 4 u) = true :=
  by decide +kernel

private theorem row55_5 : ∀ u, bothCovered 55 ThreeLimb.wide55 (chunkIndex 5 u) = true :=
  by decide +kernel

private theorem row55_6 : ∀ u, bothCovered 55 ThreeLimb.wide55 (chunkIndex 6 u) = true :=
  by decide +kernel

private theorem row55_7 : ∀ u, bothCovered 55 ThreeLimb.wide55 (chunkIndex 7 u) = true :=
  by decide +kernel

theorem covered55 : ∀ t : Fin 128, bothCovered 55 ThreeLimb.wide55 t = true :=
  coverChunks (fun t => bothCovered 55 ThreeLimb.wide55 t = true)
    row55_0 row55_1 row55_2 row55_3 row55_4 row55_5 row55_6 row55_7

end Seven.PentagonUnion.Overlap
