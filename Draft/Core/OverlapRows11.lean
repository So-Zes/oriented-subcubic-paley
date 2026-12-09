module

public import Draft.Core.OverlapProducts
public import Draft.Core.PentLimbWide11

@[expose] public section

/-! Coverage by the 21 hub products for both port layouts. -/

namespace Seven.PentagonUnion.Overlap

set_option maxRecDepth 16000

private theorem row44_0 : ∀ u, bothCovered 44 ThreeLimb.wide44 (chunkIndex 0 u) = true :=
  by decide +kernel

private theorem row44_1 : ∀ u, bothCovered 44 ThreeLimb.wide44 (chunkIndex 1 u) = true :=
  by decide +kernel

private theorem row44_2 : ∀ u, bothCovered 44 ThreeLimb.wide44 (chunkIndex 2 u) = true :=
  by decide +kernel

private theorem row44_3 : ∀ u, bothCovered 44 ThreeLimb.wide44 (chunkIndex 3 u) = true :=
  by decide +kernel

private theorem row44_4 : ∀ u, bothCovered 44 ThreeLimb.wide44 (chunkIndex 4 u) = true :=
  by decide +kernel

private theorem row44_5 : ∀ u, bothCovered 44 ThreeLimb.wide44 (chunkIndex 5 u) = true :=
  by decide +kernel

private theorem row44_6 : ∀ u, bothCovered 44 ThreeLimb.wide44 (chunkIndex 6 u) = true :=
  by decide +kernel

private theorem row44_7 : ∀ u, bothCovered 44 ThreeLimb.wide44 (chunkIndex 7 u) = true :=
  by decide +kernel

theorem covered44 : ∀ t : Fin 128, bothCovered 44 ThreeLimb.wide44 t = true :=
  coverChunks (fun t => bothCovered 44 ThreeLimb.wide44 t = true)
    row44_0 row44_1 row44_2 row44_3 row44_4 row44_5 row44_6 row44_7

private theorem row45_0 : ∀ u, bothCovered 45 ThreeLimb.wide45 (chunkIndex 0 u) = true :=
  by decide +kernel

private theorem row45_1 : ∀ u, bothCovered 45 ThreeLimb.wide45 (chunkIndex 1 u) = true :=
  by decide +kernel

private theorem row45_2 : ∀ u, bothCovered 45 ThreeLimb.wide45 (chunkIndex 2 u) = true :=
  by decide +kernel

private theorem row45_3 : ∀ u, bothCovered 45 ThreeLimb.wide45 (chunkIndex 3 u) = true :=
  by decide +kernel

private theorem row45_4 : ∀ u, bothCovered 45 ThreeLimb.wide45 (chunkIndex 4 u) = true :=
  by decide +kernel

private theorem row45_5 : ∀ u, bothCovered 45 ThreeLimb.wide45 (chunkIndex 5 u) = true :=
  by decide +kernel

private theorem row45_6 : ∀ u, bothCovered 45 ThreeLimb.wide45 (chunkIndex 6 u) = true :=
  by decide +kernel

private theorem row45_7 : ∀ u, bothCovered 45 ThreeLimb.wide45 (chunkIndex 7 u) = true :=
  by decide +kernel

theorem covered45 : ∀ t : Fin 128, bothCovered 45 ThreeLimb.wide45 t = true :=
  coverChunks (fun t => bothCovered 45 ThreeLimb.wide45 t = true)
    row45_0 row45_1 row45_2 row45_3 row45_4 row45_5 row45_6 row45_7

private theorem row46_0 : ∀ u, bothCovered 46 ThreeLimb.wide46 (chunkIndex 0 u) = true :=
  by decide +kernel

private theorem row46_1 : ∀ u, bothCovered 46 ThreeLimb.wide46 (chunkIndex 1 u) = true :=
  by decide +kernel

private theorem row46_2 : ∀ u, bothCovered 46 ThreeLimb.wide46 (chunkIndex 2 u) = true :=
  by decide +kernel

private theorem row46_3 : ∀ u, bothCovered 46 ThreeLimb.wide46 (chunkIndex 3 u) = true :=
  by decide +kernel

private theorem row46_4 : ∀ u, bothCovered 46 ThreeLimb.wide46 (chunkIndex 4 u) = true :=
  by decide +kernel

private theorem row46_5 : ∀ u, bothCovered 46 ThreeLimb.wide46 (chunkIndex 5 u) = true :=
  by decide +kernel

private theorem row46_6 : ∀ u, bothCovered 46 ThreeLimb.wide46 (chunkIndex 6 u) = true :=
  by decide +kernel

private theorem row46_7 : ∀ u, bothCovered 46 ThreeLimb.wide46 (chunkIndex 7 u) = true :=
  by decide +kernel

theorem covered46 : ∀ t : Fin 128, bothCovered 46 ThreeLimb.wide46 t = true :=
  coverChunks (fun t => bothCovered 46 ThreeLimb.wide46 t = true)
    row46_0 row46_1 row46_2 row46_3 row46_4 row46_5 row46_6 row46_7

private theorem row47_0 : ∀ u, bothCovered 47 ThreeLimb.wide47 (chunkIndex 0 u) = true :=
  by decide +kernel

private theorem row47_1 : ∀ u, bothCovered 47 ThreeLimb.wide47 (chunkIndex 1 u) = true :=
  by decide +kernel

private theorem row47_2 : ∀ u, bothCovered 47 ThreeLimb.wide47 (chunkIndex 2 u) = true :=
  by decide +kernel

private theorem row47_3 : ∀ u, bothCovered 47 ThreeLimb.wide47 (chunkIndex 3 u) = true :=
  by decide +kernel

private theorem row47_4 : ∀ u, bothCovered 47 ThreeLimb.wide47 (chunkIndex 4 u) = true :=
  by decide +kernel

private theorem row47_5 : ∀ u, bothCovered 47 ThreeLimb.wide47 (chunkIndex 5 u) = true :=
  by decide +kernel

private theorem row47_6 : ∀ u, bothCovered 47 ThreeLimb.wide47 (chunkIndex 6 u) = true :=
  by decide +kernel

private theorem row47_7 : ∀ u, bothCovered 47 ThreeLimb.wide47 (chunkIndex 7 u) = true :=
  by decide +kernel

theorem covered47 : ∀ t : Fin 128, bothCovered 47 ThreeLimb.wide47 t = true :=
  coverChunks (fun t => bothCovered 47 ThreeLimb.wide47 t = true)
    row47_0 row47_1 row47_2 row47_3 row47_4 row47_5 row47_6 row47_7

end Seven.PentagonUnion.Overlap
