module

public import Draft.Core.OverlapProducts
public import Draft.Core.PentLimbWide9

@[expose] public section

/-! Coverage by the 21 hub products for both port layouts. -/

namespace Seven.PentagonUnion.Overlap

set_option maxRecDepth 16000

private theorem row36_0 : ∀ u, bothCovered 36 ThreeLimb.wide36 (chunkIndex 0 u) = true :=
  by decide +kernel

private theorem row36_1 : ∀ u, bothCovered 36 ThreeLimb.wide36 (chunkIndex 1 u) = true :=
  by decide +kernel

private theorem row36_2 : ∀ u, bothCovered 36 ThreeLimb.wide36 (chunkIndex 2 u) = true :=
  by decide +kernel

private theorem row36_3 : ∀ u, bothCovered 36 ThreeLimb.wide36 (chunkIndex 3 u) = true :=
  by decide +kernel

private theorem row36_4 : ∀ u, bothCovered 36 ThreeLimb.wide36 (chunkIndex 4 u) = true :=
  by decide +kernel

private theorem row36_5 : ∀ u, bothCovered 36 ThreeLimb.wide36 (chunkIndex 5 u) = true :=
  by decide +kernel

private theorem row36_6 : ∀ u, bothCovered 36 ThreeLimb.wide36 (chunkIndex 6 u) = true :=
  by decide +kernel

private theorem row36_7 : ∀ u, bothCovered 36 ThreeLimb.wide36 (chunkIndex 7 u) = true :=
  by decide +kernel

theorem covered36 : ∀ t : Fin 128, bothCovered 36 ThreeLimb.wide36 t = true :=
  coverChunks (fun t => bothCovered 36 ThreeLimb.wide36 t = true)
    row36_0 row36_1 row36_2 row36_3 row36_4 row36_5 row36_6 row36_7

private theorem row37_0 : ∀ u, bothCovered 37 ThreeLimb.wide37 (chunkIndex 0 u) = true :=
  by decide +kernel

private theorem row37_1 : ∀ u, bothCovered 37 ThreeLimb.wide37 (chunkIndex 1 u) = true :=
  by decide +kernel

private theorem row37_2 : ∀ u, bothCovered 37 ThreeLimb.wide37 (chunkIndex 2 u) = true :=
  by decide +kernel

private theorem row37_3 : ∀ u, bothCovered 37 ThreeLimb.wide37 (chunkIndex 3 u) = true :=
  by decide +kernel

private theorem row37_4 : ∀ u, bothCovered 37 ThreeLimb.wide37 (chunkIndex 4 u) = true :=
  by decide +kernel

private theorem row37_5 : ∀ u, bothCovered 37 ThreeLimb.wide37 (chunkIndex 5 u) = true :=
  by decide +kernel

private theorem row37_6 : ∀ u, bothCovered 37 ThreeLimb.wide37 (chunkIndex 6 u) = true :=
  by decide +kernel

private theorem row37_7 : ∀ u, bothCovered 37 ThreeLimb.wide37 (chunkIndex 7 u) = true :=
  by decide +kernel

theorem covered37 : ∀ t : Fin 128, bothCovered 37 ThreeLimb.wide37 t = true :=
  coverChunks (fun t => bothCovered 37 ThreeLimb.wide37 t = true)
    row37_0 row37_1 row37_2 row37_3 row37_4 row37_5 row37_6 row37_7

private theorem row38_0 : ∀ u, bothCovered 38 ThreeLimb.wide38 (chunkIndex 0 u) = true :=
  by decide +kernel

private theorem row38_1 : ∀ u, bothCovered 38 ThreeLimb.wide38 (chunkIndex 1 u) = true :=
  by decide +kernel

private theorem row38_2 : ∀ u, bothCovered 38 ThreeLimb.wide38 (chunkIndex 2 u) = true :=
  by decide +kernel

private theorem row38_3 : ∀ u, bothCovered 38 ThreeLimb.wide38 (chunkIndex 3 u) = true :=
  by decide +kernel

private theorem row38_4 : ∀ u, bothCovered 38 ThreeLimb.wide38 (chunkIndex 4 u) = true :=
  by decide +kernel

private theorem row38_5 : ∀ u, bothCovered 38 ThreeLimb.wide38 (chunkIndex 5 u) = true :=
  by decide +kernel

private theorem row38_6 : ∀ u, bothCovered 38 ThreeLimb.wide38 (chunkIndex 6 u) = true :=
  by decide +kernel

private theorem row38_7 : ∀ u, bothCovered 38 ThreeLimb.wide38 (chunkIndex 7 u) = true :=
  by decide +kernel

theorem covered38 : ∀ t : Fin 128, bothCovered 38 ThreeLimb.wide38 t = true :=
  coverChunks (fun t => bothCovered 38 ThreeLimb.wide38 t = true)
    row38_0 row38_1 row38_2 row38_3 row38_4 row38_5 row38_6 row38_7

private theorem row39_0 : ∀ u, bothCovered 39 ThreeLimb.wide39 (chunkIndex 0 u) = true :=
  by decide +kernel

private theorem row39_1 : ∀ u, bothCovered 39 ThreeLimb.wide39 (chunkIndex 1 u) = true :=
  by decide +kernel

private theorem row39_2 : ∀ u, bothCovered 39 ThreeLimb.wide39 (chunkIndex 2 u) = true :=
  by decide +kernel

private theorem row39_3 : ∀ u, bothCovered 39 ThreeLimb.wide39 (chunkIndex 3 u) = true :=
  by decide +kernel

private theorem row39_4 : ∀ u, bothCovered 39 ThreeLimb.wide39 (chunkIndex 4 u) = true :=
  by decide +kernel

private theorem row39_5 : ∀ u, bothCovered 39 ThreeLimb.wide39 (chunkIndex 5 u) = true :=
  by decide +kernel

private theorem row39_6 : ∀ u, bothCovered 39 ThreeLimb.wide39 (chunkIndex 6 u) = true :=
  by decide +kernel

private theorem row39_7 : ∀ u, bothCovered 39 ThreeLimb.wide39 (chunkIndex 7 u) = true :=
  by decide +kernel

theorem covered39 : ∀ t : Fin 128, bothCovered 39 ThreeLimb.wide39 t = true :=
  coverChunks (fun t => bothCovered 39 ThreeLimb.wide39 t = true)
    row39_0 row39_1 row39_2 row39_3 row39_4 row39_5 row39_6 row39_7

end Seven.PentagonUnion.Overlap
