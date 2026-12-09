module

public import Draft.Core.OverlapProducts
public import Draft.Core.PentLimbWide20

@[expose] public section

/-! Coverage by the 21 hub products for both port layouts. -/

namespace Seven.PentagonUnion.Overlap

set_option maxRecDepth 16000

private theorem row80_0 : ∀ u, bothCovered 80 ThreeLimb.wide80 (chunkIndex 0 u) = true :=
  by decide +kernel

private theorem row80_1 : ∀ u, bothCovered 80 ThreeLimb.wide80 (chunkIndex 1 u) = true :=
  by decide +kernel

private theorem row80_2 : ∀ u, bothCovered 80 ThreeLimb.wide80 (chunkIndex 2 u) = true :=
  by decide +kernel

private theorem row80_3 : ∀ u, bothCovered 80 ThreeLimb.wide80 (chunkIndex 3 u) = true :=
  by decide +kernel

private theorem row80_4 : ∀ u, bothCovered 80 ThreeLimb.wide80 (chunkIndex 4 u) = true :=
  by decide +kernel

private theorem row80_5 : ∀ u, bothCovered 80 ThreeLimb.wide80 (chunkIndex 5 u) = true :=
  by decide +kernel

private theorem row80_6 : ∀ u, bothCovered 80 ThreeLimb.wide80 (chunkIndex 6 u) = true :=
  by decide +kernel

private theorem row80_7 : ∀ u, bothCovered 80 ThreeLimb.wide80 (chunkIndex 7 u) = true :=
  by decide +kernel

theorem covered80 : ∀ t : Fin 128, bothCovered 80 ThreeLimb.wide80 t = true :=
  coverChunks (fun t => bothCovered 80 ThreeLimb.wide80 t = true)
    row80_0 row80_1 row80_2 row80_3 row80_4 row80_5 row80_6 row80_7

private theorem row81_0 : ∀ u, bothCovered 81 ThreeLimb.wide81 (chunkIndex 0 u) = true :=
  by decide +kernel

private theorem row81_1 : ∀ u, bothCovered 81 ThreeLimb.wide81 (chunkIndex 1 u) = true :=
  by decide +kernel

private theorem row81_2 : ∀ u, bothCovered 81 ThreeLimb.wide81 (chunkIndex 2 u) = true :=
  by decide +kernel

private theorem row81_3 : ∀ u, bothCovered 81 ThreeLimb.wide81 (chunkIndex 3 u) = true :=
  by decide +kernel

private theorem row81_4 : ∀ u, bothCovered 81 ThreeLimb.wide81 (chunkIndex 4 u) = true :=
  by decide +kernel

private theorem row81_5 : ∀ u, bothCovered 81 ThreeLimb.wide81 (chunkIndex 5 u) = true :=
  by decide +kernel

private theorem row81_6 : ∀ u, bothCovered 81 ThreeLimb.wide81 (chunkIndex 6 u) = true :=
  by decide +kernel

private theorem row81_7 : ∀ u, bothCovered 81 ThreeLimb.wide81 (chunkIndex 7 u) = true :=
  by decide +kernel

theorem covered81 : ∀ t : Fin 128, bothCovered 81 ThreeLimb.wide81 t = true :=
  coverChunks (fun t => bothCovered 81 ThreeLimb.wide81 t = true)
    row81_0 row81_1 row81_2 row81_3 row81_4 row81_5 row81_6 row81_7

private theorem row82_0 : ∀ u, bothCovered 82 ThreeLimb.wide82 (chunkIndex 0 u) = true :=
  by decide +kernel

private theorem row82_1 : ∀ u, bothCovered 82 ThreeLimb.wide82 (chunkIndex 1 u) = true :=
  by decide +kernel

private theorem row82_2 : ∀ u, bothCovered 82 ThreeLimb.wide82 (chunkIndex 2 u) = true :=
  by decide +kernel

private theorem row82_3 : ∀ u, bothCovered 82 ThreeLimb.wide82 (chunkIndex 3 u) = true :=
  by decide +kernel

private theorem row82_4 : ∀ u, bothCovered 82 ThreeLimb.wide82 (chunkIndex 4 u) = true :=
  by decide +kernel

private theorem row82_5 : ∀ u, bothCovered 82 ThreeLimb.wide82 (chunkIndex 5 u) = true :=
  by decide +kernel

private theorem row82_6 : ∀ u, bothCovered 82 ThreeLimb.wide82 (chunkIndex 6 u) = true :=
  by decide +kernel

private theorem row82_7 : ∀ u, bothCovered 82 ThreeLimb.wide82 (chunkIndex 7 u) = true :=
  by decide +kernel

theorem covered82 : ∀ t : Fin 128, bothCovered 82 ThreeLimb.wide82 t = true :=
  coverChunks (fun t => bothCovered 82 ThreeLimb.wide82 t = true)
    row82_0 row82_1 row82_2 row82_3 row82_4 row82_5 row82_6 row82_7

private theorem row83_0 : ∀ u, bothCovered 83 ThreeLimb.wide83 (chunkIndex 0 u) = true :=
  by decide +kernel

private theorem row83_1 : ∀ u, bothCovered 83 ThreeLimb.wide83 (chunkIndex 1 u) = true :=
  by decide +kernel

private theorem row83_2 : ∀ u, bothCovered 83 ThreeLimb.wide83 (chunkIndex 2 u) = true :=
  by decide +kernel

private theorem row83_3 : ∀ u, bothCovered 83 ThreeLimb.wide83 (chunkIndex 3 u) = true :=
  by decide +kernel

private theorem row83_4 : ∀ u, bothCovered 83 ThreeLimb.wide83 (chunkIndex 4 u) = true :=
  by decide +kernel

private theorem row83_5 : ∀ u, bothCovered 83 ThreeLimb.wide83 (chunkIndex 5 u) = true :=
  by decide +kernel

private theorem row83_6 : ∀ u, bothCovered 83 ThreeLimb.wide83 (chunkIndex 6 u) = true :=
  by decide +kernel

private theorem row83_7 : ∀ u, bothCovered 83 ThreeLimb.wide83 (chunkIndex 7 u) = true :=
  by decide +kernel

theorem covered83 : ∀ t : Fin 128, bothCovered 83 ThreeLimb.wide83 t = true :=
  coverChunks (fun t => bothCovered 83 ThreeLimb.wide83 t = true)
    row83_0 row83_1 row83_2 row83_3 row83_4 row83_5 row83_6 row83_7

end Seven.PentagonUnion.Overlap
