module

public import Draft.Core.OverlapProducts
public import Draft.Core.PentLimbWide31

@[expose] public section

/-! Coverage by the 21 hub products for both port layouts. -/

namespace Seven.PentagonUnion.Overlap

set_option maxRecDepth 16000

private theorem row124_0 : ∀ u, bothCovered 124 ThreeLimb.wide124 (chunkIndex 0 u) = true :=
  by decide +kernel

private theorem row124_1 : ∀ u, bothCovered 124 ThreeLimb.wide124 (chunkIndex 1 u) = true :=
  by decide +kernel

private theorem row124_2 : ∀ u, bothCovered 124 ThreeLimb.wide124 (chunkIndex 2 u) = true :=
  by decide +kernel

private theorem row124_3 : ∀ u, bothCovered 124 ThreeLimb.wide124 (chunkIndex 3 u) = true :=
  by decide +kernel

private theorem row124_4 : ∀ u, bothCovered 124 ThreeLimb.wide124 (chunkIndex 4 u) = true :=
  by decide +kernel

private theorem row124_5 : ∀ u, bothCovered 124 ThreeLimb.wide124 (chunkIndex 5 u) = true :=
  by decide +kernel

private theorem row124_6 : ∀ u, bothCovered 124 ThreeLimb.wide124 (chunkIndex 6 u) = true :=
  by decide +kernel

private theorem row124_7 : ∀ u, bothCovered 124 ThreeLimb.wide124 (chunkIndex 7 u) = true :=
  by decide +kernel

theorem covered124 : ∀ t : Fin 128, bothCovered 124 ThreeLimb.wide124 t = true :=
  coverChunks (fun t => bothCovered 124 ThreeLimb.wide124 t = true)
    row124_0 row124_1 row124_2 row124_3 row124_4 row124_5 row124_6 row124_7

private theorem row125_0 : ∀ u, bothCovered 125 ThreeLimb.wide125 (chunkIndex 0 u) = true :=
  by decide +kernel

private theorem row125_1 : ∀ u, bothCovered 125 ThreeLimb.wide125 (chunkIndex 1 u) = true :=
  by decide +kernel

private theorem row125_2 : ∀ u, bothCovered 125 ThreeLimb.wide125 (chunkIndex 2 u) = true :=
  by decide +kernel

private theorem row125_3 : ∀ u, bothCovered 125 ThreeLimb.wide125 (chunkIndex 3 u) = true :=
  by decide +kernel

private theorem row125_4 : ∀ u, bothCovered 125 ThreeLimb.wide125 (chunkIndex 4 u) = true :=
  by decide +kernel

private theorem row125_5 : ∀ u, bothCovered 125 ThreeLimb.wide125 (chunkIndex 5 u) = true :=
  by decide +kernel

private theorem row125_6 : ∀ u, bothCovered 125 ThreeLimb.wide125 (chunkIndex 6 u) = true :=
  by decide +kernel

private theorem row125_7 : ∀ u, bothCovered 125 ThreeLimb.wide125 (chunkIndex 7 u) = true :=
  by decide +kernel

theorem covered125 : ∀ t : Fin 128, bothCovered 125 ThreeLimb.wide125 t = true :=
  coverChunks (fun t => bothCovered 125 ThreeLimb.wide125 t = true)
    row125_0 row125_1 row125_2 row125_3 row125_4 row125_5 row125_6 row125_7

private theorem row126_0 : ∀ u, bothCovered 126 ThreeLimb.wide126 (chunkIndex 0 u) = true :=
  by decide +kernel

private theorem row126_1 : ∀ u, bothCovered 126 ThreeLimb.wide126 (chunkIndex 1 u) = true :=
  by decide +kernel

private theorem row126_2 : ∀ u, bothCovered 126 ThreeLimb.wide126 (chunkIndex 2 u) = true :=
  by decide +kernel

private theorem row126_3 : ∀ u, bothCovered 126 ThreeLimb.wide126 (chunkIndex 3 u) = true :=
  by decide +kernel

private theorem row126_4 : ∀ u, bothCovered 126 ThreeLimb.wide126 (chunkIndex 4 u) = true :=
  by decide +kernel

private theorem row126_5 : ∀ u, bothCovered 126 ThreeLimb.wide126 (chunkIndex 5 u) = true :=
  by decide +kernel

private theorem row126_6 : ∀ u, bothCovered 126 ThreeLimb.wide126 (chunkIndex 6 u) = true :=
  by decide +kernel

private theorem row126_7 : ∀ u, bothCovered 126 ThreeLimb.wide126 (chunkIndex 7 u) = true :=
  by decide +kernel

theorem covered126 : ∀ t : Fin 128, bothCovered 126 ThreeLimb.wide126 t = true :=
  coverChunks (fun t => bothCovered 126 ThreeLimb.wide126 t = true)
    row126_0 row126_1 row126_2 row126_3 row126_4 row126_5 row126_6 row126_7

private theorem row127_0 : ∀ u, bothCovered 127 ThreeLimb.wide127 (chunkIndex 0 u) = true :=
  by decide +kernel

private theorem row127_1 : ∀ u, bothCovered 127 ThreeLimb.wide127 (chunkIndex 1 u) = true :=
  by decide +kernel

private theorem row127_2 : ∀ u, bothCovered 127 ThreeLimb.wide127 (chunkIndex 2 u) = true :=
  by decide +kernel

private theorem row127_3 : ∀ u, bothCovered 127 ThreeLimb.wide127 (chunkIndex 3 u) = true :=
  by decide +kernel

private theorem row127_4 : ∀ u, bothCovered 127 ThreeLimb.wide127 (chunkIndex 4 u) = true :=
  by decide +kernel

private theorem row127_5 : ∀ u, bothCovered 127 ThreeLimb.wide127 (chunkIndex 5 u) = true :=
  by decide +kernel

private theorem row127_6 : ∀ u, bothCovered 127 ThreeLimb.wide127 (chunkIndex 6 u) = true :=
  by decide +kernel

private theorem row127_7 : ∀ u, bothCovered 127 ThreeLimb.wide127 (chunkIndex 7 u) = true :=
  by decide +kernel

theorem covered127 : ∀ t : Fin 128, bothCovered 127 ThreeLimb.wide127 t = true :=
  coverChunks (fun t => bothCovered 127 ThreeLimb.wide127 t = true)
    row127_0 row127_1 row127_2 row127_3 row127_4 row127_5 row127_6 row127_7

end Seven.PentagonUnion.Overlap
