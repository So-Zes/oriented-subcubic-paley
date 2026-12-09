module

public import Draft.Core.OverlapProducts
public import Draft.Core.PentLimbWide14

@[expose] public section

/-! Coverage by the 21 hub products for both port layouts. -/

namespace Seven.PentagonUnion.Overlap

set_option maxRecDepth 16000

private theorem row56_0 : ∀ u, bothCovered 56 ThreeLimb.wide56 (chunkIndex 0 u) = true :=
  by decide +kernel

private theorem row56_1 : ∀ u, bothCovered 56 ThreeLimb.wide56 (chunkIndex 1 u) = true :=
  by decide +kernel

private theorem row56_2 : ∀ u, bothCovered 56 ThreeLimb.wide56 (chunkIndex 2 u) = true :=
  by decide +kernel

private theorem row56_3 : ∀ u, bothCovered 56 ThreeLimb.wide56 (chunkIndex 3 u) = true :=
  by decide +kernel

private theorem row56_4 : ∀ u, bothCovered 56 ThreeLimb.wide56 (chunkIndex 4 u) = true :=
  by decide +kernel

private theorem row56_5 : ∀ u, bothCovered 56 ThreeLimb.wide56 (chunkIndex 5 u) = true :=
  by decide +kernel

private theorem row56_6 : ∀ u, bothCovered 56 ThreeLimb.wide56 (chunkIndex 6 u) = true :=
  by decide +kernel

private theorem row56_7 : ∀ u, bothCovered 56 ThreeLimb.wide56 (chunkIndex 7 u) = true :=
  by decide +kernel

theorem covered56 : ∀ t : Fin 128, bothCovered 56 ThreeLimb.wide56 t = true :=
  coverChunks (fun t => bothCovered 56 ThreeLimb.wide56 t = true)
    row56_0 row56_1 row56_2 row56_3 row56_4 row56_5 row56_6 row56_7

private theorem row57_0 : ∀ u, bothCovered 57 ThreeLimb.wide57 (chunkIndex 0 u) = true :=
  by decide +kernel

private theorem row57_1 : ∀ u, bothCovered 57 ThreeLimb.wide57 (chunkIndex 1 u) = true :=
  by decide +kernel

private theorem row57_2 : ∀ u, bothCovered 57 ThreeLimb.wide57 (chunkIndex 2 u) = true :=
  by decide +kernel

private theorem row57_3 : ∀ u, bothCovered 57 ThreeLimb.wide57 (chunkIndex 3 u) = true :=
  by decide +kernel

private theorem row57_4 : ∀ u, bothCovered 57 ThreeLimb.wide57 (chunkIndex 4 u) = true :=
  by decide +kernel

private theorem row57_5 : ∀ u, bothCovered 57 ThreeLimb.wide57 (chunkIndex 5 u) = true :=
  by decide +kernel

private theorem row57_6 : ∀ u, bothCovered 57 ThreeLimb.wide57 (chunkIndex 6 u) = true :=
  by decide +kernel

private theorem row57_7 : ∀ u, bothCovered 57 ThreeLimb.wide57 (chunkIndex 7 u) = true :=
  by decide +kernel

theorem covered57 : ∀ t : Fin 128, bothCovered 57 ThreeLimb.wide57 t = true :=
  coverChunks (fun t => bothCovered 57 ThreeLimb.wide57 t = true)
    row57_0 row57_1 row57_2 row57_3 row57_4 row57_5 row57_6 row57_7

private theorem row58_0 : ∀ u, bothCovered 58 ThreeLimb.wide58 (chunkIndex 0 u) = true :=
  by decide +kernel

private theorem row58_1 : ∀ u, bothCovered 58 ThreeLimb.wide58 (chunkIndex 1 u) = true :=
  by decide +kernel

private theorem row58_2 : ∀ u, bothCovered 58 ThreeLimb.wide58 (chunkIndex 2 u) = true :=
  by decide +kernel

private theorem row58_3 : ∀ u, bothCovered 58 ThreeLimb.wide58 (chunkIndex 3 u) = true :=
  by decide +kernel

private theorem row58_4 : ∀ u, bothCovered 58 ThreeLimb.wide58 (chunkIndex 4 u) = true :=
  by decide +kernel

private theorem row58_5 : ∀ u, bothCovered 58 ThreeLimb.wide58 (chunkIndex 5 u) = true :=
  by decide +kernel

private theorem row58_6 : ∀ u, bothCovered 58 ThreeLimb.wide58 (chunkIndex 6 u) = true :=
  by decide +kernel

private theorem row58_7 : ∀ u, bothCovered 58 ThreeLimb.wide58 (chunkIndex 7 u) = true :=
  by decide +kernel

theorem covered58 : ∀ t : Fin 128, bothCovered 58 ThreeLimb.wide58 t = true :=
  coverChunks (fun t => bothCovered 58 ThreeLimb.wide58 t = true)
    row58_0 row58_1 row58_2 row58_3 row58_4 row58_5 row58_6 row58_7

private theorem row59_0 : ∀ u, bothCovered 59 ThreeLimb.wide59 (chunkIndex 0 u) = true :=
  by decide +kernel

private theorem row59_1 : ∀ u, bothCovered 59 ThreeLimb.wide59 (chunkIndex 1 u) = true :=
  by decide +kernel

private theorem row59_2 : ∀ u, bothCovered 59 ThreeLimb.wide59 (chunkIndex 2 u) = true :=
  by decide +kernel

private theorem row59_3 : ∀ u, bothCovered 59 ThreeLimb.wide59 (chunkIndex 3 u) = true :=
  by decide +kernel

private theorem row59_4 : ∀ u, bothCovered 59 ThreeLimb.wide59 (chunkIndex 4 u) = true :=
  by decide +kernel

private theorem row59_5 : ∀ u, bothCovered 59 ThreeLimb.wide59 (chunkIndex 5 u) = true :=
  by decide +kernel

private theorem row59_6 : ∀ u, bothCovered 59 ThreeLimb.wide59 (chunkIndex 6 u) = true :=
  by decide +kernel

private theorem row59_7 : ∀ u, bothCovered 59 ThreeLimb.wide59 (chunkIndex 7 u) = true :=
  by decide +kernel

theorem covered59 : ∀ t : Fin 128, bothCovered 59 ThreeLimb.wide59 t = true :=
  coverChunks (fun t => bothCovered 59 ThreeLimb.wide59 t = true)
    row59_0 row59_1 row59_2 row59_3 row59_4 row59_5 row59_6 row59_7

end Seven.PentagonUnion.Overlap
