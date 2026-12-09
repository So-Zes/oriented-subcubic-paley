module

public import Draft.Core.OverlapProducts
public import Draft.Core.PentLimbWide12

@[expose] public section

/-! Coverage by the 21 hub products for both port layouts. -/

namespace Seven.PentagonUnion.Overlap

set_option maxRecDepth 16000

private theorem row48_0 : ∀ u, bothCovered 48 ThreeLimb.wide48 (chunkIndex 0 u) = true :=
  by decide +kernel

private theorem row48_1 : ∀ u, bothCovered 48 ThreeLimb.wide48 (chunkIndex 1 u) = true :=
  by decide +kernel

private theorem row48_2 : ∀ u, bothCovered 48 ThreeLimb.wide48 (chunkIndex 2 u) = true :=
  by decide +kernel

private theorem row48_3 : ∀ u, bothCovered 48 ThreeLimb.wide48 (chunkIndex 3 u) = true :=
  by decide +kernel

private theorem row48_4 : ∀ u, bothCovered 48 ThreeLimb.wide48 (chunkIndex 4 u) = true :=
  by decide +kernel

private theorem row48_5 : ∀ u, bothCovered 48 ThreeLimb.wide48 (chunkIndex 5 u) = true :=
  by decide +kernel

private theorem row48_6 : ∀ u, bothCovered 48 ThreeLimb.wide48 (chunkIndex 6 u) = true :=
  by decide +kernel

private theorem row48_7 : ∀ u, bothCovered 48 ThreeLimb.wide48 (chunkIndex 7 u) = true :=
  by decide +kernel

theorem covered48 : ∀ t : Fin 128, bothCovered 48 ThreeLimb.wide48 t = true :=
  coverChunks (fun t => bothCovered 48 ThreeLimb.wide48 t = true)
    row48_0 row48_1 row48_2 row48_3 row48_4 row48_5 row48_6 row48_7

private theorem row49_0 : ∀ u, bothCovered 49 ThreeLimb.wide49 (chunkIndex 0 u) = true :=
  by decide +kernel

private theorem row49_1 : ∀ u, bothCovered 49 ThreeLimb.wide49 (chunkIndex 1 u) = true :=
  by decide +kernel

private theorem row49_2 : ∀ u, bothCovered 49 ThreeLimb.wide49 (chunkIndex 2 u) = true :=
  by decide +kernel

private theorem row49_3 : ∀ u, bothCovered 49 ThreeLimb.wide49 (chunkIndex 3 u) = true :=
  by decide +kernel

private theorem row49_4 : ∀ u, bothCovered 49 ThreeLimb.wide49 (chunkIndex 4 u) = true :=
  by decide +kernel

private theorem row49_5 : ∀ u, bothCovered 49 ThreeLimb.wide49 (chunkIndex 5 u) = true :=
  by decide +kernel

private theorem row49_6 : ∀ u, bothCovered 49 ThreeLimb.wide49 (chunkIndex 6 u) = true :=
  by decide +kernel

private theorem row49_7 : ∀ u, bothCovered 49 ThreeLimb.wide49 (chunkIndex 7 u) = true :=
  by decide +kernel

theorem covered49 : ∀ t : Fin 128, bothCovered 49 ThreeLimb.wide49 t = true :=
  coverChunks (fun t => bothCovered 49 ThreeLimb.wide49 t = true)
    row49_0 row49_1 row49_2 row49_3 row49_4 row49_5 row49_6 row49_7

private theorem row50_0 : ∀ u, bothCovered 50 ThreeLimb.wide50 (chunkIndex 0 u) = true :=
  by decide +kernel

private theorem row50_1 : ∀ u, bothCovered 50 ThreeLimb.wide50 (chunkIndex 1 u) = true :=
  by decide +kernel

private theorem row50_2 : ∀ u, bothCovered 50 ThreeLimb.wide50 (chunkIndex 2 u) = true :=
  by decide +kernel

private theorem row50_3 : ∀ u, bothCovered 50 ThreeLimb.wide50 (chunkIndex 3 u) = true :=
  by decide +kernel

private theorem row50_4 : ∀ u, bothCovered 50 ThreeLimb.wide50 (chunkIndex 4 u) = true :=
  by decide +kernel

private theorem row50_5 : ∀ u, bothCovered 50 ThreeLimb.wide50 (chunkIndex 5 u) = true :=
  by decide +kernel

private theorem row50_6 : ∀ u, bothCovered 50 ThreeLimb.wide50 (chunkIndex 6 u) = true :=
  by decide +kernel

private theorem row50_7 : ∀ u, bothCovered 50 ThreeLimb.wide50 (chunkIndex 7 u) = true :=
  by decide +kernel

theorem covered50 : ∀ t : Fin 128, bothCovered 50 ThreeLimb.wide50 t = true :=
  coverChunks (fun t => bothCovered 50 ThreeLimb.wide50 t = true)
    row50_0 row50_1 row50_2 row50_3 row50_4 row50_5 row50_6 row50_7

private theorem row51_0 : ∀ u, bothCovered 51 ThreeLimb.wide51 (chunkIndex 0 u) = true :=
  by decide +kernel

private theorem row51_1 : ∀ u, bothCovered 51 ThreeLimb.wide51 (chunkIndex 1 u) = true :=
  by decide +kernel

private theorem row51_2 : ∀ u, bothCovered 51 ThreeLimb.wide51 (chunkIndex 2 u) = true :=
  by decide +kernel

private theorem row51_3 : ∀ u, bothCovered 51 ThreeLimb.wide51 (chunkIndex 3 u) = true :=
  by decide +kernel

private theorem row51_4 : ∀ u, bothCovered 51 ThreeLimb.wide51 (chunkIndex 4 u) = true :=
  by decide +kernel

private theorem row51_5 : ∀ u, bothCovered 51 ThreeLimb.wide51 (chunkIndex 5 u) = true :=
  by decide +kernel

private theorem row51_6 : ∀ u, bothCovered 51 ThreeLimb.wide51 (chunkIndex 6 u) = true :=
  by decide +kernel

private theorem row51_7 : ∀ u, bothCovered 51 ThreeLimb.wide51 (chunkIndex 7 u) = true :=
  by decide +kernel

theorem covered51 : ∀ t : Fin 128, bothCovered 51 ThreeLimb.wide51 t = true :=
  coverChunks (fun t => bothCovered 51 ThreeLimb.wide51 t = true)
    row51_0 row51_1 row51_2 row51_3 row51_4 row51_5 row51_6 row51_7

end Seven.PentagonUnion.Overlap
