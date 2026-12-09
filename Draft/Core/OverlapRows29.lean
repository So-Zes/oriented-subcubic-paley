module

public import Draft.Core.OverlapProducts
public import Draft.Core.PentLimbWide29

@[expose] public section

/-! Coverage by the 21 hub products for both port layouts. -/

namespace Seven.PentagonUnion.Overlap

set_option maxRecDepth 16000

private theorem row116_0 : ∀ u, bothCovered 116 ThreeLimb.wide116 (chunkIndex 0 u) = true :=
  by decide +kernel

private theorem row116_1 : ∀ u, bothCovered 116 ThreeLimb.wide116 (chunkIndex 1 u) = true :=
  by decide +kernel

private theorem row116_2 : ∀ u, bothCovered 116 ThreeLimb.wide116 (chunkIndex 2 u) = true :=
  by decide +kernel

private theorem row116_3 : ∀ u, bothCovered 116 ThreeLimb.wide116 (chunkIndex 3 u) = true :=
  by decide +kernel

private theorem row116_4 : ∀ u, bothCovered 116 ThreeLimb.wide116 (chunkIndex 4 u) = true :=
  by decide +kernel

private theorem row116_5 : ∀ u, bothCovered 116 ThreeLimb.wide116 (chunkIndex 5 u) = true :=
  by decide +kernel

private theorem row116_6 : ∀ u, bothCovered 116 ThreeLimb.wide116 (chunkIndex 6 u) = true :=
  by decide +kernel

private theorem row116_7 : ∀ u, bothCovered 116 ThreeLimb.wide116 (chunkIndex 7 u) = true :=
  by decide +kernel

theorem covered116 : ∀ t : Fin 128, bothCovered 116 ThreeLimb.wide116 t = true :=
  coverChunks (fun t => bothCovered 116 ThreeLimb.wide116 t = true)
    row116_0 row116_1 row116_2 row116_3 row116_4 row116_5 row116_6 row116_7

private theorem row117_0 : ∀ u, bothCovered 117 ThreeLimb.wide117 (chunkIndex 0 u) = true :=
  by decide +kernel

private theorem row117_1 : ∀ u, bothCovered 117 ThreeLimb.wide117 (chunkIndex 1 u) = true :=
  by decide +kernel

private theorem row117_2 : ∀ u, bothCovered 117 ThreeLimb.wide117 (chunkIndex 2 u) = true :=
  by decide +kernel

private theorem row117_3 : ∀ u, bothCovered 117 ThreeLimb.wide117 (chunkIndex 3 u) = true :=
  by decide +kernel

private theorem row117_4 : ∀ u, bothCovered 117 ThreeLimb.wide117 (chunkIndex 4 u) = true :=
  by decide +kernel

private theorem row117_5 : ∀ u, bothCovered 117 ThreeLimb.wide117 (chunkIndex 5 u) = true :=
  by decide +kernel

private theorem row117_6 : ∀ u, bothCovered 117 ThreeLimb.wide117 (chunkIndex 6 u) = true :=
  by decide +kernel

private theorem row117_7 : ∀ u, bothCovered 117 ThreeLimb.wide117 (chunkIndex 7 u) = true :=
  by decide +kernel

theorem covered117 : ∀ t : Fin 128, bothCovered 117 ThreeLimb.wide117 t = true :=
  coverChunks (fun t => bothCovered 117 ThreeLimb.wide117 t = true)
    row117_0 row117_1 row117_2 row117_3 row117_4 row117_5 row117_6 row117_7

private theorem row118_0 : ∀ u, bothCovered 118 ThreeLimb.wide118 (chunkIndex 0 u) = true :=
  by decide +kernel

private theorem row118_1 : ∀ u, bothCovered 118 ThreeLimb.wide118 (chunkIndex 1 u) = true :=
  by decide +kernel

private theorem row118_2 : ∀ u, bothCovered 118 ThreeLimb.wide118 (chunkIndex 2 u) = true :=
  by decide +kernel

private theorem row118_3 : ∀ u, bothCovered 118 ThreeLimb.wide118 (chunkIndex 3 u) = true :=
  by decide +kernel

private theorem row118_4 : ∀ u, bothCovered 118 ThreeLimb.wide118 (chunkIndex 4 u) = true :=
  by decide +kernel

private theorem row118_5 : ∀ u, bothCovered 118 ThreeLimb.wide118 (chunkIndex 5 u) = true :=
  by decide +kernel

private theorem row118_6 : ∀ u, bothCovered 118 ThreeLimb.wide118 (chunkIndex 6 u) = true :=
  by decide +kernel

private theorem row118_7 : ∀ u, bothCovered 118 ThreeLimb.wide118 (chunkIndex 7 u) = true :=
  by decide +kernel

theorem covered118 : ∀ t : Fin 128, bothCovered 118 ThreeLimb.wide118 t = true :=
  coverChunks (fun t => bothCovered 118 ThreeLimb.wide118 t = true)
    row118_0 row118_1 row118_2 row118_3 row118_4 row118_5 row118_6 row118_7

private theorem row119_0 : ∀ u, bothCovered 119 ThreeLimb.wide119 (chunkIndex 0 u) = true :=
  by decide +kernel

private theorem row119_1 : ∀ u, bothCovered 119 ThreeLimb.wide119 (chunkIndex 1 u) = true :=
  by decide +kernel

private theorem row119_2 : ∀ u, bothCovered 119 ThreeLimb.wide119 (chunkIndex 2 u) = true :=
  by decide +kernel

private theorem row119_3 : ∀ u, bothCovered 119 ThreeLimb.wide119 (chunkIndex 3 u) = true :=
  by decide +kernel

private theorem row119_4 : ∀ u, bothCovered 119 ThreeLimb.wide119 (chunkIndex 4 u) = true :=
  by decide +kernel

private theorem row119_5 : ∀ u, bothCovered 119 ThreeLimb.wide119 (chunkIndex 5 u) = true :=
  by decide +kernel

private theorem row119_6 : ∀ u, bothCovered 119 ThreeLimb.wide119 (chunkIndex 6 u) = true :=
  by decide +kernel

private theorem row119_7 : ∀ u, bothCovered 119 ThreeLimb.wide119 (chunkIndex 7 u) = true :=
  by decide +kernel

theorem covered119 : ∀ t : Fin 128, bothCovered 119 ThreeLimb.wide119 t = true :=
  coverChunks (fun t => bothCovered 119 ThreeLimb.wide119 t = true)
    row119_0 row119_1 row119_2 row119_3 row119_4 row119_5 row119_6 row119_7

end Seven.PentagonUnion.Overlap
