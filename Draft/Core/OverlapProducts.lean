module

public import Draft.Core.PentLimbDenseIndex
public import Draft.Core.OverlapCodes5
public import Draft.Core.OverlapCodes6

@[expose] public section

/-! The 21 hub products and the two requests on the patch boundary. -/

namespace Seven.PentagonUnion.Overlap

def hubProducts (left : Array Nat) (t : Fin 128) : Nat :=
  let group (a : Fin 7) :=
    let both (j : Fin 3) := (left[3*a.val+j.val]?.getD 0) *
      ((ThreeLimb.denseAt t)[3*a.val+j.val]?.getD 0)
    both 0 ||| (both 1 ||| both 2)
  group 0 ||| (group 1 ||| (group 2 ||| (group 3 ||| (group 4 ||| (group 5 ||| group 6)))))

def bothCovered (s : Fin 128) (left : Array Nat) (t : Fin 128) : Bool :=
  let k := hubProducts left t
  let a := Slots5.word s t
  let b := Slots6.word s t
  (a &&& k == a) && (b &&& k == b)

def chunkIndex (block : Fin 8) (u : Fin 16) : Fin 128 := ⟨16*block.val+u.val,by omega⟩

theorem coverChunks (p : Fin 128 → Prop)
    (h0 : ∀ u, p (chunkIndex 0 u))
    (h1 : ∀ u, p (chunkIndex 1 u))
    (h2 : ∀ u, p (chunkIndex 2 u))
    (h3 : ∀ u, p (chunkIndex 3 u))
    (h4 : ∀ u, p (chunkIndex 4 u))
    (h5 : ∀ u, p (chunkIndex 5 u))
    (h6 : ∀ u, p (chunkIndex 6 u))
    (h7 : ∀ u, p (chunkIndex 7 u))
    (t : Fin 128) : p t := by
  have pick (b : Fin 8) : ∀ u, p (chunkIndex b u) := by
    have choices : ∀ k : Fin 8, k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 ∨ k=7 := by decide +kernel
    rcases choices b with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  let b : Fin 8 := ⟨t.val/16,by omega⟩
  let u : Fin 16 := ⟨t.val%16,Nat.mod_lt _ (by decide)⟩
  have split : chunkIndex b u = t := Fin.ext (by dsimp [chunkIndex,b,u]; omega)
  exact split ▸ pick b u

end Seven.PentagonUnion.Overlap
