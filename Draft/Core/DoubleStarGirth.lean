module

public import Draft.Core.FreshStar

@[expose] public section

/-!
# The two-centre tree in the exceptional through-pentagon pattern

The four ports form an independent set in the old graph. Within either
pair there is no common old neighbour. Adding the two internal vertices
and their joining edge therefore preserves girth five.
-/

namespace Seven.Through

variable {B J : Finset (ℕ × ℕ)} {p : Fin 4 → ℕ} {x y : ℕ}

theorem double_star_girth (g : Girth5 B) (xy : x ≠ y)
    (freshX : ∀ i, p i ≠ x) (freshY : ∀ i, p i ≠ y) (ports : Function.Injective p)
    (before : ∀ i j, ¬ Nb B (p i) (p j))
    (firstPair : ∀ m, Nb B (p 0) m → ¬ Nb B (p 1) m)
    (lastPair : ∀ m, Nb B (p 2) m → ¬ Nb B (p 3) m)
    (old : ∀ u v, u ≠ x → u ≠ y → v ≠ x → v ≠ y → Nb J u v → Nb B u v)
    (atX : ∀ w, Nb J x w → w = p 0 ∨ w = p 1 ∨ w = y)
    (atY : ∀ w, Nb J y w → w = p 2 ∨ w = p 3 ∨ w = x) : Girth5 J := by
  let K := del J {y}
  have clear {u v} (h : Nb K u v) : Nb J u v ∧ u ≠ y ∧ v ≠ y := by
    simpa only [Finset.mem_singleton] using nb_del.1 h
  have lower {u v} (h : Nb K u v) (ux : u ≠ x) (vx : v ≠ x) : Nb B u v :=
    old u v ux (clear h).2.1 vx (clear h).2.2 (clear h).1
  have free (i j : Fin 4) : ¬ Nb J (p i) (p j) := fun e =>
    before i j (old _ _ (freshX i) (freshY i) (freshX j) (freshY j) e)
  have first {w} (h : Nb K x w) : w = p 0 ∨ w = p 1 := by
    rcases atX w (clear h).1 with e | e | e
    · exact Or.inl e
    · exact Or.inr e
    · exact ((clear h).2.2 e).elim
  have initial : Girth5 K := by
    apply g.add_center x (fun _ _ ux vx e => lower e ux vx)
    · intro a b ha hb
      rcases first ha with rfl | rfl <;> rcases first hb with rfl | rfl <;>
        exact fun edge => free _ _ (clear edge).1
    · intro a b m diff mx ha hb am bm
      rcases first ha with rfl | rfl <;> rcases first hb with rfl | rfl
      · exact diff rfl
      · exact firstPair m (lower am (freshX _) mx) (lower bm (freshX _) mx)
      · exact firstPair m (lower bm (freshX _) mx) (lower am (freshX _) mx)
      · exact diff rfl
  have noX {i : Fin 4} (two : i = 2 ∨ i = 3) : ¬ Nb J x (p i) := by
    intro h
    rcases atX _ h with eq | eq | eq
    · have h := ports eq
      rcases two with rfl | rfl <;> contradiction
    · have h := ports eq
      rcases two with rfl | rfl <;> contradiction
    · exact freshY i eq
  have last (m : ℕ) (my : m ≠ y) (left : Nb J (p 2) m) (right : Nb J (p 3) m) : False := by
    have mx : m ≠ x := fun eq => noX (Or.inl rfl) (eq ▸ left.symm)
    exact lastPair m (old _ _ (freshX _) (freshY _) mx my left) (old _ _ (freshX _) (freshY _) mx my right)
  have crossed {m : ℕ} {i : Fin 4} (my : m ≠ y) (xm : Nb J x m) (pm : Nb J (p i) m) : False := by
    rcases atX m xm with rfl | rfl | eq
    · exact free _ _ pm
    · exact free _ _ pm
    · exact my eq
  have loop : ¬ Nb J x x := by
    intro e
    rcases atX _ e with eq | eq | eq
    · exact freshX 0 eq.symm
    · exact freshX 1 eq.symm
    · exact xy eq
  apply initial.add_center y (fun _ _ uy vy e => nb_del.2 ⟨e,by simpa using uy,by simpa using vy⟩)
  · intro a b ha hb
    rcases atY a ha with rfl | rfl | rfl <;> rcases atY b hb with rfl | rfl | rfl
    · exact free _ _
    · exact free _ _
    · exact fun e => noX (Or.inl rfl) e.symm
    · exact free _ _
    · exact free _ _
    · exact fun e => noX (Or.inr rfl) e.symm
    · exact noX (Or.inl rfl)
    · exact noX (Or.inr rfl)
    · exact loop
  · intro a b m ab my ha hb am bm
    rcases atY a ha with rfl | rfl | rfl <;> rcases atY b hb with rfl | rfl | rfl
    · exact ab rfl
    · exact last m my am bm
    · exact crossed my bm am
    · exact last m my bm am
    · exact ab rfl
    · exact crossed my bm am
    · exact crossed my am bm
    · exact crossed my am bm
    · exact ab rfl

end Seven.Through
