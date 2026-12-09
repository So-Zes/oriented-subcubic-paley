module

public import Draft.Core.SquareSpikes
public import Draft.Core.GrownSquare

@[expose] public section

/-!
# Seven explicit boundary assignments for a grown square

One assignment has a single nonzero boundary colour, accepted by every
long square word. For each of the six possible source pairs, a further
assignment colours a single directed bipartite square in that placement.
All ten colours of an assignment are packed into thirty bits.
-/

namespace Seven.GrownWord
open SquareMasks SquareChain

def sources (h : Fin 6) (i : Fin 4) : Bool := (![3,5,9,6,10,12] h : ℕ).testBit i.val

structure Entry where
  o : Fin 256
  i : Fin 4
  j : Fin 4
  x : Bool
  y : Bool
  codes : ℕ

def Entry.val (e : Entry) (k : Fin 7) (j : ℕ) : Fin 7 :=
  Fin.ofNat 7 (((e.codes >>> (30*k.val+3*j)) % 8))

def Entry.b (e : Entry) (k : Fin 7) (j : Fin 4) := e.val k j.val

def Entry.a (e : Entry) (k : Fin 7) (j : Fin 4) := e.val k (6+j.val)

def Entry.valid (e : Entry) : Prop :=
  (∀ k : Fin 7, paley (e.val k 5) (e.val k 4) ∧ incident e.x (e.val k 4) (e.b k e.i) ∧
      incident e.y (e.val k 5) (e.b k e.j) ∧ Fits e.o.val (e.a k)
        (SquareGrow.replace (e.b k) e.i e.j (e.val k 4) (e.val k 5))) ∧
    (∃ j : Fin 4, ∀ i : Fin 4, e.b 0 i = SquareSpike.spike j i) ∧
    ∀ h : Fin 6, ∀ i j : Fin 4, sources h i = true → sources h j = false →
      paley (e.b h.succ i) (e.b h.succ j)

instance (e : Entry) : Decidable e.valid := by unfold Entry.valid Fits; infer_instance

theorem Entry.fit (e : Entry) (good : e.valid) (k : Fin 7) : SquareGrow.Fits e.o e.i e.j e.x e.y (e.b k) := by
  have h := good.1 k
  exact ⟨e.val k 4,e.val k 5,e.a k,h⟩

private theorem base_test : ∀ (n : Fin 7), n.val < 2 → ∀ a b c d : Fin 7,
    (if n=1 then paley a c ∧ paley a d ∧ paley b c ∧ paley b d
    else paley c a ∧ paley d a ∧ paley c b ∧ paley d b) →
    has (state n) a b c d = true := by decide +kernel

private theorem source_order : ∀ (f : Bool) (i j k l : Fin 4), [i,j,k,l].Nodup → ∃ h : Fin 6,
    sources h i = f ∧ sources h j = f ∧ sources h k = !f ∧ sources h l = !f := by decide +kernel

private theorem small {n : Fin 7} (lt : n.val < 2) {e : Entry} (good : e.valid)
    (π : Equiv.Perm (Fin 4)) : ∃ h : Fin 6, has (state n)
      (e.b h.succ (π 0)) (e.b h.succ (π 1)) (e.b h.succ (π 2)) (e.b h.succ (π 3)) = true := by
  have names : [π 0,π 1,π 2,π 3].Nodup := by simp [List.nodup_cons,π.injective.eq_iff]
  obtain ⟨h,i,j,k,l⟩ := source_order (decide (n=1)) _ _ _ _ names
  refine ⟨h,base_test n lt _ _ _ _ ?_⟩
  by_cases one : n=1
  · simp [one] at i j k l ⊢
    exact ⟨good.2.2 h _ _ i k,good.2.2 h _ _ i l,good.2.2 h _ _ j k,good.2.2 h _ _ j l⟩
  · simp [one] at i j k l ⊢
    exact ⟨good.2.2 h _ _ k i,good.2.2 h _ _ l i,good.2.2 h _ _ k j,good.2.2 h _ _ l j⟩

theorem Entry.gluing {e : Entry} (good : e.valid) {n : Fin 7} {A : Finset (ℕ × ℕ)}
    {t : Fin 4 ↪ ℕ} (π : Equiv.Perm (Fin 4)) (word : Word n A (t (π 0)) (t (π 1)) (t (π 2)) (t (π 3))) :
    ∃ f, QMap A f ∧ SquareGrow.Fits e.o e.i e.j e.x e.y (f ∘ t) := by
  by_cases long : 2 ≤ n.val
  · obtain ⟨j,vals⟩ := good.2.1
    obtain ⟨f,map,eq⟩ := SquareSpike.chain_colours π word long j
    rw [← funext vals] at eq
    exact ⟨f,map,eq ▸ e.fit good 0⟩
  · obtain ⟨h,hit⟩ := small (n:=n) (by omega) good π
    obtain ⟨f,map,a,b,c,d⟩ := word.colour hit
    have eq : f ∘ t = e.b h.succ := by
      funext i
      obtain ⟨i,rfl⟩ := π.surjective i
      change f (t (π i)) = _
      fin_cases i
      · exact a
      · exact b
      · exact c
      · exact d
    exact ⟨f,map,eq ▸ e.fit good h.succ⟩

end Seven.GrownWord
