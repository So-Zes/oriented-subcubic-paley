module

public import Draft.Core.PentagonThrough
public import Draft.Core.TreeArms

@[expose] public section

/-!
# The five contacts of a directed pentagon

Girth and the absence of overlapping pentagons make different contacts
distinct and nonadjacent. The through-vertex theorem forces each exterior
contact to block its own pentagon vertex.
-/

namespace Seven

structure DirectedPentagon (G : Finset (ℕ × ℕ)) (v p : Fin 5 → ℕ) : Prop where
  injective : Function.Injective v
  forward : ∀ i, (v i,v (i+1)) ∈ G
  star : ∀ i, Star G (v i) (v (i+4)) (v (i+1)) (p i)

namespace DirectedPentagon

variable {G : Finset (ℕ × ℕ)} {v p : Fin 5 → ℕ}

private theorem cases5 : ∀ i j : Fin 5, j = i ∨ j = i+1 ∨ j = i+2 ∨ j = i+3 ∨ j = i+4 := by
  decide +kernel

private theorem turns : ∀ i : Fin 5, (i+1)+1 = i+2 ∧ (i+2)+1 = i+3 ∧
    (i+3)+1 = i+4 ∧ (i+4)+1 = i ∧ (i+3)+2 = i := by decide +kernel

/-- The five successive edges of an oriented closed five-walk already fix distinct vertices. -/
theorem injection_of_steps (o : Oriented G) (steps : ∀ i, (v i,v (i+1)) ∈ G) : Function.Injective v := by
  have first (i : Fin 5) : v i ≠ v (i+1) := o.ne_of_nb (Nb.of_mem (steps i))
  have second (i : Fin 5) : v i ≠ v (i+2) := by
    intro eq
    have step := steps (i+1)
    rw [(turns i).1,← eq] at step
    exact o _ _ (steps i) step
  intro i j eq
  rcases cases5 i j with same | rfl | rfl | rfl | rfl
  · exact same.symm
  · exact False.elim (first i eq)
  · exact False.elim (second i eq)
  · exact False.elim (second (i+3) (by simpa only [(turns i).2.2.2.2] using eq.symm))
  · exact False.elim (first (i+4) (by simpa only [(turns i).2.2.2.1] using eq.symm))

theorem path (ring : DirectedPentagon G v p) (i : Fin 5) :
    PentPath G (v i) (v (i+1)) (v (i+2)) (v (i+3)) (v (i+4)) := by
  have nd : ∀ j : Fin 5, [j,j+1,j+2,j+3,j+4].Nodup := by decide +kernel
  obtain ⟨a,b,c,_,_⟩ := turns i
  exact ⟨(nd i).map ring.injective,Nb.of_mem (ring.forward i),a ▸ Nb.of_mem (ring.forward (i+1)),
    b ▸ Nb.of_mem (ring.forward (i+2)),c ▸ Nb.of_mem (ring.forward (i+3))⟩

theorem back (ring : DirectedPentagon G v p) (i : Fin 5) : (v (i+4),v i) ∈ G := by
  simpa only [(turns i).2.2.2.1] using ring.forward (i+4)

theorem outside (ring : DirectedPentagon G v p) (girth : Girth5 G) (i j : Fin 5) : p i ≠ v j := by
  have s := ring.star i
  obtain ⟨_,a,b,c,d⟩ := ring.path i
  rcases cases5 i j with rfl | rfl | rfl | rfl | rfl
  · exact (girth.nb_ne s.nb₃).symm
  · exact s.bc.symm
  · exact fun eq => girth.three _ _ _ a b (eq ▸ s.nb₃)
  · exact fun eq => girth.three _ _ _ s.nb₁ d.symm (eq ▸ s.nb₃)
  · exact s.ac.symm

/-- The five neighbours outside the pentagon form an independent set. -/
theorem separate (ring : DirectedPentagon G v p) (girth : Girth5 G) (sep : NoSharedPentagon G)
    {i j : Fin 5} (ij : i ≠ j) : p i ≠ p j ∧ ¬ Nb G (p i) (p j) := by
  have one (k : Fin 5) : p k ≠ p (k+1) ∧ ¬ Nb G (p k) (p (k+1)) :=
    girth.consecutive_ports (Nb.of_mem (ring.forward k)) (ring.star k).nb₃ (ring.star (k+1)).nb₃
      (ring.outside girth _ _).symm (ring.outside girth _ _).symm
  have two (k : Fin 5) : p k ≠ p (k+2) ∧ ¬ Nb G (p k) (p (k+2)) := by
    have out (z : Fin 5) : p z ∉ [v k,v (k+1),v (k+2),v (k+3),v (k+4)] := by
      simp [ring.outside girth]
    exact sep.distance_two_ports girth (ring.path k) (Nb.of_mem' (ring.back k))
      (ring.star k).nb₃ (ring.star (k+2)).nb₃ (out k) (out (k+2))
  rcases cases5 i j with rfl | rfl | rfl | rfl | rfl
  · exact False.elim (ij rfl)
  · exact one i
  · exact two i
  · have pair := two (i+3)
    rw [(turns i).2.2.2.2] at pair
    exact ⟨pair.1.symm,fun e => pair.2 e.symm⟩
  · have pair := one (i+4)
    rw [(turns i).2.2.2.1] at pair
    exact ⟨pair.1.symm,fun e => pair.2 e.symm⟩

theorem blocks (ring : DirectedPentagon G v p) (pent : PentagonBlocks G) (i : Fin 5) : Blocks G (p i) (v i) := by
  have t := turns i
  have at_i : ThroughAt G (v (i+4)) (v i) (v (i+1)) := Or.inl ⟨ring.back i,ring.forward i⟩
  have at_j : ThroughAt G (v (i+1)) (v (i+2)) (v (i+3)) :=
    Or.inl ⟨t.1 ▸ ring.forward (i+1), t.2.1 ▸ ring.forward (i+2)⟩
  exact pent _ _ _ _ _ (ring.path i) (Nb.of_mem' (ring.back i)) at_i at_j (p i)
    (ring.star i).nb₃ (ring.star i).ac.symm (ring.star i).bc.symm

/-- A tree contact of this directed pentagon is pure. -/
theorem pure_at_tree {K : Finset ℕ} (ring : DirectedPentagon G v p) (pent : PentagonBlocks G)
    (o : Oriented G) (cubic : ∀ z ∈ supp G, deg G z = 3) (tree : ClosedBlockingTree G K)
    (many : 1 < K.card) {i : Fin 5} (hp : p i ∈ K) (away : v i ∉ K) : Pure G (p i) := by
  obtain ⟨w,hw,edge⟩ := tree.source.outgoing many hp
  exact ClosedBlockingTree.interior_pure o cubic (ring.blocks pent i) edge (fun eq => away (eq ▸ hw))

end DirectedPentagon
end Seven
