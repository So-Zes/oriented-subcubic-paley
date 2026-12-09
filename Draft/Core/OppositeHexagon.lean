module

public import Draft.Core.OppositeMarkSites
public import Draft.Core.TreeReversal

@[expose] public section

/-!
# The six-cycle forced by two opposite run arcs

In a graph of girth five a closed directed walk of length six is simple.
The two runs supply the four site contacts. Neither end of the opposite
arcs nor its remaining contact is a tree site.
-/

namespace Seven

variable {G : Finset (ℕ × ℕ)} {K : Finset ℕ} {v p : Fin 6 → ℕ}

structure OppositeRuns (G : Finset (ℕ × ℕ)) (K : Finset ℕ) (v p : Fin 6 → ℕ) : Prop where
  injective : Function.Injective v
  forward : ∀ i, (v i,v (i+1)) ∈ G
  star : ∀ i, Star G (v i) (v (i+5)) (v (i+1)) (p i)
  first : ArmRun G K (p 1) (v 1) (v 2) (p 2)
  second : ArmRun G K (p 4) (v 4) (v 5) (p 5)

namespace OppositeRuns

private theorem cases6 : ∀ i j : Fin 6, j = i ∨ j = i+1 ∨ j = i+2 ∨ j = i+3 ∨ j = i+4 ∨ j = i+5 := by
  decide +kernel

private theorem turns : ∀ i : Fin 6, (i+1)+1 = i+2 ∧ (i+2)+1 = i+3 ∧ (i+3)+1 = i+4 ∧
    (i+4)+1 = i+5 ∧ (i+5)+1 = i ∧ (i+4)+2 = i := by decide +kernel

private theorem different_steps (o : Oriented G) (girth : Girth5 G) (arcs : ∀ i : Fin 6, (v i,v (i+1)) ∈ G) :
    Function.Injective v := by
  have one (i : Fin 6) : v i ≠ v (i+1) := o.ne_of_nb (Nb.of_mem (arcs i))
  have two (i : Fin 6) : v i ≠ v (i+2) := by
    intro eq
    have second := arcs (i+1)
    rw [(turns i).1,← eq] at second
    exact o _ _ (arcs i) second
  have three (i : Fin 6) : v i ≠ v (i+3) := by
    intro eq
    have a := Nb.of_mem (arcs i)
    have b := Nb.of_mem (arcs (i+1))
    have c := Nb.of_mem (arcs (i+2))
    rw [(turns i).1] at b
    rw [(turns i).2.1,←eq] at c
    exact girth.three _ _ _ a b c.symm
  intro i j eq
  rcases cases6 i j with h | rfl | rfl | rfl | rfl | rfl
  · exact h.symm
  · exact False.elim (one i eq)
  · exact False.elim (two i eq)
  · exact False.elim (three i eq)
  · exact False.elim (two (i+4) (by simpa only [(turns i).2.2.2.2.2] using eq.symm))
  · exact False.elim (one (i+5) (by simpa only [(turns i).2.2.2.2.1] using eq.symm))

/-- Opposite shore arcs of two runs produce the ordered hexagon q,A₁,A₂,r,B₁,B₂. -/
theorem ends {q a b r c e w₁ w₂ x₁ x₂ : ℕ} (o : Oriented G) (cubic : ∀ z ∈ supp G, deg G z = 3)
    (girth : Girth5 G) (left : ArmRun G K w₁ a b w₂) (right : ArmRun G K x₁ c e x₂)
    (sa : Star G a w₁ b q) (sb : Star G b w₂ a r) (sc : Star G c x₁ e r) (se : Star G e x₂ c q)
    (qa : (q,a) ∈ G) (br : (b,r) ∈ G) (rc : (r,c) ∈ G) (eq : (e,q) ∈ G) :
    ∃ q' r', OppositeRuns G K ![q,a,b,r,c,e] ![q',w₁,w₂,r',x₁,x₂] := by
  let v : Fin 6 → ℕ := ![q,a,b,r,c,e]
  have steps : ∀ i : Fin 6, (v i,v (i+1)) ∈ G := by
    intro i
    fin_cases i
    · exact qa
    · exact left.middle
    · exact br
    · exact rc
    · exact right.middle
    · exact eq
  have inj := different_steps o girth steps
  obtain ⟨q',atq⟩ := exists_star₂ o (cubic q (Nb.of_mem qa).left_mem) (Nb.of_mem' eq) (Nb.of_mem qa)
    (show e ≠ a from inj.ne (by decide : (5 : Fin 6) ≠ 1))
  obtain ⟨r',atr⟩ := exists_star₂ o (cubic r (Nb.of_mem rc).left_mem) (Nb.of_mem' br) (Nb.of_mem rc)
    (show b ≠ c from inj.ne (by decide : (2 : Fin 6) ≠ 4))
  refine ⟨q',r',inj,steps,?_,left,right⟩
  intro i
  fin_cases i
  · exact atq
  · exact sa.rot.rot.swap
  · exact sb.rot
  · exact atr
  · exact sc.rot.rot.swap
  · exact se.rot

theorem outside (H : OppositeRuns G K v p) (ctx : TreeContext G K) (d : Subcubic G) (clean : NoGoodRun G K) :
    (∀ i, v i ∉ K) ∧ p 0 ∉ K ∧ p 3 ∉ K := by
  have sa : Star G (v 1) (p 1) (v 2) (v 0) := (H.star 1).rot.rot.swap
  have sb : Star G (v 2) (p 2) (v 1) (v 3) := (H.star 2).rot.rot
  obtain ⟨q,nq,r,nr⟩ := H.first.outside_ends clean ctx.oriented d ctx.tree sa sb
  refine ⟨?_,fun h => nq ⟨q,p 0,h,(H.star 0).nb₃⟩,fun h => nr ⟨r,p 3,h,(H.star 3).nb₃⟩⟩
  intro i
  fin_cases i
  · exact q
  · exact H.first.leftOut
  · exact H.first.rightOut
  · exact r
  · exact H.second.leftOut
  · exact H.second.rightOut

theorem rays (H : OppositeRuns G K v p) (clean : NoGoodRun G K) :
    (v 1,p 1) ∈ G ∧ (p 2,v 2) ∈ G ∧ (v 4,p 4) ∈ G ∧ (p 5,v 5) ∈ G :=
  ⟨(H.first.site_directions clean).1,(H.first.site_directions clean).2,H.second.site_directions clean⟩

/-- Reflection of the hexagon preserves the two directed runs in the reversed graph. -/
def reflect : Fin 6 → Fin 6 := ![3,2,1,0,5,4]

private theorem reflected : Function.Injective reflect ∧
    ∀ i : Fin 6, reflect (i+1) = reflect i + 5 ∧ reflect (i+5) = reflect i + 1 := by decide +kernel

theorem reversed (H : OppositeRuns G K v p) : OppositeRuns (rev G) K (v ∘ reflect) (p ∘ reflect) := by
  refine ⟨H.injective.comp reflected.1,?_,?_,H.first.reversed,H.second.reversed⟩
  · intro i
    apply mem_rev'.2
    change (v (reflect (i+1)),v (reflect i)) ∈ G
    rw [(reflected.2 i).1]
    simpa only [(turns (reflect i)).2.2.2.2.1] using H.forward (reflect i+5)
  · intro i
    obtain ⟨before,after⟩ := reflected.2 i
    change Star (rev G) (v (reflect i)) (v (reflect (i+5))) (v (reflect (i+1))) (p (reflect i))
    rw [before,after]
    have star := (H.star (reflect i)).swap₁
    exact ⟨star.ab,star.ac,star.bc,fun w => nb_rev.trans (star.nb w)⟩

end OppositeRuns
end Seven
