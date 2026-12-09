module

public import Draft.Core.OppositePentagon
public import Draft.Core.LegPorts
public import Draft.Core.RunRoute

@[expose] public section

/-!
# The tree sites of a putative opposite run and mark

The directed cycle is indexed q,A₁,A₂,r,A. Its three tree contacts are
the ports at 1,2,4. One of the two paths from site 4 to site 1 or 2
avoids the other site, and both endpoints of that path are pure.
-/

namespace Seven

/-- A directed pentagon coming from a physical run and an opposite single mark. -/
structure OppositeMark (G : Finset (ℕ × ℕ)) (K : Finset ℕ) (v p : Fin 5 → ℕ) : Prop where
  pentagon : DirectedPentagon G v p
  run : ArmRun G K (p 1) (v 1) (v 2) (p 2)
  singleIn : p 4 ∈ K
  singleOut : v 4 ∉ K

namespace OppositeMark

variable {G : Finset (ℕ × ℕ)} {K : Finset ℕ} {v p : Fin 5 → ℕ}

theorem ends {q a b r s w₁ w₂ w : ℕ} (o : Oriented G) (cubic : ∀ t ∈ supp G, deg G t = 3)
    (run : ArmRun G K w₁ a b w₂) (sa : Star G a w₁ b q) (sb : Star G b w₂ a r)
    (single : Star G s w r q) (hw : w ∈ K) (hs : s ∉ K)
    (qa : (q,a) ∈ G) (br : (b,r) ∈ G) (rs : (r,s) ∈ G) (sq : (s,q) ∈ G) :
    ∃ q' r', OppositeMark G K ![q,a,b,r,s] ![q',w₁,w₂,r',w] := by
  let v : Fin 5 → ℕ := ![q,a,b,r,s]
  have edges : ∀ i : Fin 5, (v i,v (i+1)) ∈ G := by
    intro i
    fin_cases i
    · exact qa
    · exact run.middle
    · exact br
    · exact rs
    · exact sq
  have inj := DirectedPentagon.injection_of_steps o edges
  obtain ⟨q',atq⟩ := exists_star₂ o (cubic q (Nb.of_mem qa).left_mem) (Nb.of_mem' sq) (Nb.of_mem qa)
    (show s ≠ a from inj.ne (by decide : (4 : Fin 5) ≠ 1))
  obtain ⟨r',atr⟩ := exists_star₂ o (cubic r (Nb.of_mem rs).left_mem) (Nb.of_mem' br) (Nb.of_mem rs)
    (show b ≠ s from inj.ne (by decide : (2 : Fin 5) ≠ 4))
  refine ⟨q',r',⟨⟨inj,edges,?_⟩,run,hw,hs⟩⟩
  intro i
  fin_cases i
  · exact atq
  · exact sa.rot.rot.swap
  · exact sb.rot
  · exact atr
  · exact single.rot

theorem outside (data : OppositeMark G K v p) (clean : NoGoodRun G K) (ctx : TreeContext G K)
    (d : Subcubic G) : (∀ i, v i ∉ K) ∧ p 0 ∉ K ∧ p 3 ∉ K := by
  have left : Star G (v 1) (p 1) (v 2) (v 0) := (data.pentagon.star 1).rot.rot.swap
  have right : Star G (v 2) (p 2) (v 1) (v 3) := (data.pentagon.star 2).rot.rot
  obtain ⟨q,nq,r,nr⟩ := data.run.outside_ends clean ctx.oriented d ctx.tree left right
  refine ⟨?_,fun h => nq ⟨q,p 0,h,(data.pentagon.star 0).nb₃⟩,
    fun h => nr ⟨r,p 3,h,(data.pentagon.star 3).nb₃⟩⟩
  intro i
  fin_cases i
  · exact q
  · exact data.run.leftOut
  · exact data.run.rightOut
  · exact r
  · exact data.singleOut

theorem pure (data : OppositeMark G K v p) (ctx : TreeContext G K) (girth : Girth5 G)
    (pent : PentagonBlocks G) :
    Pure G (p 1) ∧ Pure G (p 2) ∧ Pure G (p 4) := by
  have many : 1 < K.card := by have := data.run.at_least_three ctx.tree ctx.oriented girth; omega
  have prop := fun {i : Fin 5} => data.pentagon.pure_at_tree pent ctx.oriented ctx.cubic ctx.tree many (i := i)
  exact ⟨prop data.run.leftIn data.run.leftOut,prop data.run.rightIn data.run.rightOut,
    prop data.singleIn data.singleOut⟩

private theorem cut_short {start finish avoid : ℕ} {mid : List ℕ} (ctx : TreeContext G K)
    (route : TreeRoute G K (start :: (mid ++ [finish]))) (ne₁ : avoid ≠ start) (ne₂ : avoid ≠ finish) :
    avoid ∉ start :: (mid ++ [finish]) ∨ ∃ pre, TreeRoute G K (start :: (pre ++ [avoid])) ∧
      finish ∉ start :: (pre ++ [avoid]) := by
  by_cases hit : avoid ∈ start :: (mid ++ [finish])
  · right
    have interior : avoid ∈ mid := by simpa [ne₁,ne₂] using hit
    obtain ⟨pre,back,eq⟩ := List.append_of_mem interior
    have sub : (start :: (pre ++ [avoid])) <:+: start :: (mid ++ [finish]) :=
      ⟨[],back ++ [finish],by simp [eq,List.append_assoc]⟩
    refine ⟨pre,ctx.infix route sub,?_⟩
    have distinct : ((start :: (pre ++ [avoid])) ++ (back ++ [finish])).Nodup := by
      simpa [eq,List.append_assoc] using route.distinct
    exact fun hf => distinct.disjoint hf (by simp)
  · exact Or.inl hit

/-- At least one of the two possible orientations gives the required avoiding route. -/
theorem routes {n : ℕ} (data : OppositeMark G K v p) (failure : CoreFailure n G)
    (theoremS : Stmt.ObstructionTheorem) (ends : ShortAfterErase) (girth : Girth5 G)
    (sep : NoSharedPentagon G) (ctx : TreeContext G K) :
    (∃ mid, mid ≠ [] ∧ TreeRoute G K (p 4 :: (mid ++ [p 1])) ∧ p 2 ∉ p 4 :: (mid ++ [p 1])) ∨
    (∃ mid, mid ≠ [] ∧ TreeRoute G K (p 4 :: (mid ++ [p 2])) ∧ p 1 ∉ p 4 :: (mid ++ [p 2])) := by
  have large := data.run.at_least_three ctx.tree ctx.oriented girth
  have sep₁ := data.pentagon.separate girth sep (by decide : (4 : Fin 5) ≠ 1)
  have sep₂ := data.pentagon.separate girth sep (by decide : (4 : Fin 5) ≠ 2)
  have separate := data.pentagon.separate girth sep (by decide : (2 : Fin 5) ≠ 1)
  obtain ⟨mid,route⟩ := failure.tree_route theoremS ends girth ctx.tree large data.singleIn data.run.leftIn sep₁.1
  rcases cut_short ctx route sep₂.1.symm separate.1 with away | ⟨front,path,away⟩
  · exact Or.inl ⟨mid,fun eq => by subst mid; exact sep₁.2 (List.isChain_cons_cons.1 route.chain).1.2.2.1.nb,
      route,away⟩
  · exact Or.inr ⟨front,fun eq => by subst front; exact sep₂.2 (List.isChain_cons_cons.1 path.chain).1.2.2.1.nb,
      path,away⟩

end OppositeMark
end Seven
