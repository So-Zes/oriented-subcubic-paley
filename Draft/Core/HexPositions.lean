module

public import Draft.Core.HexLeaf
public import Draft.Core.RunOrderChoice

@[expose] public section

/-!
# Normalizing the positions of the two opposite physical run arcs

Rotation interchanges the run pairs. Reversing the order on the route
interchanges the leaves. Reversing all graph arcs interchanges source
and sink sites within each run.
-/

namespace Seven

open AlternatingPath

variable {G : Arcs} {K : Finset ℕ} {v p : Fin 6 → ℕ} {site : ℕ → ℕ} {D : ℕ}

theorem OppositeRuns.rotated (H : OppositeRuns G K v p) :
    OppositeRuns G K (fun i => v (i+3)) (fun i => p (i+3)) := by
  have order : (∀ i : Fin 6, i+1+3 = i+3+1 ∧ i+5+3 = i+3+5) := by decide +kernel
  refine ⟨H.injective.comp (fun _ _ eq => add_right_cancel eq),?_,?_,H.second,H.first⟩
  · intro i
    rw [(order i).1]
    exact H.forward _
  · intro i
    rw [(order i).1,(order i).2]
    exact H.star _

theorem RouteIndex.invert_graph (I : RouteIndex G K D site) : RouteIndex (rev G) K D site :=
  ⟨I.inside,I.distinct,fun i h => nb_rev.2 (I.next i h),fun i hi j hj h => I.adjacent i hi j hj (nb_rev.1 h),
    fun i hi hp => pure_rev.2 (I.internal i hi hp)⟩

namespace OppositeMarks

/-- The four physical sites with their indices in the chosen tree route. -/
structure Positions (G : Arcs) (K : Finset ℕ) (p : Fin 6 → ℕ) (D : ℕ) (site : ℕ → ℕ) (a b c e : ℕ) : Prop where
  route : Seven.RouteIndex G K D site
  bounds : a ≤ D ∧ b ≤ D ∧ c ≤ D ∧ e ≤ D
  atA : site a = p 1
  atB : site b = p 2
  atC : site c = p 4
  atE : site e = p 5

variable {a b c e n : ℕ}

theorem Positions.rotated (P : Positions G K p D site a b c e) :
    Positions G K (fun i : Fin 6 => p (i+3)) D site c e a b :=
  ⟨P.route,⟨P.bounds.2.2.1,P.bounds.2.2.2,P.bounds.1,P.bounds.2.1⟩,P.atC,P.atE,P.atA,P.atB⟩

theorem Positions.reflect (P : Positions G K p D site a b c e) :
    Positions (rev G) K (p ∘ OppositeRuns.reflect) D site b a e c :=
  ⟨P.route.invert_graph,⟨P.bounds.2.1,P.bounds.1,P.bounds.2.2.2,P.bounds.2.2.1⟩,P.atB,P.atA,P.atE,P.atC⟩

theorem Positions.reversePath (P : Positions G K p D site a b c e) :
    Positions G K p D (fun i => site (D-i)) (D-a) (D-b) (D-c) (D-e) := by
  obtain ⟨aa,bb,cc,ee⟩ := P.bounds
  exact ⟨P.route.invert_sites,⟨Nat.sub_le ..,Nat.sub_le ..,Nat.sub_le ..,Nat.sub_le ..⟩,
    by simpa only [show D-(D-a)=a by omega] using P.atA,by simpa only [show D-(D-b)=b by omega] using P.atB,
    by simpa only [show D-(D-c)=c by omega] using P.atC,by simpa only [show D-(D-e)=e by omega] using P.atE⟩

/-- The leftmost run has its source at zero in this orientation. -/
theorem Positions.sink_right (P : Positions G K p D site a b c e) (H : OppositeRuns G K v p)
    (zero : b = 0) (right : a < min c e) (failure : CoreFailure n G) (theoremS : Stmt.ObstructionTheorem)
    (ends : ShortAfterErase) (inner : ObstructionTipSquare) (girth : Girth5 G) (sep : NoSharedPentagon G)
    (pent : PentagonBlocks G) (ctx : TreeContext G K) (clean : NoGoodRun G K) : False := by
  subst b
  have aPos : 0 < a := by
    by_contra! bad
    exact H.first.different_sites girth (P.atA.symm.trans ((congrArg site (by omega : a=0)).trans P.atB))
  have ne : c ≠ e := fun eq => H.second.different_sites girth (P.atC.symm.trans ((congrArg site eq).trans P.atE))
  rcases lt_or_gt_of_ne ne with before | after
  · have order : HexOrder G K p D site a c e false :=
      ⟨P.route,aPos,(lt_min_iff.1 right).1,before,P.bounds.2.2.2,P.atB,P.atA,P.atC,P.atE⟩
    exact order.impossible H failure theoremS ends inner girth sep pent ctx clean
  · have order : HexOrder G K p D site a e c true :=
      ⟨P.route,aPos,(lt_min_iff.1 right).2,after,P.bounds.2.2.1,P.atB,P.atA,P.atE,P.atC⟩
    exact order.impossible H failure theoremS ends inner girth sep pent ctx clean

end OppositeMarks
end Seven
