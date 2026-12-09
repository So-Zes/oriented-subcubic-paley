module

public import Draft.Core.LegMove
public import Draft.Core.OppositeRuns
public import Draft.Core.OppositeMark

@[expose] public section

/-!
# Orientation of the selected marked graph

A new shore arc cannot be opposite to an old arc. Opposite single marks
would give a four-cycle. The remaining two cases build the actual directed
pentagon or hexagon of the opposite-mark lemmas.
-/

namespace Seven.MoveFamily

variable {G : ArcPin.ArcSet} {K X : Finset ℕ} {n u w : ℕ} {mid : List ℕ} {branch : Option (ℕ × ℕ)}
variable {F : MoveFamily G K X} {m t : LegMove}

private theorem against_single (hm : m ∈ F.moves) (ht : t ∈ F.moves)
    (atLeft : t.right = m.left) (atRight : t.left = m.right)
    (run : ArmRun G K m.firstSite m.first m.last m.lastSite)
    (sa : Star G m.first m.firstSite m.last m.left) (sb : Star G m.last m.lastSite m.first m.right)
    (single : t.first=t.last) (inside : t.firstSite ∈ K) (away : t.first ∉ K)
    (st : Star G t.first t.firstSite t.left t.right) (failure : CoreFailure n G) (theoremS : Stmt.ObstructionTheorem)
    (ends : ShortAfterErase) (girth : Girth5 G) (sep : NoSharedPentagon G) (pent : PentagonBlocks G)
    (ctx : TreeContext G K) (clean : NoGoodRun G K) : False := by
  have entered : (m.right,t.first) ∈ G := atRight ▸ (F.valid _ ht).incoming
  have left : (t.first,m.left) ∈ G := by simpa only [←single,atLeft] using (F.valid _ ht).outgoing
  obtain ⟨_,_,H⟩ := OppositeMark.ends ctx.oriented ctx.cubic run sa sb
    (by simpa only [atRight,atLeft] using st) inside away (F.valid _ hm).incoming (F.valid _ hm).outgoing entered left
  exact H.impossible failure theoremS ends girth sep pent ctx clean

theorem oriented (F : MoveFamily G K X) (legs : TreeLegs G K u w mid branch) (failure : CoreFailure n G)
    (theoremS : Stmt.ObstructionTheorem) (ends : ShortAfterErase) (inner : ObstructionTipSquare) (girth : Girth5 G)
    (sep : NoSharedPentagon G) (pent : PentagonBlocks G) (ctx : TreeContext G K) (clean : NoGoodRun G K)
    (sel : (legs.runIndex girth).Selection)
    (marked : ∀ m ∈ F.moves, m.first ≠ m.last → sel.marked (m.first,m.last))
    (visible : ∀ m ∈ F.moves, m.firstSite ∈ u :: (mid ++ [w]) ∧ m.lastSite ∈ u :: (mid ++ [w])) : Oriented F.graph := by
  have newOld {m : LegMove} (hm : m ∈ F.moves) : (m.left,m.right) ∉ del G X :=
    fun h => (F.valid _ hm).remote girth (Nb.of_mem (del_subset h))
  intro x y xy yx
  rcases Finset.mem_union.1 xy with old | add <;> rcases Finset.mem_union.1 yx with back | other
  · exact ctx.oriented _ _ (del_subset old) (del_subset back)
  · obtain ⟨m,hm,eq⟩ := Finset.mem_image.1 other
    obtain ⟨r,l⟩ := Prod.mk.inj eq
    exact newOld hm (by simpa only [r,l] using old)
  · obtain ⟨m,hm,eq⟩ := Finset.mem_image.1 add
    obtain ⟨r,l⟩ := Prod.mk.inj eq
    exact newOld hm (by simpa only [r,l] using back)
  · obtain ⟨m,hm,eq⟩ := Finset.mem_image.1 add
    obtain ⟨t,ht,eq'⟩ := Finset.mem_image.1 other
    obtain ⟨r,l⟩ := Prod.mk.inj eq
    obtain ⟨r',l'⟩ := Prod.mk.inj eq'
    have left : t.right=m.left := r'.trans l.symm
    have right : t.left=m.right := l'.trans r.symm
    have M := F.valid _ hm
    have T := F.valid _ ht
    rcases M.shape with ⟨same,_,ai,ao,as⟩ | ⟨A,aa,ab⟩ <;> rcases T.shape with ⟨equal,_,bi,bo,bs⟩ | ⟨B,ba,bb⟩
    · have diff : m.first ≠ t.first := by
        intro e
        have sameMove := F.private_arms m hm t ht m.first (by simp [LegMove.arms]) (by simp [LegMove.arms,e])
        exact m.apart (sameMove.symm ▸ right)
      apply girth.four m.left m.first m.right t.first m.apart diff (Nb.of_mem M.incoming)
        (by simpa only [←same] using Nb.of_mem M.outgoing) (right ▸ Nb.of_mem T.incoming)
      simpa only [←equal,left] using Nb.of_mem T.outgoing
    · exact against_single ht hm right.symm left.symm B ba bb same ai ao as failure theoremS ends girth sep pent ctx clean
    · exact against_single hm ht left right A aa ab equal bi bo bs failure theoremS ends girth sep pent ctx clean
    · obtain ⟨_,_,H⟩ := OppositeRuns.ends ctx.oriented ctx.cubic girth A B aa ab
        (by simpa only [right] using ba) (by simpa only [left] using bb) M.incoming M.outgoing
        (right ▸ T.incoming) (left ▸ T.outgoing)
      exact H.impossible legs failure theoremS ends inner girth sep pent ctx clean sel
        (marked m hm (ctx.oriented.ne_of_nb (Nb.of_mem A.middle)))
        (marked t ht (ctx.oriented.ne_of_nb (Nb.of_mem B.middle)))
        (visible m hm).1 (visible m hm).2 (visible t ht).1 (visible t ht).2

end Seven.MoveFamily
