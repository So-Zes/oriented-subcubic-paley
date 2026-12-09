module

public import Draft.Core.JoiningPins

@[expose] public section

/-! # The E0/E1 split and the unmarked joining arcs

For a tight fork, adding the global number of runs to the cluster's
number of effective elements gives at most six. Both caps spend their
full allowance. Every run belongs to one of them and a join cannot
carry another effective element.
-/

namespace Seven

open Finset

namespace MoveFamily

variable {G E C S : ArcPin.ArcSet} {K X : Finset ℕ} {F : MoveFamily G K X}

theorem plain_of_zero (zero : (F.runOn E).card=0) : F.plain E := by
  intro m hm key
  by_contra ne
  have present := card_pos.2 (show (F.runOn E).Nonempty from ⟨m,mem_filter.2 ⟨hm,key,ne⟩⟩)
  omega

theorem runOn_mono (e : E ⊆ S) : F.runOn E ⊆ F.runOn S :=
  fun _ h => by obtain ⟨m,key,pair⟩ := mem_filter.1 h; exact mem_filter.2 ⟨m,e key,pair⟩

theorem runOn_disjoint {L R : ArcPin.ArcSet} (sep : Disjoint (supp L) (supp R)) :
    Disjoint (F.runOn L) (F.runOn R) :=
  disjoint_left.2 (fun _ a b => disjoint_left.1 sep (fst_mem_supp (mem_filter.1 a).2.1) (fst_mem_supp (mem_filter.1 b).2.1))

end MoveFamily

namespace SquareChain
open ChainEnds

variable {G C S : ArcPin.ArcSet} {K X : Finset ℕ} {F : MoveFamily G K X}

def TightPair (F : MoveFamily G K X) (keep : LegMove → Bool) (C S : ArcPin.ArcSet) (allRuns : ℕ) : Prop :=
  ∃ L R a b x y r, EndPiece L a b ∧ EndPiece R x y ∧ Disjoint (supp L) (supp R) ∧ S=L ∪ R ∪ links r a b x y ∧
    (F.runOn L).card≤1 ∧ (F.runOn R).card≤1 ∧ (F.runOn L).card+(F.runOn R).card=allRuns ∧
    (F.effectiveOn keep C L).card+(F.runOn L).card=3 ∧ (F.effectiveOn keep C R).card+(F.runOn R).card=3 ∧
    ∀ m ∈ F.moves, m.old ∉ links r a b x y

private theorem slots {a b p q e t : ℕ}
    (a₂ : 2≤a) (b₂ : 2≤b) (a₃ : p=0 → 3≤a) (b₃ : q=0 → 3≤b) (sum : a+b≤e)
    (runs : p+q≤t) (tight : e+t≤6) : p≤1 ∧ q≤1 ∧ p+q=t ∧ a+p=3 ∧ b+q=3 ∧ e=a+b := by
  by_cases hp : p=0 <;> by_cases hq : q=0 <;> omega

theorem ShortPair.tight {keep : LegMove → Bool} {allRuns : ℕ} (pair : ShortPair S) (sub : S ⊆ C)
    (shore : C ⊆ F.graph) (o : Oriented G) (d : Subcubic C) (legal : Oriented F.graph)
    (girth : Girth5 G) (sep : NoSharedPentagon G) (test : F.PinTest keep C S)
    (runs : (F.runOn S).card ≤ allRuns) (tight : (F.effectiveOn keep C S).card+allRuns≤6) :
    TightPair F keep C S allRuns := by
  classical
  obtain ⟨L,R,a,b,x,y,r,left,right,dis,split⟩ := pair
  have lS : L ⊆ S := split.symm ▸ (subset_union_left.trans subset_union_left)
  have rS : R ⊆ S := split.symm ▸ (subset_union_right.trans subset_union_left)
  have jS : links r a b x y ⊆ S := split.symm ▸ subset_union_right
  have ax : Nb (links r a b x y) a x := by cases r <;> simp [links,Nb]
  have by' : Nb (links r a b x y) b y := by cases r <;> simp [links,Nb]
  have l := (Arm.cap left).sites
  have k := (Arm.cap right).sites
  have openL : OpenCap C L := ⟨a,b,left,x,y,disjoint_right.1 dis k.1,disjoint_right.1 dis k.2,
    ax.mono (jS.trans sub),by'.mono (jS.trans sub)⟩
  have openR : OpenCap C R := ⟨x,y,right,a,b,disjoint_left.1 dis l.1,disjoint_left.1 dis l.2,
    ax.symm.mono (jS.trans sub),by'.symm.mono (jS.trans sub)⟩
  have aa := openL.pins (lS.trans sub) shore o d legal girth sep keep (test.sub lS)
  have bb := openR.pins (rS.trans sub) shore o d legal girth sep keep (test.sub rS)
  let A := F.effectiveOn keep C L
  let B := F.effectiveOn keep C R
  let U := F.effectiveOn keep C S
  have one : A ∪ B ⊆ U := union_subset (MoveFamily.effectiveOn_mono keep lS) (MoveFamily.effectiveOn_mono keep rS)
  have ab : Disjoint A B := MoveFamily.effectiveOn_sep keep dis
  have combined : A.card+B.card≤U.card := (card_union_of_disjoint ab) ▸ card_le_card one
  have rs := card_le_card (union_subset (MoveFamily.runOn_mono (F := F) lS) (MoveFamily.runOn_mono rS))
  rw [card_union_of_disjoint (MoveFamily.runOn_disjoint dis)] at rs
  obtain ⟨p,q,total,aa',bb',full⟩ := slots aa.1 bb.1 (fun z => aa.2 (MoveFamily.plain_of_zero z))
    (fun z => bb.2 (MoveFamily.plain_of_zero z)) combined (rs.trans runs) tight
  refine ⟨L,R,a,b,x,y,r,left,right,dis,split,p,q,total,aa',bb',?_⟩
  intro m hm joins
  have static := join_clear left right dis (legal.mono shore) d (lS.trans sub) (rS.trans sub) (jS.trans sub) joins
  have charge : m ∈ U := mem_filter.2 ⟨hm,jS joins,test m hm (jS joins) (fun _ => static)⟩
  have absent := join_outside left right dis joins
  have missing : m ∉ A ∪ B := fun h => (mem_union.1 h).elim (fun x => absent.1 (mem_filter.1 x).2.1)
    (fun x => absent.2 (mem_filter.1 x).2.1)
  have less := card_le_card (insert_subset charge one)
  rw [card_insert_of_notMem missing,card_union_of_disjoint ab] at less
  change U.card = A.card + B.card at full
  change A.card + B.card + 1 ≤ U.card at less
  omega

end SquareChain
end Seven
