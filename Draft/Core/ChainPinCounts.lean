module

public import Draft.Core.SquarePins

@[expose] public section

/-! # Counting effective moves on an entire paired chain

Each end contributes two distinct pin operations. A run-free end gives
one more. A chain beyond the two-cap case has another operation on its
intervening square. These subsets are disjoint inside the actual cluster.
-/

namespace Seven

open Finset

variable {G C E S : ArcPin.ArcSet} {K X : Finset ℕ} {F : MoveFamily G K X}
namespace MoveFamily

def plain (F : MoveFamily G K X) (E : ArcPin.ArcSet) := ∀ m ∈ F.moves, m.old∈E → m.first=m.last

def runOn (F : MoveFamily G K X) (E : ArcPin.ArcSet) := F.moves.filter (fun m => m.old∈E ∧ m.first≠m.last)

theorem PinTest.sub {keep : LegMove → Bool} (h : F.PinTest keep C S) (sub : E ⊆ S) : F.PinTest keep C E :=
  fun m hm e => h m hm (sub e)

theorem plain_sub (h : F.plain S) (sub : E ⊆ S) : F.plain E := fun m hm e => h m hm (sub e)

theorem end_plain {A B : ArcPin.ArcSet} (aS : A ⊆ S) (bS : B ⊆ S) (sep : Disjoint (supp A) (supp B))
    (few : (F.runOn S).card≤1) : F.plain A ∨ F.plain B := by
  classical
  by_contra! neither
  simp only [plain,not_forall] at neither
  obtain ⟨⟨m,hm,mA,run⟩,⟨t,ht,tB,run'⟩⟩ := neither
  have same := card_le_one.1 few m (mem_filter.2 ⟨hm,aS mA,run⟩) t (mem_filter.2 ⟨ht,bS tB,run'⟩)
  exact disjoint_left.1 sep (fst_mem_supp mA) (same.symm ▸ fst_mem_supp tB)

theorem effectiveOn_mono (keep : LegMove → Bool) (sub : E ⊆ S) : F.effectiveOn keep C E ⊆ F.effectiveOn keep C S := by
  classical
  intro m h
  obtain ⟨mem,e,ok⟩ := mem_filter.1 h
  exact mem_filter.2 ⟨mem,sub e,ok⟩

theorem effectiveOn_sep {A B : ArcPin.ArcSet} (keep : LegMove → Bool) (sep : Disjoint (supp A) (supp B)) :
    Disjoint (F.effectiveOn keep C A) (F.effectiveOn keep C B) := by
  classical
  exact disjoint_left.2 fun _ a b =>
    disjoint_left.1 sep (fst_mem_supp (mem_filter.1 a).2.1) (fst_mem_supp (mem_filter.1 b).2.1)

end MoveFamily

namespace SquareChain

theorem OpenCap.pins (open' : OpenCap C E) (sub : E ⊆ C) (shore : C ⊆ F.graph)
    (o : Oriented G) (d : Subcubic C) (legal : Oriented F.graph) (girth : Girth5 G) (sep : NoSharedPentagon G)
    (keep : LegMove → Bool) (test : F.PinTest keep C E) :
    2 ≤ (F.effectiveOn keep C E).card ∧ (F.plain E → 3 ≤ (F.effectiveOn keep C E).card) := by
  obtain ⟨a,b,end',ports⟩ := open'
  obtain ⟨T,first,last⟩ := Seven.EndPiece.cap_frame end'
  have exposed : T.Exposed C := by simpa only [CapFrame.Exposed,first,last,Attached] using ports
  have charge := T.charges o legal keep sub shore d exposed test
  have size := T.size_keys o legal (sub.trans shore) girth sep
  exact ⟨size.1.trans charge,fun plain => (size.2 plain).trans charge⟩

theorem Paired.pin_count (pair : Paired S) (sub : S ⊆ C) (shore : C ⊆ F.graph)
    (o : Oriented G) (d : Subcubic C) (legal : Oriented F.graph) (girth : Girth5 G) (sep : NoSharedPentagon G)
    (keep : LegMove → Bool) (test : F.PinTest keep C S) :
    let e := (F.effectiveOn keep C S).card
    4≤e ∧ ((F.runOn S).card≤1 → 5≤e) ∧ (F.plain S → 6≤e) ∧
      (¬ShortPair S → 5≤e ∧ ((F.runOn S).card≤1 → 6≤e) ∧ (F.plain S → 7≤e)) := by
  obtain ⟨A,aS,B,bS,left,right,ab,inside⟩ := pair.exposed sub
  let T (A : ArcPin.ArcSet) := F.effectiveOn keep C A
  have a := left.pins (aS.trans sub) shore o d legal girth sep keep (test.sub aS)
  have b := right.pins (bS.trans sub) shore o d legal girth sep keep (test.sub bS)
  have dis := MoveFamily.effectiveOn_sep (F := F) (C := C) keep ab
  have lower : (T A).card+(T B).card ≤ (T S).card := by
    rw [←card_union_of_disjoint dis]
    exact card_le_card (union_subset (MoveFamily.effectiveOn_mono keep aS) (MoveFamily.effectiveOn_mono keep bS))
  have a₂ : 2≤(T A).card := a.1
  have b₂ : 2≤(T B).card := b.1
  have a₃ (plain : F.plain A) : 3≤(T A).card := a.2 plain
  have b₃ (plain : F.plain B) : 3≤(T B).card := b.2 plain
  have five (few : (F.runOn S).card≤1) : 5≤(T A).card+(T B).card := by
    rcases MoveFamily.end_plain aS bS ab few with first | last
    · have := a₃ first; omega
    · have := b₃ last; omega
  have six (plain : F.plain S) : 6≤(T A).card+(T B).card := by
    have h1 := a₃ (MoveFamily.plain_sub plain aS)
    have h2 := b₃ (MoveFamily.plain_sub plain bS)
    omega
  change 4≤(T S).card ∧ _
  refine ⟨by omega,fun h => (five h).trans lower,fun h => (six h).trans lower,?_⟩
  intro long
  obtain ⟨Q,qS,q,aq,bq⟩ := inside.resolve_left long
  obtain ⟨m,hm⟩ := q.pin (qS.trans sub) shore legal d girth keep (test.sub qS)
  have both : m ∉ T A ∪ T B := by
    intro used
    rcases mem_union.1 used with i | i
    · exact disjoint_left.1 (MoveFamily.effectiveOn_sep keep aq) i hm
    · exact disjoint_left.1 (MoveFamily.effectiveOn_sep keep bq) i hm
  have plus := card_le_card (insert_subset (MoveFamily.effectiveOn_mono keep qS hm)
      (union_subset (MoveFamily.effectiveOn_mono keep aS) (MoveFamily.effectiveOn_mono keep bS)) :
        insert m (T A ∪ T B) ⊆ T S)
  rw [card_insert_of_notMem both,card_union_of_disjoint dis] at plus
  have extra : (T A).card + (T B).card + 1 ≤ (T S).card := plus
  change 5 ≤ (T S).card ∧ ((F.runOn S).card ≤ 1 → 6 ≤ (T S).card) ∧ (F.plain S → 7 ≤ (T S).card)
  exact ⟨by omega,fun few => by have := five few; omega,fun plain => by have := six plain; omega⟩

end SquareChain
end Seven
