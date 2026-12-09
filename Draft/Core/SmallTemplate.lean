module

public import Draft.Core.CapNames
public import Draft.Core.SeparatedCaps

@[expose] public section

/-!
# A common ten-site representation of all bounded obstructions

The two caps of a direct join occupy disjoint blocks of five names.
The elementary and sporadic models use the first eight names. Injectivity
is needed only on the support, including when a subdivision is absent.
-/

namespace Seven.Bounded
open SquareChain

abbrev ModelEdge := Fin 10 × Fin 10

def joined (a b : Cap) (r : Bool) : Finset ModelEdge :=
  ren (Fin.castAdd 5) a.arcs ∪ ren (Fin.natAdd 5) b.arcs ∪
    joins r (Fin.castAdd 5 a.first) (Fin.castAdd 5 a.second) (Fin.natAdd 5 b.first) (Fin.natAdd 5 b.second)

inductive Template : Finset ModelEdge → Prop
  | one {l : List PairTable.Edge} (shape : PairTable.Shape l) : Template (ren (Fin.castAdd 2) l.toFinset)
  | two (a b : Cap) (r : Bool) : Template (joined a b r)

def Complete (J : Finset ModelEdge) : Prop :=
  (∃ A, Template A ∧ (J=A ∨ ∃ e ∉ A, e.1 ∈ supp A ∧ e.2 ∈ supp A ∧ J=insert e A)) ∧
    Oriented J ∧ ∀ v ∈ supp J, deg J v=3

def Copy (A : Finset ModelEdge) (S : Finset (ℕ × ℕ)) : Prop :=
  ∃ g : Fin 10 → ℕ, Set.InjOn g (supp A) ∧ S=ren g A

private theorem joins_support {V : Type*} [DecidableEq V] (s : Bool) (a b p q v : V) :
    v ∈ supp (joins s a b p q) ↔ v=a ∨ v=b ∨ v=p ∨ v=q := by
  cases s <;> simp [joins,supp_insert,supp_singleton] <;> tauto

private theorem joined_support (a b : Cap) (r : Bool) : supp (joined a b r) =
    (supp a.arcs).image (Fin.castAdd 5) ∪ (supp b.arcs).image (Fin.natAdd 5) := by
  rw [joined,supp_union,supp_union,supp_ren,supp_ren]
  apply Finset.union_eq_left.2
  intro v hv
  rcases (joins_support ..).1 hv with rfl | rfl | rfl | rfl
  · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ a.terminals.1)
  · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ a.terminals.2)
  · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ b.terminals.1)
  · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ b.terminals.2)

private theorem paired_copy {S : Finset (ℕ × ℕ)} (pair : ShortPair S) : ∃ A, Template A ∧ Copy A S := by
  obtain ⟨L,R,x,y,u,v,r,lc,rc,disjoint,eq⟩ := pair
  obtain ⟨a,g,hg,hL,gx,gy⟩ := cap_copy lc
  obtain ⟨b,h,hh,hR,hu,hv⟩ := cap_copy rc
  let f := Fin.append g h
  have left : f ∘ (Fin.castAdd 5) = g := by funext i; exact Fin.append_left g h i
  have right : f ∘ (Fin.natAdd 5) = h := by funext i; exact Fin.append_right g h i
  have pointL (i : Fin 5) : f (Fin.castAdd 5 i) = g i := congrFun left i
  have pointR (i : Fin 5) : f (Fin.natAdd 5 i) = h i := congrFun right i
  have separate (i) (hi : i ∈ supp a.arcs) (j) (hj : j ∈ supp b.arcs) : g i ≠ h j := by
    have gi : g i ∈ supp L := by rw [hL,supp_ren]; exact Finset.mem_image_of_mem _ hi
    have hj' : h j ∈ supp R := by rw [hR,supp_ren]; exact Finset.mem_image_of_mem _ hj
    rintro same
    exact Finset.disjoint_left.1 disjoint (same ▸ gi) hj'
  refine ⟨_,.two a b r,f,?_,?_⟩
  · intro i hi j hj match'
    change i ∈ supp (joined a b r) at hi
    change j ∈ supp (joined a b r) at hj
    rw [joined_support,Finset.mem_union,Finset.mem_image,Finset.mem_image] at hi hj
    rcases hi with ⟨p,hp,rfl⟩ | ⟨p,hp,rfl⟩ <;> rcases hj with ⟨q,hq,rfl⟩ | ⟨q,hq,rfl⟩
    · exact congrArg (Fin.castAdd 5) (hg (by simpa only [pointL] using match'))
    · exact (separate p hp q hq (by simpa only [pointL,pointR] using match')).elim
    · exact (separate q hq p hp (by simpa only [pointL,pointR] using match'.symm)).elim
    · exact congrArg (Fin.natAdd 5) (hh (by simpa only [pointR] using match'))
  · rw [joined,ren_union,ren_union,ren_ren,ren_ren,left,right,ren_joins,← hL,← hR]
    simp only [pointL,pointR,gx,gy,hu,hv]
    simpa only [joins,links] using eq

private theorem first_copy {S : Finset (ℕ × ℕ)} {l : List PairTable.Edge}
    (copy : PairTable.Copy l S) : Copy (ren (Fin.castAdd 2) l.toFinset) S := by
  obtain ⟨g,inj,eq⟩ := copy
  let f := Fin.append g (fun _ : Fin 2 => (0:ℕ))
  have left : f ∘ (Fin.castAdd 2) = g := by funext i; exact Fin.append_left ..
  refine ⟨f,?_,?_⟩
  · intro i hi j hj same
    change i ∈ supp (ren (Fin.castAdd 2) l.toFinset) at hi
    change j ∈ supp (ren (Fin.castAdd 2) l.toFinset) at hj
    rw [supp_ren,Finset.mem_image] at hi hj
    obtain ⟨a,ha,rfl⟩ := hi
    obtain ⟨b,hb,rfl⟩ := hj
    exact congrArg (Fin.castAdd 2) (inj ha hb (by simpa [f] using same))
  · rwa [ren_ren,left,← arcsOf_eq_ren]

theorem template {S : Finset (ℕ × ℕ)}
    (finite : (∃ l, PairTable.Shape l ∧ PairTable.Copy l S) ∨ ShortPair S) :
    ∃ A, Template A ∧ Copy A S := by
  rcases finite with ⟨l,shape,copy⟩ | paired
  · exact ⟨_,.one shape,first_copy copy⟩
  · exact paired_copy paired

end Seven.Bounded
