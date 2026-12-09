module

public import Draft.Core.ArmZone

@[expose] public section

/-!
# The family of all replacement paths at a selected arm set

Each ordinary arm contributes the diagonal key (a,a). Each adjacent pair
contributes the actual directed middle arc (a,b), once. Distinct physical
keys have disjoint arm sets, including when their exterior ports coincide.
-/

namespace Seven

open Finset

variable {G : ArcPin.ArcSet} {K V A : Finset ℕ}

theorem ArmZone.pair_same (Z : ArmZone G K V A) (ctx : TreeContext G K) (d : Subcubic G)
    (clean : NoGoodRun G K) {a b c e : ℕ} (first : (a,b) ∈ ArmZone.pairs G A)
    (last : (c,e) ∈ ArmZone.pairs G A) (shared : a=c ∨ a=e ∨ b=c ∨ b=e) : (a,b)=(c,e) := by
  obtain ⟨ab,ha,hb⟩ := mem_filter.1 first
  obtain ⟨ce,hc,he⟩ := mem_filter.1 last
  have unique {u x y : ℕ} (hu : u ∈ A) (hx : x ∈ A) (hy : y ∈ A) (ux : Nb G u x) (uy : Nb G u y) :=
    clean.unique_neighbour ctx.oriented d ctx.tree (Z.outer hu) (Z.outer hx) (Z.outer hy) ux uy
  rcases shared with rfl | rfl | rfl | rfl
  · exact Prod.ext rfl (unique ha hb he (Nb.of_mem ab) (Nb.of_mem ce))
  · have eq : b=c := unique ha hb hc (Nb.of_mem ab) (Nb.of_mem' ce)
    subst c
    exact False.elim (ctx.oriented _ _ ab ce)
  · have eq : a=e := unique hb ha he (Nb.of_mem' ab) (Nb.of_mem ce)
    subst e
    exact False.elim (ctx.oriented _ _ ab ce)
  · exact Prod.ext (unique hb ha hc (Nb.of_mem' ab) (Nb.of_mem' ce)) rfl

theorem ArmZone.private_keys (Z : ArmZone G K V A) (ctx : TreeContext G K) (d : Subcubic G)
    (clean : NoGoodRun G K) {i j : ℕ × ℕ} (hi : i ∈ keys G V A) (hj : j ∈ keys G V A)
    (shared : i.1=j.1 ∨ i.1=j.2 ∨ i.2=j.1 ∨ i.2=j.2) : i=j := by
  have separate {a b c : ℕ} (aIn : a ∈ singles G V A) (pair : (b,c) ∈ pairs G A) : a ≠ b ∧ a ≠ c := by
    obtain ⟨_,_,single⟩ := mem_singles.1 aIn
    obtain ⟨bc,hb,hc⟩ := mem_filter.1 pair
    exact ⟨fun eq => single c hc (eq.symm ▸ Nb.of_mem bc),fun eq => single b hb (eq.symm ▸ Nb.of_mem' bc)⟩
  rcases mem_keys.1 hi with ⟨eq,a⟩ | pair <;> rcases mem_keys.1 hj with ⟨eq',b⟩ | pair'
  · exact Prod.ext (by grind) (by grind)
  · have diff := separate a pair'
    grind
  · have diff := separate b pair
    grind
  · exact ArmZone.pair_same Z ctx d clean pair pair' shared

/-- All new arcs together with their physical sites on the deleted path. -/
structure MoveCatalog (G : ArcPin.ArcSet) (K V A : Finset ℕ) where
  family : MoveFamily G K (V ∪ A)
  names : ∀ m ∈ family.moves, (m.first,m.last) ∈ ArmZone.keys G V A ∧ m.firstSite ∈ V ∧ m.lastSite ∈ V
  complete : ∀ e ∈ ArmZone.keys G V A, ∃ m ∈ family.moves, (m.first,m.last)=e

noncomputable def ArmZone.catalog (Z : ArmZone G K V A) (ctx : TreeContext G K) (d : Subcubic G)
    (girth : Girth5 G) (clean : NoGoodRun G K) : MoveCatalog G K V A := by
  classical
  let keys := ArmZone.keys G V A
  let f := fun e : ↥keys => Classical.choose (Z.framed ctx d girth clean e.property)
  have spec (e : ↥keys) : (f e).first=e.val.1 ∧ (f e).last=e.val.2 ∧ (f e).firstSite ∈ V ∧ (f e).lastSite ∈ V ∧
      (f e).Valid G K (V ∪ A) := Classical.choose_spec (Z.framed ctx d girth clean e.property)
  let moves := keys.attach.image f
  have owned {m : LegMove} (hm : m ∈ moves) : ∃ e : ↥keys, f e=m := by
    obtain ⟨e,_,eq⟩ := mem_image.1 hm
    exact ⟨e,eq⟩
  have part (m : LegMove) (hm : m ∈ moves) (n : LegMove) (hn : n ∈ moves) (w : ℕ)
      (hw : w ∈ m.arms) (hw' : w ∈ n.arms) : m=n := by
    obtain ⟨e,rfl⟩ := owned hm
    obtain ⟨j,rfl⟩ := owned hn
    apply congrArg f (Subtype.ext (Z.private_keys ctx d clean e.property j.property ?_))
    simp only [LegMove.arms,mem_insert,mem_singleton,(spec e).1,(spec e).2.1,(spec j).1,(spec j).2.1] at hw hw'
    grind
  let F : MoveFamily G K (V ∪ A) := ⟨moves,fun m hm => by obtain ⟨e,rfl⟩ := owned hm; exact (spec e).2.2.2.2,part⟩
  refine ⟨F,?_,?_⟩
  · intro m hm
    obtain ⟨e,rfl⟩ := owned hm
    exact ⟨by rw [(spec e).1,(spec e).2.1]; exact e.property,(spec e).2.2.1,(spec e).2.2.2.1⟩
  · intro e he
    let i : ↥keys := ⟨e,he⟩
    exact ⟨f i,mem_image_of_mem _ (mem_attach ..),Prod.ext (spec i).1 (spec i).2.1⟩

end Seven
