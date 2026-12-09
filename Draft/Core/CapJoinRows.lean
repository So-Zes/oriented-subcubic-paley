module

public import Draft.Core.CapJoin
public import Draft.Core.TightCaps

@[expose] public section

/-! # Reading the two tight end signatures of an actual cluster

Every physical run is accounted for by one of the end caps. On an
extra closing edge the relation is therefore either direct or an
ordinary mark, and the two joining edges are direct.
-/

namespace Seven

open Finset EndGate

namespace CapPlacement

variable {G E : ArcPin.ArcSet} {K X : Finset ℕ} (F : MoveFamily G K X) {a b : ℕ} (T : CapPlacement E a b)

noncomputable abbrev sig (f : ℕ → Label) := Bounded.Cap.signature F f T.back T.long T.name

theorem row {i : InducedClusters.Index F.graph} (f : ℕ → Label) (sub : E ⊆ InducedClusters.cluster i)
    (o : Oriented G) (d : Subcubic G) (legal : Oriented F.graph) (deg : Subcubic F.graph)
    (girth : Girth5 G) (sep : NoSharedPentagon G) (keep : LegMove → Bool)
    (ports : SquareChain.Attached (InducedClusters.cluster i) E a b) (test : F.PinTest keep (InducedClusters.cluster i) E)
    (one : (F.runOn E).card≤1) (tight : (F.effectiveOn keep (InducedClusters.cluster i) E).card+(F.runOn E).card=3) :
    Tight (kind T.long) (fun j => (T.sig F f j).cost) := by
  rw [T.image] at sub ports test one tight
  apply Bounded.Cap.signature_tight F f T.back T.long T.name T.injective sub o d legal deg girth sep keep
    ?_ test one tight
  simpa only [T.first,T.second] using ports

end CapPlacement

namespace SquareChain.CapJoin

variable {G S C : ArcPin.ArcSet} {K X : Finset ℕ} (F : MoveFamily G K X) (J : CapJoin S)

structure Labelled : Prop where
  left : ∀ f, Tight (kind J.left.long) (fun j => (J.left.sig F f j).cost)
  right : ∀ f, Tight (kind J.right.long) (fun j => (J.right.sig F f j).cost)
  clear : ∀ e ∈ J.seams, F.owner e=none
  outside : ∀ m ∈ F.moves, m.old ∉ S → m.first=m.last

theorem labelled {i : InducedClusters.Index F.graph} (sub : S ⊆ InducedClusters.cluster i) (keep : LegMove → Bool)
    (h : TightPair F keep (InducedClusters.cluster i) S (ChargeSlots.runs F).card)
    (o : Oriented G) (d : Subcubic G) (legal : Oriented F.graph) (deg : Subcubic F.graph)
    (girth : Girth5 G) (sep : NoSharedPentagon G) (test : F.PinTest keep (InducedClusters.cluster i) S) :
    ∃ J : CapJoin S, J.Labelled F := by
  obtain ⟨L,R,a,b,x,y,r,el,er,split,edges,one,two,runs,left,right,bare⟩ := h
  let C := InducedClusters.cluster i
  have ls : L ⊆ S := edges.symm ▸ (subset_union_left.trans subset_union_left)
  have rs : R ⊆ S := edges.symm ▸ (subset_union_right.trans subset_union_left)
  have js : links r a b x y ⊆ S := edges.symm ▸ subset_union_right
  have nb : Nb (links r a b x y) a x ∧ Nb (links r a b x y) b y := by cases r <;> simp [links,Nb]
  have ll := (Arm.cap el).sites
  have rr := (Arm.cap er).sites
  have pl : Attached C L a b := ⟨_,_,disjoint_right.1 split rr.1,disjoint_right.1 split rr.2,
    nb.1.mono (js.trans sub),nb.2.mono (js.trans sub)⟩
  have pr : Attached C R x y := ⟨_,_,disjoint_left.1 split ll.1,disjoint_left.1 split ll.2,
    nb.1.symm.mono (js.trans sub),nb.2.symm.mono (js.trans sub)⟩
  have dC := deg.mono (InducedClusters.subset i)
  obtain ⟨l⟩ := CapPlacement.exists_of_tight el pl (ls.trans sub) (InducedClusters.subset i) o dC legal girth sep keep (test.sub ls) left
  obtain ⟨t⟩ := CapPlacement.exists_of_tight er pr (rs.trans sub) (InducedClusters.subset i) o dC legal girth sep keep (test.sub rs) right
  let J : CapJoin S := ⟨L,R,a,b,x,y,r,l,t,split,edges⟩
  refine ⟨J,fun f => l.row F f (ls.trans sub) o d legal deg girth sep keep pl (test.sub ls) one left,
    fun f => t.row F f (rs.trans sub) o d legal deg girth sep keep pr (test.sub rs) two right,?_,?_⟩
  · intro e seam
    cases eq : F.owner e with
    | none => rfl
    | some m =>
      obtain ⟨hm,key⟩ := F.owner_found eq
      exact False.elim (bare m hm (key.symm ▸ seam))
  · have inc {A : ArcPin.ArcSet} : F.runOn A ⊆ ChargeSlots.runs F := fun m hm =>
      mem_filter.2 ⟨(mem_filter.1 hm).1,(mem_filter.1 hm).2.2⟩
    have counted : F.runOn L ∪ F.runOn R = ChargeSlots.runs F := by
      apply eq_of_subset_of_card_le (union_subset inc inc)
      rw [card_union_of_disjoint (F.runOn_disjoint split),runs]
    intro m hm fresh
    by_contra pair
    have seen : m ∈ ChargeSlots.runs F := mem_filter.2 ⟨hm,pair⟩
    rw [←counted,mem_union] at seen
    exact fresh (seen.elim (fun e => ls (mem_filter.1 e).2.1) (fun e => rs (mem_filter.1 e).2.1))

theorem Labelled.no_extra_run (shape : J.Labelled F) {e : ℕ × ℕ} (fresh : e ∉ S) (f : ℕ → Label) :
    (F.label f e).cost≠2 := by
  rw [F.label_width]
  cases eq : F.owner e with
  | none => decide +kernel
  | some m =>
    obtain ⟨hm,key⟩ := F.owner_found eq
    have single := shape.outside m hm (key.symm ▸ fresh)
    simp [MoveFamily.armWidth,single]

end SquareChain.CapJoin
end Seven
