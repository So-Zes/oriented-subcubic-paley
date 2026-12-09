module

public import Draft.Core.GateCoreStencil
public import Draft.Core.GatePunctures
public import Draft.Core.CapEffective

@[expose] public section

/-! # Punctured colourings of the physical elementary cluster

The numbered colour map is carried to the support of the full cluster.
This retains its values at both punctured ends even if the deletion
removes an endpoint from the support of the punctured graph.
-/

namespace Seven.LegMove

theorem active_of_puncture {C : ArcPin.ArcSet} (m : LegMove) (keep : Bool) {f : ℕ → Fin 7}
    (old : m.old ∈ C) (fresh : (m.pin keep).middle ∉ supp C)
    (maps : QMap (C.erase m.old) f) (unequal : m.first=m.last → f m.right≠f m.left) :
    (m.pin keep).Effective C := by
  let p := m.pin keep
  have used : p.old ∈ C := by simpa only [p,pin_old] using old
  have erased : QMap (C.erase p.old) f := by simpa only [p,pin_old] using maps
  have test : p.fromLeft=p.fromRight ↔ m.first≠m.last := by
    cases keep <;> by_cases eq : m.first=m.last <;> simp [p,pin,eq]
  by_cases pair : m.first≠m.last
  · change (if p.fromLeft=p.fromRight then Maps (C.erase p.old) else Maps (p.expand C))
    rw [ite_eq_left (test.2 pair)]
    exact ⟨f,erased⟩
  · have one : m.first=m.last := Classical.not_not.1 pair
    have diff : f p.left≠f p.right := by simpa only [p,pin,ite_eq_left one] using unequal one
    obtain ⟨c,left,right⟩ := exists_between diff p.fromLeft p.fromRight
    change (if p.fromLeft=p.fromRight then Maps (C.erase p.old) else Maps (p.expand C))
    rw [ite_eq_right (fun h => pair (test.1 h))]
    exact ArcPin.maps_of_contacts used fresh erased left right

end Seven.LegMove

namespace Seven.GateCore

open Finset PairTable GateTable

namespace Printing

variable {G C : ArcPin.ArcSet} {K X : Finset ℕ} {F : MoveFamily G K X}

def key (A : Printing C) (e : Edge) := (A.name e.1,A.name e.2)

theorem key_inj (A : Printing C) {e f : Edge} (he : e ∈ (arcs A.kind).toFinset)
    (hf : f ∈ (arcs A.kind).toFinset) (eq : A.key e=A.key f) : e=f := by
  obtain ⟨left,right⟩ := Prod.mk.inj eq
  exact Prod.ext (A.injective (fst_mem_supp he) (fst_mem_supp hf) left)
    (A.injective (snd_mem_supp he) (snd_mem_supp hf) right)

theorem key_mem (A : Printing C) {e : Edge} (he : e ∈ (arcs A.kind).toFinset) : A.key e ∈ C := by
  exact (congrArg (fun E => A.key e ∈ E) A.graph).mpr (map_mem_ren he)

theorem key_surj (A : Printing C) {q : ℕ × ℕ} (hq : q ∈ C) :
    ∃ e ∈ (arcs A.kind).toFinset, A.key e=q := by
  rw [A.graph] at hq
  exact mem_ren.1 hq

theorem puncture (A : Printing C) {e : Edge} (listed : e ∈ arcs A.kind) (paired : Bool)
    (good : useful A.kind paired e=true) : ∃ g : ℕ → Fin 7, QMap (C.erase (A.key e)) g ∧
      (paired=false → g (A.name e.1)≠g (A.name e.2)) := by
  classical
  obtain ⟨f,check,neq⟩ := maskPuncture A.kind paired e listed good
  let core := supp (arcs A.kind).toFinset
  let g (v : ℕ) := if h : ∃ z ∈ core, A.name z=v then f h.choose else 0
  have atName {z : Fin 8} (hz : z ∈ core) : g (A.name z)=f z := by
    have ex : ∃ k ∈ core, A.name k=A.name z := ⟨z,hz,rfl⟩
    simp only [g,dite_eq_left ex,A.injective ex.choose_spec.1 hz ex.choose_spec.2]
  have inModel := List.mem_toFinset.2 listed
  refine ⟨g,?_,?_⟩
  · intro q hq
    obtain ⟨ne,member⟩ := mem_erase.1 hq
    obtain ⟨k,hk,rfl⟩ := A.key_surj member
    change paley (g (A.name k.1)) (g (A.name k.2))
    rw [atName (fst_mem_supp hk),atName (snd_mem_supp hk)]
    exact check k (mem_erase.2 ⟨fun h => ne (congrArg A.key h),hk⟩)
  · rw [atName (fst_mem_supp inModel),atName (snd_mem_supp inModel)]
    exact neq

variable {i : InducedClusters.Index F.graph} (A : Printing (InducedClusters.cluster i))

theorem active_move (keep : LegMove → Bool) {e : Edge} (he : e ∈ goodKeys A.kind (mode F A.name)) :
    ∃ m ∈ F.effectiveOn keep (InducedClusters.cluster i) (InducedClusters.cluster i), m.old=A.key e := by
  classical
  obtain ⟨listed,good⟩ := mem_filter.1 he
  cases on : F.atEdge (A.name e.1,A.name e.2) with
  | none => simp [goodFlag,mode,on] at good
  | some m =>
    obtain ⟨hm,keyEq⟩ := F.atEdge_some on
    have key' : m.old=A.key e := keyEq
    have present := key'.symm ▸ A.key_mem listed
    have bit : useful A.kind (decide (m.first≠m.last)) e=true := by
      by_cases eq : m.first=m.last <;> simpa [goodFlag,mode,on,eq] using good
    obtain ⟨f,maps,sep⟩ := A.puncture (List.mem_toFinset.1 listed) _ bit
    have active : (m.pin (keep m)).Effective (InducedClusters.cluster i) := by
      apply m.active_of_puncture (keep m) present (fun h => (F.pin_sites hm _).2.2 (supp_mono (InducedClusters.subset i) h))
        (key'.symm ▸ maps)
      intro eq
      obtain ⟨x,y⟩ := Prod.mk.inj keyEq
      rw [x,y]
      exact sep (by simp [eq])
    exact ⟨m,mem_filter.2 ⟨hm,present,active⟩,key'⟩

end Printing
end Seven.GateCore
