module

public import Draft.Core.HexTrackLayout
public import Draft.Core.HexRequests

@[expose] public section

/-!
# The hexagon exterior and translation of its requests

Every axis is an actual surviving neighbour of the ring. The two path
ports are surviving neighbours of the corresponding sites. Translation
of an exterior colouring preserves the requested distinctions as well as
the directed constraints.
-/

namespace Seven.OppositeMarks

open AlternatingPath CleanWindow

variable {G : Arcs} {K : Finset ℕ} {v p : Fin 6 → ℕ} {site port : ℕ → ℕ} {d : ℕ} {m : Mode} {k : Kind}

def hexRemoved (m : Mode) (v : Fin 6 → ℕ) (site : ℕ → ℕ) (d : ℕ) := rimSet m (hexName v) ∪ sites site d

theorem HexTrack.shore (T : HexTrack m k G K v p d site port) (ctx : TreeContext G K) (cub : Subcubic G)
    (girth : Girth5 G) (clean : NoGoodRun G K) :
    let X := hexRemoved m v site d
    X ⊆ supp G ∧ 2 < X.card ∧ (∀ a, OuterAt G X (hexBoundary m p a)) ∧
      OuterAt G X (port 0) ∧ OuterAt G X (port d) := by
  let L := T.layout ctx cub girth clean
  let X := hexRemoved m v site d
  have size : m.length = 6 := by simp [Mode.length,T.hex]
  have rim (i : Fin 6) : v i ∈ X := by
    apply Finset.mem_union_left
    apply mem_rimSet.2 ⟨i.val,size.symm ▸ i.isLt,?_⟩
    exact congrArg v (Fin.ext (Nat.mod_eq_of_lt i.isLt))
  have side (i : ℕ) (hi : i ≤ d) : site i ∈ X := Finset.mem_union_right _ (mem_sites.2 ⟨i,hi,rfl⟩)
  have port_outer (i : ℕ) (hi : i ≤ d) : OuterAt G X (port i) := by
    refine ⟨Finset.notMem_union.2 ⟨(L.rimOffPath i hi).2,?_⟩,site i,side i hi,(T.ports.star i hi).nb₃.symm⟩
    intro bad
    obtain ⟨j,hj,eq⟩ := mem_sites.1 bad
    exact T.ports.outside i hi j hj eq.symm
  refine ⟨?_,Finset.two_lt_card.2 ⟨v 0,rim 0,v 1,rim 1,v 2,rim 2,T.ring.injective.ne (by decide),
    T.ring.injective.ne (by decide),T.ring.injective.ne (by decide)⟩,?_,port_outer 0 (by omega),port_outer d le_rfl⟩
  · intro x hx
    rcases Finset.mem_union.1 hx with ring | path
    · obtain ⟨i,_,eq⟩ := mem_rimSet.1 ring
      exact eq ▸ (T.ring.star (Fin.ofNat 6 i)).mem_supp
    · obtain ⟨i,hi,eq⟩ := mem_sites.1 path
      exact eq ▸ (T.ports.star i hi).mem_supp
  · intro a
    exact ⟨Finset.notMem_union.2 (L.boundaryOff a),v (axisIndex m a),rim _,(T.ring.star _).nb₃.symm⟩

def HexDemand (m : Mode) (start last q r z h : Colour) : Prop :=
  match m with
  | .v2 qo ro => q ≠ (if qo then last else start) ∧ (if ro then paley r z else paley h r)
  | .v1InIn => q ≠ start ∧ r ≠ last
  | .v1InOut => paley h q
  | .v1OutIn => paley z r
  | .leaf => paley q h
  | .pent .. => False

private theorem transfer {first last q r z h : Colour} {σ : Colour → Colour} (A : Aut σ)
    (zero : σ first = 0) (ask : HexDemand m first last q r z h) :
    Request m (σ last) (addr (σ q) (σ r) (σ z) (σ h)) := by
  obtain ⟨cq,cr,cz,ch⟩ := coords (σ q) (σ r) (σ z) (σ h)
  cases m with
  | pent => exact False.elim ask
  | v2 qo ro =>
    cases qo <;> cases ro <;> simp only [Request,ite_true,Bool.false_eq_true,ite_false,cq,cr,cz,ch,←zero] <;>
      exact ⟨A.injective.ne ask.1,A _ _ ask.2⟩
  | v1InIn => exact ⟨by rw [cq,←zero]; exact A.injective.ne ask.1, by rw [cr]; exact A.injective.ne ask.2⟩
  | v1InOut => simpa only [Request,ch,cq] using A h q ask
  | v1OutIn => simpa only [Request,cz,cr] using A z r ask
  | leaf => simpa only [Request,cq,ch] using A q h ask

theorem HexTrack.maps (T : HexTrack m k G K v p d site port) (ctx : TreeContext G K) (cub : Subcubic G)
    (girth : Girth5 G) (clean : NoGoodRun G K) (ok : Admissible m k) {f : ℕ → Colour}
    (old : QMap (del G (hexRemoved m v site d)) f)
    (ask : HexDemand m (f (port 0)) (f (port d)) (f (p 0)) (f (p 3))
      (f (hexBoundary m p .z)) (f (hexBoundary m p .h))) : Maps G := by
  let L := T.layout ctx cub girth clean
  obtain ⟨σ,aut,zero⟩ := exists_aut_label (f (port 0)) 0
  exact L.maps ok (old.aut aut) zero (transfer aut zero ask)

end Seven.OppositeMarks
