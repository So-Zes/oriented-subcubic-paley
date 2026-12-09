module

public import Draft.Core.GateNeighbours

@[expose] public section

/-!
# Applying a table of unconditional and short directed gate rows

The physical boundary directions select a row. Each numerical row either
covers all of those signed assignments or specifies two ports whose
neighbours are adjacent in the subdivided model.
-/

namespace Seven.GateTable

open Finset

theorem Port.in_range {P : Stencil} {p : Port} (proper : p.Proper P.kinds) :
    p.slot < P.ports.length := by
  cases p with
  | first j => simpa [Port.Proper,Port.slot,Stencil.kinds] using proper
  | last j =>
    have tag : P.kinds[j]? = some .run := proper
    obtain ⟨hj,_⟩ := List.getElem?_eq_some_iff.1 tag
    simpa [Port.slot,Stencil.kinds] using hj

def signsOf (N : Names) (n : ℕ) : Fin (2^n) :=
  let bits := BitVec.ofBoolListLE (List.ofFn fun j : Fin n => N.toward j.val)
  ⟨bits.toNat,by simpa [bits] using bits.isLt⟩

theorem signsOf_bit (N : Names) {n j : ℕ} (hj : j<n) :
    (signsOf N n).val.testBit j = N.toward j := by
  unfold signsOf
  rw [BitVec.testBit_toNat,BitVec.getLsbD_ofBoolListLE,List.getD_eq_getElem _ _ (by simpa using hj)]
  simp

namespace Physical

variable {G : ArcPin.ArcSet} {K X : Finset ℕ} {F : MoveFamily G K X}
    {i : InducedClusters.Index F.graph} {P : Stencil} {φ : ℕ → ℕ} (H : Physical F P φ i)

include H in
theorem skeleton_eq : skeleton P.edges.toFinset P.state = skeleton P.edges.toFinset (mode F φ) := by
  apply Finset.biUnion_congr rfl
  intro e he
  rw [H.kinds e (List.mem_toFinset.1 he)]

include H in
theorem read_bank (o : Oriented G) (clean : NoGoodRun G K) (d : Subcubic G)
    (legal : Oriented F.graph) (girth : Girth5 G) (cubic : ∀ v ∈ supp G, deg G v=3)
    (sites : ∀ m ∈ F.moves, m.firstSite ∈ X ∧ m.lastSite ∈ X)
    (inhabited : (supp (InducedClusters.cluster i)).Nonempty) (bank : P.RowBank) :
    F.GateRow o clean (InducedClusters.cluster i) := by
  let N := P.names φ (contacts F o clean i φ)
  let directions := signsOf N P.ports.length
  have known : ∀ j < P.kinds.length, P.kinds[j]? ≠ some .run →
      directions.val.testBit j = N.toward j := by
    intro j hj _
    exact signsOf_bit N (by simpa [Stencil.kinds] using hj)
  obtain ⟨words,bad,table,all⟩ := bank
  have listing := H.match_rules o clean d legal girth sites
  cases all directions with
  | full forbidden =>
    obtain ⟨v,hv⟩ := inhabited
    exact MoveFamily.GateRow.full F o clean _ ⟨v,mem_union_left _ hv⟩
      (unsigned_row N listing P.tagged table forbidden known)
  | short a b pa pb near forbidden =>
    obtain ⟨aOut,uIn,ua⟩ := H.port_boundary o clean d legal girth cubic sites a (Port.in_range (P:=P) pa)
    obtain ⟨bOut,vIn,vb⟩ := H.port_boundary o clean d legal girth cubic sites b (Port.in_range (P:=P) pb)
    rw [H.skeleton_eq] at near
    have sub : ren φ P.edges.toFinset ⊆ F.graph := H.copy ▸ InducedClusters.subset i
    have uv := near.imp (placed_edges F φ sub _) (placed_edges F φ sub _)
    exact MoveFamily.GateRow.adjacent F o clean _ girth ua uv vb uIn vIn aOut bOut
      (requested_row N listing P.tagged table pa pb forbidden known)

end Physical
end Seven.GateTable
