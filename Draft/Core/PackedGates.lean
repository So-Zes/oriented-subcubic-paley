module

public import Draft.Core.GatePackedModel
public import Draft.Core.PrintedGateBudget

@[expose] public section

/-!
# A finite ternary index for every physical elementary gate

The modes of the printed arcs form a base-three word, in the order of
`GateCore.arcs`. Reading it recovers all marked and paired incidences,
the two numerical budget counts and the subdivided graph of the gate.
-/

namespace Seven.GateCore

open GateTable PairTable Finset

theorem pack_lt {α : Type*} (st : α → Mode) (es : List α) : pack st es < 3^es.length := by
  induction es with
  | nil => exact Nat.zero_lt_one
  | cons e es ih =>
    rw [pack,List.length_cons,Nat.pow_succ]
    have small : symbol (st e) < 3 := by cases st e <;> decide
    omega

theorem unpack_pack {α : Type*} [DecidableEq α] (st : α → Mode) {es : List α} {v : α} (hv : v ∈ es) :
    unpack es (pack st es) v=st v := by
  induction es with
  | nil => simp at hv
  | cons e es ih =>
    have small : symbol (st e) < 3 := by cases st e <;> decide
    by_cases head : e=v
    · subst e
      rw [pack,unpack,ite_eq_left rfl,show (symbol (st v)+3*pack st es)%3=symbol (st v) by omega]
      cases st v <;> rfl
    · rw [pack,unpack,ite_eq_right head,show (symbol (st e)+3*pack st es)/3=pack st es by omega]
      exact ih ((List.mem_cons.1 hv).resolve_left (Ne.symm head))

theorem budget_congr {j : Tag} {s t : Edge → Mode} (agree : ∀ e ∈ arcs j, s e=t e) :
    RowBudget j s ↔ RowBudget j t := by
  have run : runKeys j s=runKeys j t := by
    apply Finset.filter_congr
    intro e he
    rw [agree e (List.mem_toFinset.1 he)]
  have good : goodKeys j s=goodKeys j t := by
    apply Finset.filter_congr
    intro e he
    simp only [goodFlag,agree e (List.mem_toFinset.1 he)]
  simp only [RowBudget,run,good]

theorem skeleton_congr {j : Tag} {s t : Edge → Mode} (agree : ∀ e ∈ arcs j, s e=t e) :
    skeleton (arcs j).toFinset s=skeleton (arcs j).toFinset t := by
  apply Finset.biUnion_congr rfl
  intro e he
  rw [agree e (List.mem_toFinset.1 he)]

namespace Printing

variable {G : ArcPin.ArcSet} {K X : Finset ℕ} {F : MoveFamily G K X} {i : InducedClusters.Index F.graph}
    (A : Printing (InducedClusters.cluster i))

noncomputable def code : ℕ := pack (mode F A.place) (numbers A.kind)

theorem code_lt : A.code < 3^(arcs A.kind).length := by simpa [code,numbers] using pack_lt (mode F A.place) (numbers A.kind)

theorem code_mode (e : Edge) (he : e ∈ arcs A.kind) : packedMode A.kind A.code e=mode F A.name e := by
  have named : (e.1.val,e.2.val) ∈ numbers A.kind := List.mem_map_of_mem (f:=fun a : Edge => (a.1.val,a.2.val)) he
  have read := unpack_pack (mode F A.place) named
  simpa only [packedMode,code,mode,A.at_index] using read

theorem code_physical : Physical F (packedStencil A.kind A.code) A.place i := by
  obtain ⟨copy,inj,_,lower,tips',listed⟩ := A.physical (F:=F)
  exact ⟨copy,inj,fun _ he => unpack_pack (mode F A.place) he,lower,tips',listed⟩

end Printing
end Seven.GateCore

namespace Seven.LegCut

open Finset GateCore InducedClusters GateTable

variable {G : ArcPin.ArcSet} {K : Finset ℕ} {u w : ℕ} {mid : List ℕ} {br : Option (ℕ × ℕ)}
    {legs : TreeLegs G K u w mid br} {girth : Girth5 G} {sel : (legs.runIndex girth).Selection}
    (T : MoveCatalog G K (sites sel) (arms sel)) (ctx : TreeContext G K) (d : Subcubic G)
    (clean : NoGoodRun G K) (hK : K ⊆ supp G) (legal : Oriented T.family.graph) (dH : Subcubic T.family.graph)
    (same : SameSupport T.family.graph)

/-- A single finite table can be applied to every elementary violation. The
physical names remain available when a row depends on coincident contacts. -/
theorem elementary_packed (noMap : Stmt.ObstructionNoMap) (sep : NoSharedPentagon G)
    (rows : ∀ (j : Tag) (w : Fin (3^(arcs j).length)) (i : Index T.family.graph) (place : ℕ → ℕ),
      Physical T.family (packedStencil j w) place i → RowBudget j (packedMode j w) →
      Girth5 (skeleton (arcs j).toFinset (packedMode j w)) →
      NoSharedPentagon (skeleton (arcs j).toFinset (packedMode j w)) →
      T.family.GateRow ctx.oriented clean (cluster i)) :
    ElementaryGates T ctx d clean hK legal dH same := by
  apply elementary_of_numbered T ctx d clean hK legal dH same noMap sep
  intro i A budget short separate
  have graph := skeleton_congr (A.code_mode (F:=T.family))
  exact rows A.kind ⟨A.code,A.code_lt⟩ i A.place A.code_physical ((budget_congr A.code_mode).2 budget)
    (graph.symm ▸ short) (graph.symm ▸ separate)

end Seven.LegCut
