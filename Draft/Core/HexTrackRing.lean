module

public import Draft.Core.HexOutside
public import Draft.Core.OppositeTemplate
public import Draft.Core.TrackWires

@[expose] public section

/-!
# Actual six-cycle edges and the contacts in every hexagon table row

The graph contains these same twelve arcs in each case. The selected row
only determines which of the four tree contacts are path endpoints.
-/

namespace Seven.OppositeMarks

open AlternatingPath

variable {G : Arcs} {K : Finset ℕ} {v p : Fin 6 → ℕ} {q r : Bool}

def hexName (v : Fin 6 → ℕ) (i : ℕ) := v (Fin.ofNat 6 i)

def fourthIndex (m : Mode) := (m.fourth.getD (false,0)).2

def axisIndex (m : Mode) : Axis → Fin 6
  | .q => 0
  | .r => 3
  | .z => Fin.ofNat 6 m.third.2
  | .h => Fin.ofNat 6 (fourthIndex m)

def hexBoundary (m : Mode) (p : Fin 6 → ℕ) (a : Axis) := p (axisIndex m a)

def hexSign (q r : Bool) : Fin 6 → Bool := ![q,true,false,r,true,false]

def hexLocal (v p : Fin 6 → ℕ) (q r : Bool) :=
  ringArcs false (hexName v) ∪
    {signedEdge q (v 0) (p 0),(v 1,p 1),(p 2,v 2),signedEdge r (v 3) (p 3),(v 4,p 4),(p 5,v 5)}

theorem hex_ring (i : Fin 6) : (v i,v (i+1)) ∈ hexLocal v p q r := by
  apply Finset.mem_union_left
  fin_cases i <;> simp [ringArcs,hexName] <;>
    solve_by_elim (maxDepth := 12) only [Or.inl,Or.inr,And.intro,Eq.refl]

theorem hex_spoke (i : Fin 6) : SArc (hexLocal v p q r) (hexSign q r i) (v i) (p i) := by
  apply mem_signedEdge.1
  apply Finset.mem_union_right
  cases q <;> cases r <;> fin_cases i <;> simp [hexSign,signedEdge]

theorem hex_subset (H : OppositeRuns G K v p) (clean : NoGoodRun G K)
    (qSign : SArc G q (v 0) (p 0)) (rSign : SArc G r (v 3) (p 3)) : hexLocal v p q r ⊆ G := by
  obtain ⟨a,b,c,e⟩ := H.rays clean
  apply Finset.union_subset
  · exact Finset.union_subset
      (Finset.insert_subset_iff.2 ⟨H.forward 0,Finset.insert_subset_iff.2 ⟨H.forward 1,
        Finset.insert_subset_iff.2 ⟨H.forward 2,Finset.singleton_subset_iff.2 (H.forward 3)⟩⟩⟩)
      (Finset.insert_subset_iff.2 ⟨H.forward 4,Finset.singleton_subset_iff.2 (H.forward 5)⟩)
  · exact Finset.insert_subset_iff.2 ⟨mem_signedEdge.2 qSign,Finset.insert_subset_iff.2 ⟨a,
      Finset.insert_subset_iff.2 ⟨b,Finset.insert_subset_iff.2 ⟨mem_signedEdge.2 rSign,
        Finset.insert_subset_iff.2 ⟨c,Finset.singleton_subset_iff.2 e⟩⟩⟩⟩⟩

theorem hex_local_star (H : OppositeRuns G K v p) {i : Fin 6} {z : ℕ} (near : Nb G (v i) z) :
    Nb (hexLocal v p q r) (v i) z := by
  rcases ((H.star i).nb z).1 near with first | second | third
  · have prev := Nb.of_mem' (hex_ring (v := v) (p := p) (q := q) (r := r) (i+5))
    have back : i+5+1 = i := by fin_cases i <;> decide
    simpa only [first,back] using prev
  · exact second.symm ▸ Nb.of_mem (hex_ring i)
  · exact third.symm ▸ (hex_spoke i).nb

/-- Identify the twelve physical arcs with the ring and contact arcs of the selected row. -/
theorem hex_names (m : Mode) (hex : m.pentagon = false) :
    hexLocal v p m.qOut m.rOut = ringArcs m.pentagon (hexName v) ∪
      contactArcs m (hexName v) (hexName p m.start.2) (hexName p m.finish.2) (hexBoundary m p) := by
  cases m with
  | pent => contradiction
  | v2 | v1InIn | v1InOut | v1OutIn | leaf =>
    ext e
    simp only [hexLocal,contactArcs,hexBoundary,axisIndex,fourthIndex,Mode.start,Mode.finish,Mode.third,Mode.fourth,
      Mode.pentagon,Mode.qOut,Mode.rOut,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton]
    dsimp only [hexName,signedEdge,Option.getD,ite_true,Bool.false_eq_true,ite_false]
    tauto

/-- The four exterior axes and two end contacts account for all six ring positions. -/
theorem hex_slots (m : Mode) (hex : m.pentagon = false) (i : Fin 6) :
    i = Fin.ofNat 6 m.start.2 ∨ i = Fin.ofNat 6 m.finish.2 ∨ i = axisIndex m .q ∨
      i = axisIndex m .r ∨ i = axisIndex m .z ∨ i = axisIndex m .h := by
  cases m with
  | pent => contradiction
  | v2 q r => cases q <;> cases r <;> fin_cases i <;> decide +kernel
  | v1InIn | v1InOut | v1OutIn | leaf => fin_cases i <;> decide +kernel

end Seven.OppositeMarks
