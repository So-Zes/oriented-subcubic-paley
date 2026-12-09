module

public import Draft.Lemmas.L20_SparseInstance

@[expose] public section

namespace Seven

open Classical in
/-- Enumerate the ordered arcs of a relation without repetitions. -/
noncomputable def relationArcs {n : ℕ} (D : Fin n → Fin n → Prop) : List (Fin n × Fin n) :=
  (Finset.univ.filter fun e : Fin n × Fin n => D e.1 e.2).toList

/-- For an asymmetric relation, the counted incidences agree with the draft's valency. -/
theorem relation_arcs {n : ℕ} (D : Fin n → Fin n → Prop) (asym : IsAsymmetric D) :
    (∀ u v, (u,v) ∈ relationArcs D ↔ D u v) ∧
    (∀ v, arcDegree (relationArcs D) v = valency D v) := by
  classical
  constructor
  · intro u v
    simp [relationArcs]
  · intro v
    let E := Finset.univ.filter fun e : Fin n × Fin n => D e.1 e.2
    have count {α : Type} [DecidableEq α] (s : Finset α) (p : α → Bool) :
        s.toList.countP p = (s.filter fun a => p a = true).card := by
      rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup (s.nodup_toList.filter p)]
      congr 1
      ext a
      simp
    have tails : (E.filter fun e => decide (e.1 = v) = true) =
        ({v} : Finset (Fin n)) ×ˢ (Finset.univ.filter fun w => D v w) := by
      ext ⟨a,b⟩
      simp [E]
      aesop
    have heads : (E.filter fun e => decide (e.2 = v) = true) =
        (Finset.univ.filter fun w => D w v) ×ˢ ({v} : Finset (Fin n)) := by
      ext ⟨a,b⟩
      simp [E]
      aesop
    have dis : Disjoint (Finset.univ.filter fun w => D v w) (Finset.univ.filter fun w => D w v) := by
      rw [Finset.disjoint_left]
      intro w a b
      exact asym v w (Finset.mem_filter.mp a).2 (Finset.mem_filter.mp b).2
    change E.toList.countP (fun e => decide (e.1 = v)) +
      E.toList.countP (fun e => decide (e.2 = v)) = _
    rw [count E (fun e => decide (e.1 = v)), count E (fun e => decide (e.2 = v)), tails, heads]
    simp [valency,Finset.filter_or,Finset.card_union_of_disjoint dis]

end Seven
