module

public import Draft.Parts.Arcs.Transport

@[expose] public section

/-!
# The sparse criterion of the library for arc sets; Lemma 4.1

* `maps_of_sparse`: a subcubic arc set with `2 * |inside S| + 3 ≤ 3 * |S|` for all nonempty S has a map
  (the library theorem `sparse_paley`).
* `maps_del_of_three`, `C4C.maps_del`: Lemma 4.1 of the text, unconditional: if a cubic graph has no nontrivial
  cut with fewer than three arcs, then every deletion of at least one of its vertices has a map.
-/
namespace Seven

theorem countP_toList {α : Type*} [DecidableEq α] (s : Finset α) (p : α → Bool) :
    s.toList.countP p = (s.filter fun a => p a = true).card := by
  rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup (s.nodup_toList.filter p)]
  congr 1
  ext a
  simp

section Sparse
variable {V : Type*} [DecidableEq V] {A : Finset (V × V)} {X S : Finset V}

theorem arcDegree_toList (A : Finset (V × V)) (v : V) : arcDegree A.toList v = deg A v := by
  unfold arcDegree deg
  rw [countP_toList, countP_toList]
  simp
theorem insideCount_toList (A : Finset (V × V)) (S : Finset V) : insideCount A.toList S = (inside A S).card := by
  unfold insideCount inside
  rw [countP_toList]
  simp

/-- the sparse criterion: every nonempty set has at least three free incidences -/
theorem maps_of_sparse (d : Subcubic A)
    (sp : ∀ S ⊆ supp A, S.Nonempty → 2 * (inside A S).card + 3 ≤ 3 * S.card) : Maps A := by
  have sparse : sparseOn A.toList (supp A) := fun S hS hn => by
    have := sp S hS hn
    rw [cutDeficit, insideCount_toList]
    omega
  obtain ⟨f, hf⟩ := sparse_paley ⟨supp A, A.toList,
    fun e he => ⟨fst_mem_supp (Finset.mem_toList.1 he), snd_mem_supp (Finset.mem_toList.1 he)⟩,
    fun v => by rw [arcDegree_toList]; exact d v, sparse⟩
  exact ⟨f, fun e he => hf e (Finset.mem_toList.2 he)⟩

theorem inside_del_of_disjoint (h : Disjoint S X) : inside (del A X) S = inside A S := by
  ext e
  simp only [mem_inside, mem_del]
  constructor
  · rintro ⟨⟨a, _, _⟩, b, c⟩; exact ⟨a, b, c⟩
  · rintro ⟨a, b, c⟩
    exact ⟨⟨a, Finset.disjoint_left.1 h b, Finset.disjoint_left.1 h c⟩, b, c⟩

/-- Lemma 4.1 for any cubic graph whose nontrivial cuts have at least three arcs -/
theorem maps_del_of_three (c : ∀ v ∈ supp A, deg A v = 3)
    (three : ∀ Y ⊂ supp A, Y.Nonempty → 3 ≤ (cut A Y).card) (hX : ∃ x ∈ X, x ∈ supp A) : Maps (del A X) := by
  obtain ⟨x, hx, hxA⟩ := hX
  refine maps_of_sparse (fun v => ?_) fun S hS hn => ?_
  · by_cases h : v ∈ supp A
    · exact (deg_mono del_subset v).trans (c v h).le
    · rw [deg_eq_zero.2 fun k => h (supp_mono del_subset k)]; omega
  · have sub : S ⊆ supp A \ X := hS.trans supp_del
    have dis : Disjoint S X := Finset.disjoint_left.2 fun v hv => (Finset.mem_sdiff.1 (sub hv)).2
    have le : S ⊆ supp A := fun v hv => (Finset.mem_sdiff.1 (sub hv)).1
    have ss : S ⊂ supp A := (Finset.ssubset_iff_of_subset le).2 ⟨x, hxA, fun k => Finset.disjoint_left.1 dis k hx⟩
    rw [inside_del_of_disjoint dis]
    have := cubic_cut (A := A) (X := S) fun v hv => c v (le hv)
    have := three S ss hn
    omega

/-- Lemma 4.1: in a C4C graph every deletion of at least one vertex has a map -/
theorem C4C.maps_del (h : C4C A) (hX : ∃ x ∈ X, x ∈ supp A) : Maps (del A X) := maps_del_of_three h.cubic h.three hX

theorem C4C.maps_del' (h : C4C A) (hX : X ⊆ supp A) (hn : X.Nonempty) : Maps (del A X) := by
  obtain ⟨x, hx⟩ := hn; exact h.maps_del ⟨x, hx, hX hx⟩

/-- the same for an induced proper subgraph -/
theorem C4C.maps_inside (h : C4C A) (hX : X ⊂ supp A) : Maps (inside A X) := by
  rw [inside_eq_del]
  obtain ⟨x, hx, hn⟩ := Finset.exists_of_ssubset hX
  exact h.maps_del ⟨x, Finset.mem_sdiff.2 ⟨hx, hn⟩, hx⟩

end Sparse
end Seven
