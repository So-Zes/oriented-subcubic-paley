module

public import Draft.Core.MarkTransfer

@[expose] public section

/-!
# The mark lower bound on every small model

Filter the original arc list in its own order to name the actual
subdivision vertices. Distinct arcs in the template remain distinct on the
support of a copy, so the filtered list has at most as many entries as the
actual set of marks.
-/

namespace Seven
namespace MarkTable
open PairTable RunTable

theorem shape_nodup {l : List Edge} (s : Shape l) : l.Nodup := by
  have d : ∀ r k, (diamond r k).Nodup := by decide +kernel
  have q : ∀ s r k t j, (four s r k t j).Nodup := by decide +kernel
  have f : ∀ l ∈ sporadic, l.Nodup ∧ (l.map Prod.swap).Nodup := by decide +kernel
  cases s with
  | gamma r k => exact d r k
  | square s r k t j => exact q s r k t j
  | spor _ hk => exact (f _ hk).1
  | reversed k hk => exact (f k hk).2

theorem model_mark_bound {k : ℕ} {l : List Edge} {S G M : Finset (ℕ × ℕ)}
    {z : (ℕ × ℕ) → ℕ} (nodup : l.Nodup)
    (blocked : ∀ ms : List Edge, ms.Sublist l → ms.length < k →
      ¬ Girth5 (old l ms).toFinset ∨ ¬ Girth5 (expand l ms).toFinset ∨
        ¬ NoSharedPentagon (expand l ms).toFinset)
    (copy : Copy l S) (marks : MarkedCopy S G M z)
    (girth : Girth5 G) (sep : NoSharedPentagon G) : k ≤ M.card := by
  obtain ⟨g, inj, rfl⟩ := copy
  by_contra! fewer
  let φ (e : Edge) := (g e.1,g e.2)
  let ms := l.filter fun p => φ p ∈ M
  have ms_iff {p : Edge} : p ∈ ms ↔ p ∈ l ∧ φ p ∈ M := by simp [ms]
  have sub : ms.Sublist l := List.filter_sublist
  have nd := nodup.sublist sub
  have distinct : Set.InjOn φ ↑ms.toFinset := by
    intro a ha b hb eq
    exact inj_edge inj (sub.subset (List.mem_toFinset.1 ha)) (sub.subset (List.mem_toFinset.1 hb)) eq
  have covered : ms.toFinset.image φ ⊆ M := by
    intro p hp
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.1 hp
    exact (ms_iff.1 (List.mem_toFinset.1 hq)).2
  have length := Finset.card_le_card covered
  rw [Finset.card_image_of_injOn distinct, List.toFinset_card_of_nodup nd] at length
  have test := blocked ms sub (by omega)
  have old_arc {p : Edge} (hp : p ∈ old l ms) : φ p ∈ G := by
    have ⟨pl, missing⟩ : p ∈ l ∧ p ∉ ms := by simpa [old] using hp
    exact marks.old (Finset.mem_sdiff.2 ⟨mem_copy.2 ⟨p,pl,rfl⟩, fun hm => missing (ms_iff.2 ⟨pl,hm⟩)⟩)
  have sends : Sends g (old l ms).toFinset G := fun _ hp => old_arc (List.mem_toFinset.1 hp)
  have old_sub : (old l ms).toFinset ⊆ l.toFinset := by
    intro p hp
    exact List.mem_toFinset.2 (List.mem_filter.1 (List.mem_toFinset.1 hp)).1
  have old_girth := sends.pull_girth (inj.mono (by exact_mod_cast supp_mono old_sub)) girth
  let center (j : Fin 4) : ℕ := if h : j.val < ms.length then z (φ ms[j.val]) else 0
  have inM (j : Fin 4) (h : j.val < ms.length) : φ ms[j.val] ∈ M :=
    (ms_iff.1 (List.getElem_mem h)).2
  have active : ∀ i ∈ supp l.toFinset, g i ∈ supp (arcsOf g l) := by
    intro i hi
    obtain ⟨j,nb⟩ := mem_supp.1 hi
    rcases nb with nb | nb
    · exact fst_mem_supp (mem_copy.2 ⟨(i,j),List.mem_toFinset.1 nb,rfl⟩)
    · exact snd_mem_supp (mem_copy.2 ⟨(j,i),List.mem_toFinset.1 nb,rfl⟩)
  have geo := expand_geometry g center sub inj (iz := ?_) (apart := ?_)
    (fun _ hp => Or.inl (old_arc hp)) (new_edges := ?_)
  · exact (test.resolve_left fun no => no old_girth).elim
      (fun no => no (geo.1 girth)) (fun no => no (geo.2 sep))
  · intro i hi j hj eq
    change i.val < ms.length at hi
    change j.val < ms.length at hj
    simp only [center, dite_eq_left hi, dite_eq_left hj] at eq
    have same := marks.separate (inM i hi) (inM j hj) eq
    exact Fin.ext (nd.getElem_inj_iff.1 (distinct (List.mem_toFinset.2 (List.getElem_mem hi))
      (List.mem_toFinset.2 (List.getElem_mem hj)) same))
  · intro i hi j hj eq
    simp only [center, dite_eq_left hj] at eq
    exact marks.fresh _ (inM j hj) (eq ▸ active i hi)
  · intro j p hp
    obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.1 hp
    simpa only [center, dite_eq_left hj, φ] using marks.legs _ (inM j hj)

theorem model_four_marks {l : List Edge} {S G M : Finset (ℕ × ℕ)} {z : (ℕ × ℕ) → ℕ}
    (shape : Shape l) (copy : Copy l S) (marks : MarkedCopy S G M z)
    (girth : Girth5 G) (sep : NoSharedPentagon G) : 4 ≤ M.card :=
  model_mark_bound (shape_nodup shape)
    (fun _ sub few => markCheck_sound (Shape.marks shape) sub (by omega)) copy marks girth sep

end MarkTable
end Seven
