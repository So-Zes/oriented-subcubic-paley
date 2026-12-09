module

public import Draft.Core.PinPullback

@[expose] public section

/-!
# Colouring a weakened mark or run

An old arc requires different endpoint colours, which admit any signed
two-edge replacement. If both contacts have the same sense, any two endpoint
colours admit the replacement. This is the reason effectiveness for a
converted run is measured by deleting its arc.
-/

namespace Seven.ArcPin

open Finset

theorem qmap_arcs {p : ArcPin} {f : ℕ → Fin 7} :
    QMap p.arcs f ↔ incident p.fromLeft (f p.left) (f p.middle) ∧
      incident p.fromRight (f p.right) (f p.middle) := by
  cases p with
  | mk a b z s t distinct =>
    cases s <;> cases t <;> simp [arcs, leg]

private theorem vertices {p : ArcPin} {v : ℕ} (h : v ∈ supp p.arcs) :
    v = p.left ∨ v = p.right ∨ v = p.middle := by
  cases p with
  | mk a b z s t distinct =>
    cases s <;> cases t <;> simp [arcs, leg] at h <;> tauto

/-- A different unused name stays unused after a pin. The remaining endpoints
of the replacement were already present whenever the pin acts. -/
theorem fresh_after (p : ArcPin) {A : ArcSet} {v : ℕ} (fresh : v ∉ supp A)
    (different : v ≠ p.middle) : v ∉ supp (p.expand A) := by
  by_cases h : p.old ∈ A
  · rw [expand, ite_eq_left h, supp_union, mem_union]
    rintro (h₁ | h₂)
    · exact fresh (supp_mono (erase_subset _ _) h₁)
    · rcases vertices h₂ with rfl | rfl | eq
      · exact fresh (fst_mem_supp h)
      · exact fresh (snd_mem_supp h)
      · exact different eq
  · simpa [expand, h] using fresh

/-- Extend across one two-edge gadget, keeping all old colours. -/
theorem maps_of_contacts {p : ArcPin} {A : ArcSet} {f : ℕ → Fin 7} {c : Fin 7}
    (used : p.old ∈ A) (fresh : p.middle ∉ supp A) (maps : QMap (A.erase p.old) f)
    (hl : incident p.fromLeft (f p.left) c) (hr : incident p.fromRight (f p.right) c) :
    Maps (p.expand A) := by
  let g := Function.update f p.middle c
  have agree (v : ℕ) (hv : v ∈ supp A) : g v = f v :=
    Function.update_of_ne (show v ≠ p.middle from fun eq => fresh (eq ▸ hv)) _ _
  refine ⟨g, ?_⟩
  rw [expand, ite_eq_left used, qmap_union, qmap_arcs]
  constructor
  · exact maps.congr fun v hv => agree v (supp_mono (erase_subset _ _) hv)
  · rw [agree p.left (fst_mem_supp used), agree p.right (snd_mem_supp used)]
    simpa [g] using And.intro hl hr

/-- Pinning or converting an arc preserves an existing map. -/
theorem maps_expand (p : ArcPin) {A : ArcSet} (fresh : p.middle ∉ supp A) (maps : Maps A) :
    Maps (p.expand A) := by
  by_cases used : p.old ∈ A
  · obtain ⟨f, hf⟩ := maps
    obtain ⟨c, hl, hr⟩ := exists_between (paley_ne (hf _ used)) p.fromLeft p.fromRight
    exact maps_of_contacts used fresh (hf.mono (erase_subset _ _)) hl hr
  · simpa [expand, used] using maps

/-- The conversion of a run is mappable when the cluster with its run arc
erased is mappable. Both contacts of the retained arm have the same sense. -/
theorem maps_converted (p : ArcPin) {A : ArcSet} (fresh : p.middle ∉ supp A)
    (same : p.fromLeft = p.fromRight) (maps : Maps (A.erase p.old)) : Maps (p.expand A) := by
  by_cases used : p.old ∈ A
  · obtain ⟨f, hf⟩ := maps
    obtain ⟨c, hl, hr⟩ := exists_common p.fromLeft (f p.left) (f p.right)
    exact maps_of_contacts used fresh hf hl (same ▸ hr)
  · simpa [expand, used, erase_eq_of_notMem used] using maps

/-- Independence of two selected arc operations. Terminals of their old
arcs may coincide. -/
structure Independent (p q : ArcPin) : Prop where
  middle : p.middle ≠ q.middle
  old : p.old ≠ q.old
  first : p.old ∉ q.arcs
  second : q.old ∉ p.arcs

/-- Fresh, distinct arms on two distinct original arcs give independent
operations on every cluster of the original graph. -/
theorem independent_of_placed {p q : ArcPin} {A : ArcSet} (hp : p.old ∈ A) (hq : q.old ∈ A)
    (fp : p.middle ∉ supp A) (fq : q.middle ∉ supp A) (hm : p.middle ≠ q.middle)
    (ho : p.old ≠ q.old) : Independent p q := by
  refine ⟨hm, ho, ?_, ?_⟩
  · intro he
    rcases touches he with eq | eq
    · exact fq (eq ▸ fst_mem_supp hp)
    · exact fq (eq ▸ snd_mem_supp hp)
  · intro he
    rcases touches he with eq | eq
    · exact fp (eq ▸ fst_mem_supp hq)
    · exact fp (eq ▸ snd_mem_supp hq)

private theorem mem_expand {p : ArcPin} {A : ArcSet} {e : ℕ × ℕ} :
    e ∈ p.expand A ↔ (e ≠ p.old ∧ e ∈ A) ∨ (p.old ∈ A ∧ e ∈ p.arcs) := by
  by_cases used : p.old ∈ A
  · simp [expand, used]
  · simp only [expand, used, false_and, or_false]
    exact ⟨fun he => ⟨fun eq => used (eq ▸ he), he⟩, And.right⟩

/-- An effective pin may be performed first when testing colourability. -/
theorem expand_commute {p q : ArcPin} (ind : Independent p q) (A : ArcSet) :
    p.expand (q.expand A) = q.expand (p.expand A) := by
  ext e
  simp only [mem_expand]
  obtain ⟨_, h, h₁, h₂⟩ := ind
  grind

end Seven.ArcPin
