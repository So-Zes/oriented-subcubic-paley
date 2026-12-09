module

public import Draft.Lemmas.L20_SparseInstance

@[expose] public section

namespace Seven

/-- Every sparse orientation with one side of its bipartition supported on two
distinct centres has a Paley colouring, independently at the other vertices. -/
theorem sparse_two_centres {V : Type*} [DecidableEq V] (G : SparseInstance V) (x y : V)
    (hne : x ≠ y) (bip : ∀ e ∈ G.arcs, (e.1 = x ∨ e.1 = y) ↔ ¬(e.2 = x ∨ e.2 = y)) :
    G.Maps := by
  classical
  have asym {u v : V} (huv : (u,v) ∈ G.arcs) : (v,u) ∉ G.arcs := by
    intro hvu
    obtain ⟨hu,hv⟩ := G.ends _ huv
    let s : Finset V := {u,v}
    have sub : s ⊆ G.vertices := Finset.insert_subset hu (Finset.singleton_subset_iff.mpr hv)
    have hs := G.sparse s sub (Finset.insert_nonempty _ _)
    have c : s.card ≤ 2 := Finset.card_le_two
    let es := G.arcs.filter fun e => decide (e.1 ∈ s ∧ e.2 ∈ s)
    have eq : es.length = insideCount G.arcs s := List.countP_eq_length_filter.symm
    have bound := List.toFinset_card_le (l := es)
    unfold cutDeficit at hs
    have one : es.toFinset.card ≤ 1 := by omega
    have uv : (u,v) ∈ es.toFinset := by simp [es,s,huv]
    have vu : (v,u) ∈ es.toFinset := by simp [es,s,hvu]
    have same := congrArg Prod.fst ((Finset.card_le_one.mp one) _ uv _ vu)
    change u = v at same
    subst v
    exact sparse_no_loop G u huv
  let bit (p v : V) := decide ((p,v) ∈ G.arcs)
  choose col hc using fun v : V =>
    paley_extension.2 (0 : Fin 7) 1 (by decide) (bit x v) (bit y v)
  let f (v : V) : Fin 7 := if v = x then 0 else if v = y then 1 else col v
  have fx : f x = 0 := by simp [f]
  have fy : f y = 1 := by simp [f,Ne.symm hne]
  have old (v : V) (h : ¬(v = x ∨ v = y)) : f v = col v := by
    have nx : v ≠ x := fun e => h (Or.inl e)
    have ny : v ≠ y := fun e => h (Or.inr e)
    simp [f,nx,ny]
  have first {p v : V} {c : Fin 7} (hit : incident (bit p v) c (col v))
      (h : (p,v) ∈ G.arcs) : paley c (col v) := by simpa [incident,bit,h] using hit
  have second {p v : V} {c : Fin 7} (hit : incident (bit p v) c (col v))
      (h : (v,p) ∈ G.arcs) : paley (col v) c := by simpa [incident,bit,asym h] using hit
  refine ⟨f, fun e he => ?_⟩
  obtain ⟨u,v⟩ := e
  have hb := bip (u,v) he
  change (u = x ∨ u = y) ↔ ¬(v = x ∨ v = y) at hb
  by_cases hu : u = x ∨ u = y
  · have hv := hb.mp hu
    rcases hu with rfl | rfl
    · simpa only [fx,old _ hv] using first (hc v).1 he
    · simpa only [fy,old _ hv] using first (hc v).2 he
  · have hv : v = x ∨ v = y := by by_contra hn; exact hu (hb.mpr hn)
    rcases hv with rfl | rfl
    · simpa only [fx,old _ hu] using second (hc u).1 he
    · simpa only [fy,old _ hu] using second (hc u).2 he

end Seven
