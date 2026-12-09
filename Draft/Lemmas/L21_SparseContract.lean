module

public import Draft.Lemmas.L16_PaleySpokes
public import Draft.Lemmas.L20a_RestrictSparse
public import Draft.Lemmas.L20e_SparseQuotient

@[expose] public section

namespace Seven

/-- Replace a proper nonsingleton tight set by a single vertex with suitably oriented spokes. -/
theorem sparse_contract {V : Type*} [DecidableEq V] (G : SparseInstance V)
    (ih : G.SmallerMaps) (s : Finset V) (hs : s ⊂ G.vertices) (size : 2 ≤ s.card)
    (tight : cutDeficit G.arcs s = 3) : G.Maps := by
  classical
  obtain ⟨z, hz⟩ := Finset.card_pos.mp (show 0 < s.card by omega)
  obtain ⟨I, iv, ia⟩ := sparse_restriction G s hs.subset
  obtain ⟨f, hf⟩ := ih I (by simpa only [iv] using hs)
  have inside (e : V × V) (h : e ∈ G.arcs) (ha : e.1 ∈ s) (hb : e.2 ∈ s) :
      paley (f e.1) (f e.2) := hf e (by
    rw [ia]
    exact List.mem_filter.mpr ⟨h, decide_eq_true ⟨ha,hb⟩⟩)
  let cut := crossingEdges G.arcs s
  have short : cut.length ≤ 3 := by
    have bound : (∑ v ∈ s, arcDegree G.arcs v) ≤ ∑ _v ∈ s, 3 :=
      Finset.sum_le_sum fun v _ => G.degree_le v
    have count := cut_incidences G.arcs s
    simp at bound
    unfold cutDeficit at tight
    dsimp only [cut]
    omega
  let edgeAt (i : Fin 3) : V × V := cut[i.val]?.getD (z,z)
  let num (e : V × V) : Fin 3 := if h : cut.idxOf e < 3 then ⟨cut.idxOf e, h⟩ else 0
  have first {e : V × V} (he : e ∈ cut) : edgeAt (num e) = e := by
    have hi := List.idxOf_lt_length_of_mem he
    have h3 : cut.idxOf e < 3 := by omega
    simp [edgeAt, num, h3, List.getElem?_eq_getElem hi, List.getElem_idxOf hi]
  let ports (i : Fin 3) := f (innerPort s (edgeAt i))
  let signs (i : Fin 3) := decide ((edgeAt i).2 ∈ s)
  obtain ⟨star, attach⟩ := paley_spokes ports signs
  let dir (e : V × V) := star (num e)
  obtain ⟨H, hv, he⟩ := sparse_quotient G s hs.subset z hz tight dir
  have strict : H.vertices ⊂ G.vertices := by
    rw [hv]
    apply (Finset.ssubset_iff_of_subset (Finset.insert_subset (hs.subset hz) Finset.sdiff_subset)).2
    obtain ⟨w, hw, hwz⟩ : ∃ w ∈ s, w ≠ z := by
      by_contra! h
      have sub : s ⊆ {z} := fun x hx => Finset.mem_singleton.mpr (h x hx)
      have hc := Finset.card_le_card sub
      simp at hc
      omega
    exact ⟨w, hs.subset hw, by simp [hwz,hw]⟩
  obtain ⟨g, hg⟩ := ih H strict
  have remap (p q : V × V) (hp : p ∈ G.arcs) (eq : contractArc s z dir p = some q) :
      paley (g q.1) (g q.2) := hg q (by
    rw [he]
    exact List.mem_filterMap.mpr ⟨p,hp,eq⟩)
  have crosses (e : V × V) (h : e ∈ cut) :
      incident (dir e) (g (outerPort s e)) (g z) := by
    obtain ⟨hm, hb⟩ := List.mem_filter.mp h
    have sep : (e.1 ∈ s ∧ e.2 ∉ s) ∨ (e.1 ∉ s ∧ e.2 ∈ s) := of_decide_eq_true hb
    rcases sep with ⟨ha,hb⟩ | ⟨ha,hb⟩ <;> cases hd : dir e <;>
      first
      | exact remap e (z,outerPort s e) hm (by simp [contractArc,ha,hb,hd])
      | exact remap e (outerPort s e,z) hm (by simp [contractArc,ha,hb,hd])
  have single : ∀ (c : Fin 7) (b : Bool), ∃ x : Fin 7, incident b x c := by
    unfold incident paley
    decide +kernel
  let real (i : Fin 3) := edgeAt i ∈ cut ∧ num (edgeAt i) = i
  let exterior (i : Fin 3) := if real i then g (outerPort s (edgeAt i))
    else Classical.choose (single (g z) (star i))
  have consistent (i : Fin 3) : incident (star i) (exterior i) (g z) := by
    by_cases hi : real i
    · have eq := hi.2
      simpa only [exterior, ite_eq_left hi, dir, eq] using crosses (edgeAt i) hi.1
    · simpa only [exterior, ite_eq_right hi] using Classical.choose_spec (single (g z) (star i))
  obtain ⟨auto, hom, glued⟩ := attach exterior (g z) consistent
  have glue (e : V × V) (h : e ∈ cut) :
      incident (decide (e.2 ∈ s)) (g (outerPort s e)) (auto (f (innerPort s e))) := by
    have hi := first h
    have hr : real (num e) := by
      change edgeAt (num e) ∈ cut ∧ num (edgeAt (num e)) = num e
      rw [hi]
      exact ⟨h,rfl⟩
    simpa only [signs, ports, exterior, ite_eq_left hr, hi] using glued (num e)
  refine ⟨fun v => if v ∈ s then auto (f v) else g v, ?_⟩
  intro e h
  by_cases ha : e.1 ∈ s <;> by_cases hb : e.2 ∈ s
  · simpa only [ite_eq_left ha, ite_eq_left hb] using hom _ _ (inside e h ha hb)
  · have hc : e ∈ cut := List.mem_filter.mpr ⟨h, by simp [ha,hb]⟩
    simpa [incident, outerPort, innerPort, ha,hb] using glue e hc
  · have hc : e ∈ cut := List.mem_filter.mpr ⟨h, by simp [ha,hb]⟩
    simpa [incident, outerPort, innerPort, ha,hb] using glue e hc
  · simpa only [ite_eq_right ha, ite_eq_right hb] using remap e e h (by simp [contractArc,ha,hb])

end Seven
