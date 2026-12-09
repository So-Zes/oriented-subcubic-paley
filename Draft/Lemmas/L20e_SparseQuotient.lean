module

public import Draft.Lemmas.L20b_CutIncidence
public import Draft.Lemmas.L20c_ContractDegree
public import Draft.Lemmas.L20d_ContractInside

@[expose] public section

namespace Seven

/-- A tight shore may be contracted with arbitrary directions on its crossing arcs. -/
theorem sparse_quotient {V : Type*} [DecidableEq V] (G : SparseInstance V)
    (s : Finset V) (hs : s ⊆ G.vertices) (z : V) (hz : z ∈ s)
    (tight : cutDeficit G.arcs s = 3) (direction : V × V → Bool) :
    ∃ H : SparseInstance V, H.vertices = insert z (G.vertices \ s) ∧
      H.arcs = G.arcs.filterMap (contractArc s z direction) := by
  let vs := insert z (G.vertices \ s)
  have sub : vs ⊆ G.vertices := Finset.insert_subset (hs hz) Finset.sdiff_subset
  have small : (crossingEdges G.arcs s).length ≤ 3 := by
    have bound : (∑ v ∈ s, arcDegree G.arcs v) ≤ ∑ _v ∈ s, 3 :=
      Finset.sum_le_sum fun v _ => G.degree_le v
    have count := cut_incidences G.arcs s
    simp at bound
    unfold cutDeficit at tight
    omega
  refine ⟨⟨vs, G.arcs.filterMap (contractArc s z direction), ?_, ?_, ?_⟩, rfl, rfl⟩
  · intro e he
    obtain ⟨p, hp, eq⟩ := List.mem_filterMap.mp he
    have ends := G.ends p hp
    by_cases ha : p.1 ∈ s <;> by_cases hb : p.2 ∈ s <;> cases hd : direction p <;>
      simp [contractArc, outerPort, ha, hb, hd] at eq <;> subst e <;> simp_all [vs]
  · intro v
    rw [degree_contract G.arcs s z v hz direction]
    split_ifs <;> first | exact small | exact G.degree_le v | omega
  · intro t ht hn
    have sep (v : V) (hv : v ∈ t) (hvs : v ∈ s) : v = z := by
      rcases Finset.mem_insert.mp (ht hv) with eq | mem
      · exact eq
      · exact False.elim ((Finset.mem_sdiff.mp mem).2 hvs)
    have hc := inside_contract G.arcs s t z hz sep direction
    by_cases hzt : z ∈ t
    · simp only [ite_eq_left hzt] at hc
      have old := G.sparse (t.erase z ∪ s)
        (Finset.union_subset ((Finset.erase_subset z t).trans (ht.trans sub)) hs)
        ⟨z, Finset.mem_union_right _ hz⟩
      have dis : Disjoint (t.erase z) s := by
        rw [Finset.disjoint_left]
        intro v hv hvs
        obtain ⟨hne, hvt⟩ := Finset.mem_erase.mp hv
        exact hne (sep v hvt hvs)
      have sumcard := Finset.card_union_of_disjoint dis
      have erasecard := Finset.card_erase_add_one hzt
      unfold cutDeficit at old tight ⊢
      omega
    · simp only [ite_eq_right hzt, Nat.add_zero] at hc
      simpa only [cutDeficit, ← hc] using G.sparse t (ht.trans sub) hn

end Seven
