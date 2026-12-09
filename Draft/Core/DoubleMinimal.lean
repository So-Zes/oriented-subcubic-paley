module

public import Draft.Core.DoubleSparsity
public import Draft.Core.RequestTips

@[expose] public section

/-!
# The proper subgraphs of a four-pole with two inequality paths

The full vertex set has deficit two. Deleting one arc increases its deficit
by two, while every proper vertex set was already sparse. Thus every proper
arc subgraph satisfies the sparse colouring criterion.
-/

namespace Seven.DoublePatch

variable {G : Finset (ℕ × ℕ)} {X : Finset ℕ} (P : DoublePatch G X)

theorem supp_subset_sites : supp P.graph ⊆ P.sites := by
  have inz : P.z ∈ P.sites := Finset.mem_insert_self ..
  have inw : P.w ∈ P.sites := Finset.mem_insert_of_mem (Finset.mem_insert_self ..)
  have old : supp G \ X ⊆ P.sites := fun _ h => Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h)
  have ends (i : Fin 4) : P.ends i ∈ P.sites := old (P.outer i).mem_exterior
  simp only [graph, first, supp_insert, Finset.union_subset_iff, Finset.insert_subset_iff,
    Finset.singleton_subset_iff]
  exact ⟨⟨ends 2, inw⟩, ⟨inw, ends 3⟩, ⟨ends 0, inz⟩, ⟨inz, ends 1⟩, supp_del.trans old⟩

theorem cover (h : C4C G) (sub : X ⊆ supp G) (large : 2 ≤ X.card)
    (room : X.card + 3 ≤ (supp G).card) (four : (cut G X).card = 4) :
    outerPorts G X ⊆ {P.ends 0, P.ends 1, P.ends 2, P.ends 3} := by
  have incl : Finset.univ.map P.ends ⊆ outerPorts G X := by
    intro v hv
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.1 hv
    exact mem_outerPorts.2 (P.outer i)
  have equal := Finset.eq_of_subset_of_card_le incl (by simp [h.fourPole_ports sub large room four])
  rw [← equal]
  intro v hv
  obtain ⟨i, _, rfl⟩ := Finset.mem_map.1 hv
  fin_cases i <;> simp

theorem proper_arc_sparse (h : C4C G) (sub : X ⊆ supp G) (large : 2 ≤ X.card)
    (room : X.card + 3 ≤ (supp G).card) (four : (cut G X).card = 4)
    {C : Finset (ℕ × ℕ)} (small : C ⊂ P.graph) :
    ∀ S ⊆ supp C, S.Nonempty → 2 * (inside C S).card + 3 ≤ 3 * S.card := by
  intro S hS hn
  have cg := (Finset.ssubset_iff_subset_ne.1 small).1
  have sites := hS.trans ((supp_mono cg).trans P.supp_subset_sites)
  by_cases all : S = P.sites
  · rw [all]
    have whole : inside P.graph P.sites = P.graph := Finset.filter_eq_self.2 fun _ he =>
      ⟨P.supp_subset_sites (fst_mem_supp he), P.supp_subset_sites (snd_mem_supp he)⟩
    have original := P.full_deficit h four
    rw [whole] at original
    have fewer := Finset.card_lt_card small
    have internal := Finset.card_le_card (inside_subset (A := C) (X := P.sites))
    omega
  · have strict := P.strict_sparse h sub large four (P.cover h sub large room four)
      (Finset.ssubset_iff_subset_ne.2 ⟨sites, all⟩) hn
    have covered : inside C S ⊆ inside P.graph S := Finset.filter_subset_filter _ cg
    have bound := Finset.card_le_card covered
    omega

private theorem legal_path {B : Finset (ℕ × ℕ)} {p q z : ℕ} (o : Oriented B)
    (d : Subcubic B) (fresh : z ∉ supp B) (pq : p ≠ q) (pz : p ≠ z) (qz : q ≠ z)
    (dp : deg B p ≤ 2) (dq : deg B q ≤ 2) :
    Oriented (insert (p, z) (insert (z, q) B)) ∧ Subcubic (insert (p, z) (insert (z, q) B)) := by
  have one := oriented_insert.2 ⟨qz.symm, fun he => fresh (right_mem_supp he), o⟩
  have two : (z, p) ∉ insert (z, q) B := by
    intro he
    rcases Finset.mem_insert.1 he with eq | he
    · exact pq (congrArg Prod.snd eq)
    · exact fresh (left_mem_supp he)
  have dz : deg B z = 0 := deg_eq_zero.2 fresh
  have d₁ := subcubic_insert_ports d qz.symm (by omega : deg B z ≤ 2) dq
  have kp := deg_insert_le B z q p
  have kz := deg_insert_le B z q z
  simp [pz.symm, pq.symm] at kp
  simp [qz, dz] at kz
  exact ⟨oriented_insert.2 ⟨pz, two, one⟩, subcubic_insert_ports d₁ pz (by omega) (by omega)⟩

theorem legal (h : C4C G) : Oriented P.graph ∧ Subcubic P.graph := by
  have d : Subcubic G := subcubic_of_supp fun v hv => (h.cubic v hv).le
  have fresh : P.z ∉ supp (del G X) := fun hz => P.fresh_z (supp_mono del_subset hz)
  have old (i : Fin 4) : deg (del G X) (P.ends i) ≤ 2 := (P.outer i).capacity h.oriented d
  have one : Oriented P.first ∧ Subcubic P.first := legal_path (h.oriented.del X) (d.del X) fresh
    (P.ends.injective.ne (by decide +kernel)) (P.end_ne_z 0) (P.end_ne_z 1) (old 0) (old 1)
  have other (i : Fin 4) (hi₀ : (0 : Fin 4) ≠ i) (hi₁ : (1 : Fin 4) ≠ i) :
      deg P.first (P.ends i) ≤ 2 := by
    have lead := deg_insert_le (insert (P.z, P.ends 1) (del G X)) (P.ends 0) P.z (P.ends i)
    have trail := deg_insert_le (del G X) P.z (P.ends 1) (P.ends i)
    simp [P.ends.injective.ne hi₀, P.ends.injective.ne hi₁, (P.end_ne_z i).symm] at lead trail
    exact lead.trans (trail.trans (old i))
  exact legal_path one.1 one.2 P.w_not_first (P.ends.injective.ne (by decide +kernel))
    (P.end_ne_w 2) (P.end_ne_w 3) (other 2 (by decide +kernel) (by decide +kernel))
    (other 3 (by decide +kernel) (by decide +kernel))

theorem read_map {f : ℕ → Fin 7} (hf : QMap P.graph f) :
    QMap (del G X) f ∧ f (P.ends 0) ≠ f (P.ends 1) ∧ f (P.ends 2) ≠ f (P.ends 3) := by
  refine ⟨fun e he => hf e (by simp [graph, first, he]), ?_, ?_⟩
  · exact labels_ne_of_request hf (z := P.z) (by simp [graph, first]) (by simp [graph, first])
  · exact labels_ne_of_request hf (z := P.w) (by simp [graph]) (by simp [graph])

theorem smaller (sub : X ⊆ supp G) (large : 3 ≤ X.card) :
    (supp P.graph).card < (supp G).card := by
  have card := Finset.card_le_card P.supp_subset_sites
  rw [P.full_count] at card
  have := Finset.card_sdiff_add_card_eq_card sub
  omega

end Seven.DoublePatch
