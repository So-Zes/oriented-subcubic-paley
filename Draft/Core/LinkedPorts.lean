module

public import Draft.Core.FourPole
public import Draft.Core.Induction
public import Draft.Parts.Arcs.Vertex

@[expose] public section

/-!
# Enlarging a four-pole across two adjacent exterior vertices

An edge joining two exterior ports can be absorbed with its two endpoints.
The enlarged shore again has four cut arcs. At each absorbed port there is
one further neighbour outside the enlarged shore.
-/

namespace Seven

variable {G : Finset (ℕ × ℕ)} {X : Finset ℕ} {p q a : ℕ}

theorem C4C.port_incidences (h : C4C G) (sub : X ⊆ supp G) (large : 2 ≤ X.card)
    (room : X.card + 3 ≤ (supp G).card) (four : (cut G X).card = 4)
    (port : OuterAt G X p) : (nbs G p ∩ X).card = 1 := by
  have cap := h.fourPole_degree sub large room four port.mem_exterior
  obtain ⟨u,hu,nb⟩ := port.2
  have pos := Finset.card_pos.2 (show (nbs G p ∩ X).Nonempty from
    ⟨u,Finset.mem_inter.2 ⟨mem_nbs.2 nb,hu⟩⟩)
  omega

theorem C4C.linked_ports_cut (h : C4C G) (sub : X ⊆ supp G) (large : 2 ≤ X.card)
    (room : X.card + 3 ≤ (supp G).card) (four : (cut G X).card = 4)
    (hp : OuterAt G X p) (hq : OuterAt G X q) (link : Nb G p q) :
    (insert p (insert q X)).card = X.card + 2 ∧ (cut G (insert p (insert q X))).card = 4 := by
  have pq := h.oriented.ne_of_nb link
  have free : p ∉ insert q X := by simp [pq,hp.1]
  have sz := cut_insert h.oriented hq.1
  rw [h.port_incidences sub large room four hq, four,h.cubic q link.right_mem] at sz
  have add := cut_insert h.oriented free
  have nq : q ∉ nbs G p ∩ X := fun hh => hq.1 (Finset.mem_inter.1 hh).2
  rw [Finset.inter_insert_of_mem (mem_nbs.2 link),Finset.card_insert_of_notMem nq,
    h.port_incidences sub large room four hp,h.cubic p link.left_mem] at add
  rw [Finset.card_insert_of_notMem free,Finset.card_insert_of_notMem hq.1]
  omega

theorem C4C.linked_port_star (h : C4C G) (sub : X ⊆ supp G) (large : 2 ≤ X.card)
    (room : X.card + 3 ≤ (supp G).card) (four : (cut G X).card = 4)
    (hp : OuterAt G X p) (hq : OuterAt G X q) (link : Nb G p q)
    (ha : a ∈ X) (arm : Nb G p a) : ∃ z, Star G p a q z ∧ z ∉ insert p (insert q X) := by
  obtain ⟨z,star⟩ := exists_star₂ h.oriented (h.cubic p link.left_mem) arm link
    (fun eq => hq.1 (eq ▸ ha))
  have zp := (h.oriented.ne_of_nb star.nb₃).symm
  have away : z ∉ X := fun hz =>
    star.ac (h.fourPole_unique sub large room four hp.1 ha hz arm star.nb₃)
  exact ⟨z,star,by simp [zp,star.bc.symm,away]⟩

/-- Distinct inner endpoints force distinct exterior ports on a four-cut. -/
theorem C4C.four_pole_injective (h : C4C G) (sub : X ⊆ supp G) (large : 2 ≤ X.card)
    (room : X.card + 3 ≤ (supp G).card) (four : (cut G X).card = 4)
    {u t : Fin 4 → ℕ} (inj : Function.Injective u) (inX : ∀ i, u i ∈ X)
    (outX : ∀ i, t i ∉ X) (arc : ∀ i, Nb G (t i) (u i)) : Function.Injective t := by
  intro i j eq
  exact inj (h.fourPole_unique sub large room four (outX i) (inX i) (inX j) (arc i) (eq ▸ arc j))

/-- Replacing entries i and j in an enumeration of four boundary edges.
The other two entries retain their old exterior names. -/
theorem C4C.expand_four_ports (h : C4C G) (sub : X ⊆ supp G) (large : 2 ≤ X.card)
    (room : X.card + 5 ≤ (supp G).card) (four : (cut G X).card = 4)
    (u t : Fin 4 ↪ ℕ) (inside : ∀ i, u i ∈ X) (outside : ∀ i, t i ∉ X)
    (spokes : ∀ i, Nb G (t i) (u i)) (i j : Fin 4) (link : Nb G (t i) (t j)) :
    let X' := insert (t i) (insert (t j) X)
    ∃ T : Fin 4 ↪ ℕ, (∀ k, OuterAt G X' (T k)) ∧
      Star G (t i) (u i) (t j) (T i) ∧ Star G (t j) (u j) (t i) (T j) ∧
      ∀ k, k ≠ i → k ≠ j → T k = t k := by
  let X' := insert (t i) (insert (t j) X)
  have ij : i ≠ j := fun eq => h.oriented.ne_of_nb link (congrArg t eq)
  have port (k) : OuterAt G X (t k) := ⟨outside k,u k,inside k,spokes k⟩
  obtain ⟨size,cut⟩ := h.linked_ports_cut sub large (by omega) four (port i) (port j) link
  obtain ⟨z,sz,hz⟩ := h.linked_port_star sub large (by omega) four (port i) (port j) link (inside i) (spokes i)
  obtain ⟨w,sw,hw⟩ := h.linked_port_star sub large (by omega) four (port j) (port i) link.symm (inside j) (spokes j)
  rw [Finset.insert_comm] at hw
  let U (k : Fin 4) := if k = i ∨ k = j then t k else u k
  let T (k : Fin 4) := if k = i then z else if k = j then w else t k
  have sub' : X' ⊆ supp G := Finset.insert_subset link.left_mem (Finset.insert_subset link.right_mem sub)
  have Uin (k) : U k ∈ X' := by
    by_cases ki : k = i <;> by_cases kj : k = j <;> simp_all [U,X']
  have Tout (k) : T k ∉ X' := by
    by_cases ki : k = i
    · subst k
      simpa [T,X'] using hz
    by_cases kj : k = j
    · subst k
      simpa [T,ij.symm,X'] using hw
    · simpa [T,ki,kj,X',t.injective.eq_iff] using outside k
  have adjacent (k) : Nb G (T k) (U k) := by
    by_cases ki : k = i
    · simpa [T,U,ki] using sz.nb₃.symm
    by_cases kj : k = j
    · subst k
      simpa [T,U,ij.symm] using sw.nb₃.symm
    · simpa [T,U,ki,kj] using spokes k
  have Uinj : Function.Injective U := by
    intro a b eq
    by_cases ha : a = i ∨ a = j <;> by_cases hb : b = i ∨ b = j <;> simp only [U,ha,hb,ite_true,ite_false] at eq
    · exact t.injective eq
    · exact (outside a (eq ▸ inside b)).elim
    · exact (outside b (eq ▸ inside a)).elim
    · exact u.injective eq
  have Tinj := h.four_pole_injective sub' (by change 2 ≤ (insert (t i) (insert (t j) X)).card; omega)
    (by change (insert (t i) (insert (t j) X)).card + 3 ≤ _; omega) cut Uinj Uin Tout adjacent
  refine ⟨⟨T,Tinj⟩,fun k => ⟨Tout k,U k,Uin k,adjacent k⟩,?_,?_,?_⟩
  · simpa [T] using sz
  · simpa [T,ij.symm] using sw
  · intro k ki kj
    simp [T,ki,kj]

end Seven
