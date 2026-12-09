module

public import Draft.Core.FourPole

@[expose] public section

/-!
# A square and its four spokes

In a cyclically four-edge-connected cubic graph a triangle cannot have two
vertices outside it. A square with at least four vertices outside has exactly
one spoke at each corner and its four spokes have distinct exterior ends.
-/

namespace Seven

variable {V : Type*} [DecidableEq V] {A : Finset (V × V)} {X : Finset V}

/-- Two distinct neighbours in a set give two internal incidences at a vertex. -/
private theorem two_internal_neighbours {v a b : V} (ne : a ≠ b) (ha : a ∈ X) (hb : b ∈ X)
    (na : Nb A v a) (nb : Nb A v b) : 2 ≤ (nbs A v ∩ X).card :=
  Finset.one_lt_card.2 ⟨a, Finset.mem_inter.2 ⟨mem_nbs.2 na, ha⟩,
    b, Finset.mem_inter.2 ⟨mem_nbs.2 nb, hb⟩, ne⟩

theorem C4C.cut_le_of_two_neighbours (h : C4C A) (sub : X ⊆ supp A)
    (two : ∀ v ∈ X, 2 ≤ (nbs A v ∩ X).card) : (cut A X).card ≤ X.card := by
  rw [card_cut_eq_sum h.oriented]
  calc
    _ ≤ ∑ _v ∈ X, 1 := by
      refine Finset.sum_le_sum fun v hv => ?_
      have bound := two v hv
      have total := Finset.card_sdiff_add_card_inter (nbs A v) X
      have size := h.cubic v (sub hv)
      rw [deg_eq_card_nbs h.oriented] at size
      omega
    _ = _ := by simp

/-- The triangle exclusion at the beginning of §5. -/
theorem C4C.no_triangle (h : C4C A) (order : 5 ≤ (supp A).card)
    (a b c : V) (ab : Nb A a b) (bc : Nb A b c) (ac : Nb A a c) : False := by
  let T : Finset V := {a, b, c}
  have hab := h.oriented.ne_of_nb ab
  have hbc := h.oriented.ne_of_nb bc
  have hac := h.oriented.ne_of_nb ac
  have size : T.card = 3 := by simp [T, hab, hac, hbc]
  have sub : T ⊆ supp A := by
    simpa only [T, Finset.insert_subset_iff, Finset.singleton_subset_iff] using
      And.intro ab.left_mem (And.intro bc.left_mem ac.right_mem)
  have upper := h.cut_le_of_two_neighbours sub (by
    intro v hv
    simp only [T, Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl
    · exact two_internal_neighbours hbc (by simp [T]) (by simp [T]) ab ac
    · exact two_internal_neighbours hac (by simp [T]) (by simp [T]) ab.symm bc
    · exact two_internal_neighbours hab (by simp [T]) (by simp [T]) ac.symm bc.symm)
  have lower := h.four T sub (by omega) (by omega)
  omega

/-- The four named vertices of a cycle. -/
def squareVertices (c : Fin 4 ↪ V) : Finset V := Finset.univ.map c

omit [DecidableEq V] in
private theorem mem_squareVertices (c : Fin 4 ↪ V) (i : Fin 4) : c i ∈ squareVertices c :=
  Finset.mem_map.2 ⟨i, Finset.mem_univ _, rfl⟩

omit [DecidableEq V] in
private theorem square_card (c : Fin 4 ↪ V) : (squareVertices c).card = 4 := by
  simp [squareVertices]

omit [DecidableEq V] in
private theorem square_prev (c : Fin 4 ↪ V) (edge : ∀ i, Nb A (c i) (c (i + 1)))
    (i : Fin 4) : Nb A (c i) (c (i - 1)) := by
  simpa using (edge (i - 1)).symm

private theorem square_prev_ne_next : ∀ i : Fin 4, i - 1 ≠ i + 1 := by decide +kernel

private theorem square_subset (c : Fin 4 ↪ V) (edge : ∀ i, Nb A (c i) (c (i + 1))) :
    squareVertices c ⊆ supp A := by
  intro v hv
  obtain ⟨i, _, rfl⟩ := Finset.mem_map.1 hv
  exact (edge i).left_mem

/-- Each vertex of a four-cycle has at most one neighbour outside. The
lower cut bound forces all four to have one. -/
theorem C4C.square_cut (h : C4C A) (order : 6 ≤ (supp A).card)
    (c : Fin 4 ↪ V) (edge : ∀ i, Nb A (c i) (c (i + 1))) :
    (cut A (squareVertices c)).card = 4 := by
  have size := square_card c
  have sub := square_subset c edge
  have upper := h.cut_le_of_two_neighbours sub (by
    intro v hv
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.1 hv
    exact two_internal_neighbours (c.injective.ne (square_prev_ne_next i))
      (mem_squareVertices c _) (mem_squareVertices c _) (square_prev c edge i) (edge i))
  have lower := h.four _ sub (by omega) (by omega)
  omega

/-- Name the four different exterior vertices in cyclic order. The equivalence
records every neighbour of each corner, so it can be used to attach a local
colouring or to enumerate the signs of the eight arcs. -/
theorem C4C.square_ports (h : C4C A) (order : 8 ≤ (supp A).card)
    (c : Fin 4 ↪ V) (edge : ∀ i, Nb A (c i) (c (i + 1))) :
    ∃ s : Fin 4 ↪ V, ∀ i, s i ∉ squareVertices c ∧
      ∀ w, Nb A (c i) w ↔ w = c (i - 1) ∨ w = c (i + 1) ∨ w = s i := by
  classical
  let X := squareVertices c
  let B := supp A \ X
  have sub : X ⊆ supp A := square_subset c edge
  have size : X.card = 4 := square_card c
  have four : (cut A X).card = 4 := h.square_cut (by omega) c edge
  have inside_ports : outerPorts A B = X := by
    have counts : (outerPorts A B).card = 4 :=
      (h.fourPole_both_ports sub (by omega) (by omega) four).2
    refine Finset.eq_of_subset_of_card_le (fun v hv => ?_) (by omega)
    obtain ⟨outside, _, _, arc⟩ := mem_outerPorts.1 hv
    by_contra hx
    exact outside (Finset.mem_sdiff.2 ⟨arc.left_mem, hx⟩)
  have spokes (i : Fin 4) : ∃ v, v ∉ X ∧ Nb A (c i) v := by
    have hi : c i ∈ outerPorts A B := inside_ports ▸ mem_squareVertices c i
    obtain ⟨_, v, hv, arc⟩ := mem_outerPorts.1 hi
    exact ⟨v, (Finset.mem_sdiff.1 hv).2, arc⟩
  choose s hout spoke using spokes
  have inj : Function.Injective s := by
    intro i j eq
    apply c.injective
    exact h.fourPole_unique sub (by omega) (by omega) four (hout i)
      (mem_squareVertices c i) (mem_squareVertices c j) (spoke i).symm (eq ▸ (spoke j).symm)
  refine ⟨⟨s, inj⟩, fun i => ⟨hout i, fun w => ?_⟩⟩
  have pn := c.injective.ne (square_prev_ne_next i)
  have ps : c (i - 1) ≠ s i := fun eq => hout i (eq ▸ mem_squareVertices c _)
  have ns : c (i + 1) ≠ s i := fun eq => hout i (eq ▸ mem_squareVertices c _)
  have within : ({c (i - 1), c (i + 1), s i} : Finset V) ⊆ nbs A (c i) := by
    simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff, mem_nbs]
    exact ⟨square_prev c edge i, edge i, spoke i⟩
  have degree := h.cubic _ (sub (mem_squareVertices c i))
  rw [deg_eq_card_nbs h.oriented] at degree
  have shape := Finset.eq_of_subset_of_card_le within (by simp [degree, pn, ps, ns])
  rw [← mem_nbs, ← shape]
  simp

end Seven
