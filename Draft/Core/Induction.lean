module

public import Draft.Parts.Contract
public import Draft.Parts.Arcs.Calc

@[expose] public section

/-!
# The exact-order induction in section 4

The induction hypothesis `Core n` already covers orders below `n`. Keeping the
order equality explicit lets surgeries use the same strict bound, even when
some of their exterior vertices become isolated.
-/

namespace Seven

/-- The data available on assuming failure at the new order of the induction. -/
structure CoreFailure (n : ℕ) (G : Finset (ℕ × ℕ)) : Prop where
  ten : 10 ≤ n
  smaller : Core n
  graph : C4C G
  order : (supp G).card = n
  bad : ¬ Maps G

/-- A proof that no exact-order failure exists suffices for the fixed contract. -/
theorem coreStep_of_no_failure
    (h : ∀ n G, CoreFailure n G → False) : Stmt.CoreStep := by
  intro n hn ih G hg hlarge hsmall
  by_cases less : (supp G).card < n
  · exact ih G hg hlarge less
  · by_contra bad
    exact h n G ⟨hn, ih, hg, by omega, bad⟩

theorem no_failure_of_coreStep (step : Stmt.CoreStep) {n G} (h : CoreFailure n G) : False := by
  apply h.bad
  apply step n h.ten h.smaller G h.graph <;> have := h.order <;> have := h.ten <;> omega

theorem coreStep_iff_no_failure :
    Stmt.CoreStep ↔ ∀ n G, CoreFailure n G → False :=
  ⟨fun step _ _ => no_failure_of_coreStep step, coreStep_of_no_failure⟩

namespace CoreFailure

variable {n : ℕ} {G H : Finset (ℕ × ℕ)}

theorem even_order (h : CoreFailure n G) : Even n :=
  h.order ▸ cubic_even h.graph.cubic

theorem support_nonempty (h : CoreFailure n G) : (supp G).Nonempty := by
  apply Finset.card_pos.1
  rw [h.order]
  have := h.ten
  omega

theorem subcubic (h : CoreFailure n G) : Subcubic G :=
  subcubic_of_supp fun v hv => (h.graph.cubic v hv).le

/-- Apply Theorem S to an arbitrary smaller surgery. It need not remain cubic
or connected. -/
theorem map_smaller (h : CoreFailure n G) (s : Stmt.ObstructionTheorem)
    (o : Oriented H) (d : Subcubic H) (small : (supp H).card < (supp G).card)
    (free : ∀ S ⊆ H, ¬ Obstruction S) : Maps H :=
  s n h.smaller H o d (h.order ▸ small) free

theorem obstruction_smaller (h : CoreFailure n G) (s : Stmt.ObstructionTheorem)
    (o : Oriented H) (d : Subcubic H) (small : (supp H).card < (supp G).card)
    (bad : ¬ Maps H) : ∃ S ⊆ H, Obstruction S := by
  by_contra! free
  exact bad (h.map_smaller s o d small free)

end CoreFailure

/-- The deletion keeps a vertex slot free at each of these exterior ports. -/
def OuterAt (A : Finset (ℕ × ℕ)) (X : Finset ℕ) (v : ℕ) : Prop :=
  v ∉ X ∧ ∃ x ∈ X, Nb A v x

namespace OuterAt

variable {A : Finset (ℕ × ℕ)} {X : Finset ℕ} {v : ℕ}

theorem mem_exterior (h : OuterAt A X v) : v ∈ supp A \ X := by
  obtain ⟨y, _, edge⟩ := h.2
  exact Finset.mem_sdiff.2 ⟨edge.left_mem, h.1⟩

theorem capacity (h : OuterAt A X v) (o : Oriented A) (d : Subcubic A) :
    deg (del A X) v ≤ 2 := by
  obtain ⟨y, hy, edge⟩ := h.2
  exact deg_del_le_two o d h.1 hy edge

end OuterAt

/-- Adding a requested directed edge requires one free incidence at each
endpoint; an existing arc in the requested direction is allowed. -/
theorem subcubic_insert_ports {A : Finset (ℕ × ℕ)} {p q : ℕ}
    (d : Subcubic A) (ne : p ≠ q) (dp : deg A p ≤ 2) (dq : deg A q ≤ 2) :
    Subcubic (insert (p, q) A) := by
  intro v
  have bound := deg_insert_le A p q v
  by_cases hp : p = v
  · subst v
    simp [ne.symm] at bound
    omega
  · by_cases hq : q = v
    · subst v
      simp [ne] at bound
      omega
    · simpa [hp, hq] using bound.trans (by simpa [hp, hq] using d v)

end Seven
