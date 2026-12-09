module

public import Draft.Core.RequestTips

@[expose] public section

/-!
# A vertex-disjoint family of directed paths for inequality requests

The vertices of a path are stored explicitly, so all incidence and order
bounds below apply when equal parallel arcs in the base have been merged.
-/

namespace Seven

/-- The two arcs encoding one request. -/
def via (p : ℕ × ℕ) (z : ℕ) : Finset (ℕ × ℕ) := {(p.1, z), (z, p.2)}

/-- The three vertices of the path, including both ports. -/
def pathSites (p : ℕ × ℕ) (z : ℕ) : Finset ℕ := {p.1, z, p.2}

theorem supp_via (p : ℕ × ℕ) (z : ℕ) : supp (via p z) = pathSites p z := by
  ext w
  simp [via, pathSites, supp_insert, supp_singleton]

/-- All paths have distinct vertices and different paths have disjoint sites. -/
structure RequestPaths where
  pairs : Finset (ℕ × ℕ)
  mid : ℕ × ℕ → ℕ
  ends : ∀ p ∈ pairs, p.1 ≠ p.2
  left_ne : ∀ p ∈ pairs, p.1 ≠ mid p
  right_ne : ∀ p ∈ pairs, p.2 ≠ mid p
  separate : ∀ p ∈ pairs, ∀ q ∈ pairs, p ≠ q →
    Disjoint (pathSites p (mid p)) (pathSites q (mid q))

namespace RequestPaths

variable (P : RequestPaths) {B : Finset (ℕ × ℕ)} {p : ℕ × ℕ} {v : ℕ}

def graph (B : Finset (ℕ × ℕ)) : Finset (ℕ × ℕ) :=
  B ∪ P.pairs.biUnion fun p => via p (P.mid p)

theorem edge {e : ℕ × ℕ} : e ∈ P.graph B ↔ e ∈ B ∨ ∃ q ∈ P.pairs, e ∈ via q (P.mid q) := by
  simp only [graph, Finset.mem_union, Finset.mem_biUnion]

theorem nb {u w : ℕ} :
    Nb (P.graph B) u w ↔ Nb B u w ∨ ∃ q ∈ P.pairs, Nb (via q (P.mid q)) u w := by
  simp only [Nb, P.edge]
  grind

theorem local_nb (hp : p ∈ P.pairs) (hv : v ∈ pathSites p (P.mid p)) {w : ℕ}
    (h : Nb (P.graph B) v w) : Nb B v w ∨ Nb (via p (P.mid p)) v w := by
  rcases P.nb.1 h with old | ⟨q, hq, k⟩
  · exact Or.inl old
  · by_cases eq : p = q
    · exact Or.inr (eq ▸ k)
    · have hqv := k.left_mem
      rw [supp_via] at hqv
      exact False.elim (Finset.disjoint_left.1 (P.separate p hp q hq eq) hv hqv)

private theorem via_left (hp : p ∈ P.pairs) {w : ℕ} (h : Nb (via p (P.mid p)) p.1 w) :
    w = P.mid p := by
  have h₁ := P.left_ne p hp
  have h₂ := P.ends p hp
  simp_all [Nb, via]

private theorem via_right (hp : p ∈ P.pairs) {w : ℕ} (h : Nb (via p (P.mid p)) p.2 w) :
    w = P.mid p := by
  have h₁ := (P.ends p hp).symm
  have h₂ := P.right_ne p hp
  simp_all [Nb, via]

private theorem via_mid (hp : p ∈ P.pairs) {w : ℕ} (h : Nb (via p (P.mid p)) (P.mid p) w) :
    w = p.1 ∨ w = p.2 := by
  have h₁ := (P.left_ne p hp).symm
  have h₂ := (P.right_ne p hp).symm
  simp_all [Nb, via, or_comm]

theorem mid_nb (fresh : ∀ q ∈ P.pairs, P.mid q ∉ supp B) (hp : p ∈ P.pairs)
    {w : ℕ} (h : Nb (P.graph B) (P.mid p) w) : w = p.1 ∨ w = p.2 := by
  rcases P.local_nb hp (by simp [pathSites]) h with old | k
  · exact False.elim (fresh p hp old.left_mem)
  · exact P.via_mid hp k

theorem left_nb (hp : p ∈ P.pairs) {w : ℕ} (h : Nb (P.graph B) p.1 w) :
    Nb B p.1 w ∨ w = P.mid p :=
  (P.local_nb hp (by simp [pathSites]) h).imp_right (P.via_left hp)

theorem right_nb (hp : p ∈ P.pairs) {w : ℕ} (h : Nb (P.graph B) p.2 w) :
    Nb B p.2 w ∨ w = P.mid p :=
  (P.local_nb hp (by simp [pathSites]) h).imp_right (P.via_right hp)

theorem tip {G : Finset (ℕ × ℕ)} (fresh : ∀ q ∈ P.pairs, P.mid q ∉ supp B)
    (hp : p ∈ P.pairs)
    (hl : ∀ w, Nb B p.1 w → Nb G p.1 w)
    (hr : ∀ w, Nb B p.2 w → Nb G p.2 w) :
    RequestTip G (P.graph B) (P.mid p) p.1 p.2 :=
  ⟨P.ends p hp, fun _ => P.mid_nb fresh hp,
    fun w ne h => hl w ((P.left_nb hp h).resolve_right ne),
    fun w ne h => hr w ((P.right_nb hp h).resolve_right ne)⟩

private theorem reverse_path {q : ℕ × ℕ} (hp : p ∈ P.pairs) (hq : q ∈ P.pairs)
    {e : ℕ × ℕ} (he : e ∈ via p (P.mid p)) (hk : e.swap ∈ via q (P.mid q)) : False := by
  have hu : e.1 ∈ pathSites p (P.mid p) := supp_via .. ▸ fst_mem_supp he
  have hv : e.1 ∈ pathSites q (P.mid q) := supp_via .. ▸ snd_mem_supp hk
  obtain rfl : p = q := by
    by_contra ne
    exact Finset.disjoint_left.1 (P.separate p hp q hq ne) hu hv
  have h₁ := P.left_ne p hp
  have h₂ := P.right_ne p hp
  have h₃ := P.ends p hp
  rcases e with ⟨u,v⟩
  simp only [via, Finset.mem_insert, Finset.mem_singleton, Prod.swap_prod_mk, Prod.mk.injEq] at he hk
  grind

private theorem old_reverse (fresh : ∀ q ∈ P.pairs, P.mid q ∉ supp B)
    (hp : p ∈ P.pairs) {e : ℕ × ℕ} (he : e ∈ via p (P.mid p)) : e.swap ∉ B := by
  rw [via, Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with rfl | rfl
  · exact fun h => fresh p hp (fst_mem_supp h)
  · exact fun h => fresh p hp (snd_mem_supp h)

theorem oriented (o : Oriented B) (fresh : ∀ q ∈ P.pairs, P.mid q ∉ supp B) :
    Oriented (P.graph B) := by
  intro u v huv hvu
  rcases P.edge.1 huv with h | ⟨p, hp, h⟩ <;>
    rcases P.edge.1 hvu with k | ⟨q, hq, k⟩
  · exact o u v h k
  · exact P.old_reverse fresh hq k h
  · exact P.old_reverse fresh hp h k
  · exact P.reverse_path hp hq h k

theorem subcubic (o : Oriented B) (d : Subcubic B)
    (fresh : ∀ q ∈ P.pairs, P.mid q ∉ supp B)
    (room : ∀ q ∈ P.pairs, deg B q.1 ≤ 2 ∧ deg B q.2 ≤ 2) : Subcubic (P.graph B) := by
  intro v
  rw [deg_eq_card_nbs (P.oriented o fresh)]
  have port_bound {a z : ℕ} (ha : deg B a ≤ 2)
      (cover : ∀ w, Nb (P.graph B) a w → Nb B a w ∨ w = z) :
      (nbs (P.graph B) a).card ≤ 3 := by
    have sub : nbs (P.graph B) a ⊆ insert z (nbs B a) := by
      intro w hw
      rcases cover w (mem_nbs.1 hw) with old | rfl
      · exact Finset.mem_insert_of_mem (mem_nbs.2 old)
      · exact Finset.mem_insert_self ..
    rw [deg_eq_card_nbs o] at ha
    exact (Finset.card_le_card sub).trans ((Finset.card_insert_le ..).trans (by omega))
  by_cases atSite : ∃ p ∈ P.pairs, v ∈ pathSites p (P.mid p)
  · obtain ⟨p, hp, hv⟩ := atSite
    simp only [pathSites, Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl
    · exact port_bound (room p hp).1 fun _ => P.left_nb hp
    · have sub : nbs (P.graph B) (P.mid p) ⊆ {p.1, p.2} := fun w hw => by
        simpa using P.mid_nb fresh hp (mem_nbs.1 hw)
      have card := Finset.card_le_card sub
      rw [Finset.card_pair (P.ends p hp)] at card
      omega
    · exact port_bound (room p hp).2 fun _ => P.right_nb hp
  · have sub : nbs (P.graph B) v ⊆ nbs B v := by
      intro w hw
      rcases P.nb.1 (mem_nbs.1 hw) with h | ⟨q, hq, h⟩
      · exact mem_nbs.2 h
      · exact False.elim (atSite ⟨q, hq, supp_via .. ▸ h.left_mem⟩)
    exact (Finset.card_le_card sub).trans ((deg_eq_card_nbs o v) ▸ d v)

end RequestPaths
end Seven
