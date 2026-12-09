module

public import Draft.Core.RequestPaths

@[expose] public section

/-!
# Realizing an abstract set of disjoint requests

Use one new natural name for each two-step path. Vertices that became isolated
when the patch was removed are still counted in the exterior. This makes the
strict order estimate depend only on the number of inequalities.
-/

namespace Seven

def portPair (p : ℕ × ℕ) : Finset ℕ := {p.1, p.2}

private theorem mem_pathSites' {p : ℕ × ℕ} {x z : ℕ} :
    x ∈ pathSites p z ↔ x ∈ portPair p ∨ x = z := by
  simp [pathSites, portPair, or_left_comm, or_comm]

theorem exists_request_paths (S : Finset ℕ) (R : Finset (ℕ × ℕ))
    (old : ∀ p ∈ R, portPair p ⊆ S) (ne : ∀ p ∈ R, p.1 ≠ p.2)
    (dis : ∀ p ∈ R, ∀ q ∈ R, p ≠ q → Disjoint (portPair p) (portPair q)) :
    ∃ P : RequestPaths, P.pairs = R ∧ ∀ p, P.mid p ∉ S := by
  let m (p : ℕ × ℕ) := S.sup id + 1 + Nat.pairEquiv p
  have fresh (p : ℕ × ℕ) : m p ∉ S := by
    intro h
    have bound := Finset.le_sup (f := id) h
    change S.sup id + 1 + Nat.pairEquiv p ≤ S.sup id at bound
    omega
  have inj : Function.Injective m := by
    intro p q h
    exact Nat.pairEquiv.injective (Nat.add_left_cancel h)
  have remote {p : ℕ × ℕ} (hp : p ∈ R) {v : ℕ} (hv : v ∈ portPair p) (q : ℕ × ℕ) : v ≠ m q :=
    fun eq => fresh q (eq ▸ old p hp hv)
  refine ⟨⟨R, m, ne, fun p hp => remote hp (by simp [portPair]) p,
    fun p hp => remote hp (by simp [portPair]) p, ?_⟩, rfl, fresh⟩
  intro p hp q hq pq
  apply Finset.disjoint_left.2
  intro v hv hw
  rcases mem_pathSites'.1 hv with hv | rfl <;> rcases mem_pathSites'.1 hw with hw | eq
  · exact Finset.disjoint_left.1 (dis p hp q hq pq) hv hw
  · exact remote hp hv q eq
  · exact remote hq hw p rfl
  · exact pq (inj eq)

namespace RequestPaths

variable (P : RequestPaths) {B : Finset (ℕ × ℕ)}

/-- Every vertex of the requested graph is old or is the middle of an actual request. -/
theorem supp_bound {S : Finset ℕ} (old : supp B ⊆ S)
    (ports : ∀ p ∈ P.pairs, portPair p ⊆ S) :
    supp (P.graph B) ⊆ S ∪ P.pairs.image P.mid := by
  intro v hv
  obtain ⟨w, hw⟩ := mem_supp.1 hv
  rcases P.nb.1 hw with h | ⟨q, hq, h⟩
  · exact Finset.mem_union_left _ (old h.left_mem)
  · have site : v ∈ pathSites q (P.mid q) := supp_via .. ▸ h.left_mem
    rcases mem_pathSites'.1 site with k | rfl
    · exact Finset.mem_union_left _ (ports q hq k)
    · exact Finset.mem_union_right _ (Finset.mem_image_of_mem P.mid hq)

/-- Every added arc touches the middle of its path. -/
theorem pieces (e : ℕ × ℕ) (he : e ∈ P.graph B) :
    e ∈ B ∨ e.1 ∈ P.pairs.image P.mid ∨ e.2 ∈ P.pairs.image P.mid := by
  rcases P.edge.1 he with h | ⟨q, hq, h⟩
  · exact Or.inl h
  · simp only [via, Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with rfl | rfl
    · exact Or.inr (Or.inr (Finset.mem_image_of_mem _ hq))
    · exact Or.inr (Or.inl (Finset.mem_image_of_mem _ hq))

/-- Reading labels on a realized collection of paths returns the inequalities
on all the original ports, simultaneously. -/
theorem read_labels {f : ℕ → Fin 7} (m : QMap (P.graph B) f) :
    QMap B f ∧ ∀ p ∈ P.pairs, f p.1 ≠ f p.2 := by
  refine ⟨fun e he => m e (P.edge.2 (Or.inl he)), ?_⟩
  intro p hp
  apply labels_ne_of_request m (z := P.mid p)
  · exact P.edge.2 (Or.inr ⟨p, hp, by simp [via]⟩)
  · exact P.edge.2 (Or.inr ⟨p, hp, by simp [via]⟩)

end RequestPaths

/-- Realize all paths when the directly requested graph contains no obstruction. B already includes any directly requested
arcs. The incidences at the ports of the inequality requests are old, and
each such port has a free slot. -/
theorem CoreFailure.route_free {n G} (h : CoreFailure n G)
    (s : Stmt.ObstructionTheorem) (inner : ObstructionTipSquare)
    (girth : Girth5 G) {X : Finset ℕ} (hX : X ⊆ supp G)
    (B R : Finset (ℕ × ℕ)) (free : ∀ S ⊆ B, ¬ Obstruction S)
    (o : Oriented B) (d : Subcubic B) (old : supp B ⊆ supp G \ X)
    (size : R.card < X.card)
    (ports : ∀ p ∈ R, portPair p ⊆ supp G \ X)
    (ne : ∀ p ∈ R, p.1 ≠ p.2)
    (dis : ∀ p ∈ R, ∀ q ∈ R, p ≠ q → Disjoint (portPair p) (portPair q))
    (room : ∀ p ∈ R, deg B p.1 ≤ 2 ∧ deg B p.2 ≤ 2)
    (contact : ∀ p ∈ R, ∀ v ∈ portPair p, ∀ w, Nb B v w → Nb G v w) :
    ∃ f, QMap B f ∧ ∀ p ∈ R, f p.1 ≠ f p.2 := by
  obtain ⟨P, eq, outside⟩ := exists_request_paths (supp G) R
    (fun p hp => (ports p hp).trans Finset.sdiff_subset) ne dis
  subst R
  have fresh (p : ℕ × ℕ) (_ : p ∈ P.pairs) : P.mid p ∉ supp B :=
    fun hv => outside p ((Finset.mem_sdiff.1 (old hv)).1)
  have small : (supp (P.graph B)).card < (supp G).card :=
    smaller_of_exterior hX (P.supp_bound old ports) (lt_of_le_of_lt Finset.card_image_le size)
  have map := h.map_smaller s (P.oriented o fresh) (P.subcubic o d fresh room) small
  obtain ⟨f, hf⟩ := map (fun S sub bad => free S
    (obstruction_in_remainder (Z := P.pairs.image P.mid) inner girth
      (fun z hz => by
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hz
        exact ⟨p.1, p.2, P.tip fresh hp (contact p hp _ (by simp [portPair]))
          (contact p hp _ (by simp [portPair]))⟩) P.pieces sub bad) bad)
  exact ⟨f, P.read_labels hf⟩

/-- The inequality step of §6.1. B already includes any directly requested
arcs. The incidences at the ports of the inequality requests are old, and
each such port has a free slot. -/
theorem CoreFailure.route_inequalities {n G} (h : CoreFailure n G)
    (s : Stmt.ObstructionTheorem) (inner : ObstructionTipSquare) (ends : ShortAfterErase)
    (girth : Girth5 G) {X : Finset ℕ} (hX : X ⊆ supp G)
    (B R : Finset (ℕ × ℕ)) (e : ℕ × ℕ) (base : B ⊆ insert e (del G X))
    (o : Oriented B) (d : Subcubic B) (old : supp B ⊆ supp G \ X)
    (size : R.card < X.card)
    (ports : ∀ p ∈ R, portPair p ⊆ supp G \ X)
    (ne : ∀ p ∈ R, p.1 ≠ p.2)
    (dis : ∀ p ∈ R, ∀ q ∈ R, p ≠ q → Disjoint (portPair p) (portPair q))
    (room : ∀ p ∈ R, deg B p.1 ≤ 2 ∧ deg B p.2 ≤ 2)
    (contact : ∀ p ∈ R, ∀ v ∈ portPair p, ∀ w, Nb B v w → Nb G v w) :
    ∃ f, QMap B f ∧ ∀ p ∈ R, f p.1 ≠ f p.2 :=
  h.route_free s inner girth hX B R
    (fun S i => free_insert_of_girth ends (girth.del X) e S (i.trans base))
    o d old size ports ne dis room contact

end Seven
