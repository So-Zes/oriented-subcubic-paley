module

public import Draft.Core.ClusterReduction
public import Draft.Core.PinGeometry

@[expose] public section

/-!
# Choosing a mappable pinned graph

The representative at each cluster becomes one physical pin. The old arcs
belong to disjoint clusters, and one arm can have only one old arc. Hence
the operations commute and the hit lemma applies. All vertices of the
result avoid the reserved deleted path vertex.
-/

namespace Seven

open Finset

theorem ArcPin.support_all_within (ps : List ArcPin) {A : ArcPin.ArcSet} {X : Finset ℕ}
    (fresh : ArcPin.Fresh ps A) (old : supp A ⊆ X) (arms : ∀ p ∈ ps, p.middle ∈ X) :
    supp (ArcPin.expandAll ps A) ⊆ X := by
  induction ps generalizing A with
  | nil => exact old
  | cons p ps ih =>
    apply ih fresh.2 _ (fun q hq => arms q (List.mem_cons_of_mem p hq))
    by_cases h : p.old ∈ A
    · rw [p.support_expand h fresh.1]
      exact insert_subset (arms p List.mem_cons_self) old
    · simpa [ArcPin.expand, h] using old

namespace PathReduction

variable {G : ArcPin.ArcSet} {m : ℕ} (P : PathReduction G m)

/-- The positions satisfy Proposition 12.1. Each chosen replacement is witnessed
by the cluster it hits, so a parallel shore arc cannot be chosen by accident. -/
structure Admissible (ps : List ArcPin) : Prop where
  usable : ∀ p ∈ ps, p ∈ P.elements \ P.forbidden
  position : ∀ p ∈ ps, P.range.Allows (P.position p)
  spaced : ps.Pairwise fun p q => 2 ≤ Nat.dist (P.position p) (P.position q)
  clustered : ∀ p ∈ ps, ∃ i, p.old ∈ P.cluster i ∧ p.Effective (P.cluster i)
  independent : ps.Pairwise ArcPin.Independent

/-- Graph-facing conclusion of the word lemma, with the colours of H″
preserved. Section 12 supplies it after identifying the reduced path word
and its arm operations. -/
def WordExtension : Prop :=
  ∀ ps, P.Admissible ps → ∀ f, QMap (ArcPin.expandAll ps P.H) f →
    ∃ g, QMap G g ∧ ∀ v ∈ supp (ArcPin.expandAll ps P.H), g v = f v

/-- Proposition 13.6, including the empty family of obstructions. -/
theorem mappable_pins {n : ℕ} (failure : CoreFailure n G) (s : Stmt.ObstructionTheorem)
    (noMap : Stmt.ObstructionNoMap) (close : RecloseBeta) (gates : P.GateBounds) :
    ∃ ps, P.Admissible ps ∧ Maps (ArcPin.expandAll ps P.H) := by
  obtain ⟨f, usable, place, spaced⟩ := P.representatives gates
  let ps := (List.finRange m).map f
  have member (i : Fin m) : f i ∈ ps := List.mem_map.2 ⟨i, List.mem_finRange i, rfl⟩
  have legal (p : ArcPin) (hp : p ∈ ps) : p ∈ P.elements \ P.forbidden := by
    obtain ⟨i, _, rfl⟩ := List.mem_map.1 hp
    exact usable i
  have independent (i j : Fin m) (ne : i ≠ j) : ArcPin.Independent (f i) (f j) := by
    have a := (mem_sdiff.1 (usable i)).1
    have b := (mem_sdiff.1 (usable j)).1
    have old : (f i).old ≠ (f j).old := by
      intro eq
      exact disjoint_left.1 (P.disjoint ne) (place i).1 (by simpa only [eq] using (place j).1)
    apply ArcPin.independent_of_placed (P.cluster_sub i (place i).1) (P.cluster_sub j (place j).1)
      (P.fresh _ a) (P.fresh _ b) _ old
    exact fun eq => old (P.one_old _ a _ b eq)
  have ind : ps.Pairwise ArcPin.Independent :=
    List.pairwise_map.2 ((List.nodup_finRange m).imp fun {i j} ne => independent i j ne)
  have fresh (p : ArcPin) (hp : p ∈ ps) : p.middle ∉ supp P.H :=
    P.fresh p (mem_sdiff.1 (legal p hp)).1
  have freshList := ArcPin.fresh_of_independent ps ind fresh
  obtain ⟨o,d,_⟩ := ArcPin.legal_all ps freshList P.oriented P.subcubic
  have sizes := ArcPin.support_all_within ps freshList P.old_sites
    (fun p hp => P.arm_sites p (mem_sdiff.1 (legal p hp)).1)
  refine ⟨ps, ⟨legal, fun p hp => P.slots p (legal p hp),
    List.pairwise_map.2 ((List.nodup_finRange m).imp fun {i j} ne => spaced i j ne), ?_, ind⟩, ?_⟩
  · intro p hp
    obtain ⟨i,_,rfl⟩ := List.mem_map.1 hp
    exact ⟨i,place i⟩
  apply failure.maps_of_effective_hits s noMap close ps P.H ind fresh o d
    (lt_of_le_of_lt (card_le_card sizes) (card_erase_lt_of_mem P.reserve_mem))
  intro S sub bad
  obtain ⟨i, si⟩ := P.covers S sub bad
  exact ⟨P.cluster i, P.cluster_sub i, si, f i, member i, (place i).2⟩

/-- The long-tree case of §15 once the §11 reduction has been identified
and its §12 word and §14 gates verified. -/
theorem contradicts_failure {n : ℕ} (failure : CoreFailure n G) (s : Stmt.ObstructionTheorem)
    (noMap : Stmt.ObstructionNoMap) (close : RecloseBeta)
    (gates : P.GateBounds) (word : P.WordExtension) : False := by
  obtain ⟨ps, admissible, f, hf⟩ := P.mappable_pins failure s noMap close gates
  obtain ⟨g, hg, _⟩ := word ps admissible f hf
  exact failure.bad ⟨g,hg⟩

end PathReduction
end Seven
