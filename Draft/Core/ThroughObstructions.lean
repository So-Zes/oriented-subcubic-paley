module

public import Draft.Core.ThroughFrameTransfer
public import Draft.Core.ThroughPlacement
public import Draft.Core.ThreeErasures
public import Draft.Core.ThroughArm

@[expose] public section

/-!
# Obstructions in matching requests at a smooth pentagon

Disjoint ends of a long chain need at least four erased arcs. On an
elementary or sporadic obstruction, classify the undirected pairs that
are missing from the original graph, attach their endpoints to the
actual six-site patch, and apply the verified finite frame theorem.
-/

namespace Seven.Through.Frame
open PairTable ChainEnds

/-- The finite check for an undirected obstruction with at most three disjoint missing edges. -/
def ModelTable : Prop :=
  ∀ {l : List Edge}, Shape l → ∀ ms : List Edge, ms.Sublist (canonical l) → ms.length ≤ 3 →
    (ends ms).Nodup → ∀ ns : List Port, ns.Nodup → ns.length = (ends ms).length →
      ¬ Girth5 (frame (canonical l) ms ns).toFinset ∨ ¬ NoSharedPentagon (frame (canonical l) ms ns).toFinset

theorem small_impossible (table : ModelTable) {G S D : Finset (ℕ × ℕ)} (v : Fin 6 → ℕ) (p : Port → ℕ)
    (iv : Function.Injective v) (interior : ∀ e ∈ inner, Nb G (v e.1) (v e.2))
    (contact : ∀ j, Nb G (v (site j)) (p j)) (girth : Girth5 G) (sep : NoSharedPentagon G)
    (matching : SeparatePorts D) (few : D.card ≤ 3)
    (outer : ∀ e ∈ D, ∀ w ∈ portPair e, ∃ i, p i = w) (outside : supp S ⊆ supp G \ range v)
    (edges : S ⊆ del G (range v) ∪ D) {l : List Edge} (shape : Shape l) (model : Copy l S) : False := by
  classical
  obtain ⟨g,ig,rfl⟩ := model
  have active (i : Fin 8) (hi : i ∈ supp l.toFinset) : g i ∈ supp (arcsOf g l) := by
    rw [arcsOf_eq_ren,supp_ren]
    exact Finset.mem_image_of_mem _ hi
  have apart (i : Fin 8) (hi : i ∈ supp l.toFinset) : g i ∉ range v :=
    (Finset.mem_sdiff.1 (outside (active i hi))).2
  obtain ⟨f,inj,same,fresh⟩ := fresh_finite_names g (supp l.toFinset) (range v) ig apart
  let ms := (canonical l).filter fun e => ¬ Nb G (f e.1) (f e.2)
  have sub : ms.Sublist (canonical l) := List.filter_sublist
  have md {e : Edge} : e ∈ ms ↔ e ∈ canonical l ∧ ¬ Nb G (f e.1) (f e.2) := by simp [ms]
  have actual (e : Edge) (he : e ∈ canonical l) : Nb (arcsOf g l) (f e.1) (f e.2) := by
    have nb := (mem_canonical.1 he).2
    rw [same _ nb.left_mem,same _ nb.right_mem,arcsOf_eq_ren]
    exact nb.ren
  have named (e : Edge) (he : e ∈ ms) : (f e.1,f e.2) ∈ D ∨ (f e.2,f e.1) ∈ D := by
    obtain ⟨mem,missing⟩ := md.1 he
    rcases actual e mem with arc | back
    · exact Or.inl ((Finset.mem_union.1 (edges arc)).resolve_left fun h => missing (Or.inl (del_subset h)))
    · exact Or.inr ((Finset.mem_union.1 (edges back)).resolve_left fun h => missing (Or.inr (del_subset h)))
  obtain ⟨size,distinct,lab,at_lab,labels⟩ := missing_placement matching outer inj
    ((canonical_nodup l).sublist sub) (fun e he => (mem_canonical.1 (md.1 he).1).1) named
  have retained (e : Edge) (he : e ∈ MarkTable.old (canonical l) ms) : Nb G (f e.1) (f e.2) := by
    obtain ⟨cn,ok⟩ : e ∈ canonical l ∧ e ∉ ms := by simpa [MarkTable.old] using he
    by_contra no
    exact ok (md.2 ⟨cn,no⟩)
  obtain ⟨z,copy⟩ := named_frame f v p inj iv (fun i j eq => fresh i (mem_range.2 ⟨j,eq.symm⟩))
    (canonical l) ms lab retained interior contact at_lab
  exact no_frame copy girth sep (table shape ms sub (size.trans few) distinct _ labels (List.length_map ..))

theorem matched_free (table : ModelTable) {G D : Finset (ℕ × ℕ)} (v : Fin 6 → ℕ) (p : Port → ℕ)
    (iv : Function.Injective v) (interior : ∀ e ∈ inner, Nb G (v e.1) (v e.2))
    (contact : ∀ j, Nb G (v (site j)) (p j)) (girth : Girth5 G) (sep : NoSharedPentagon G)
    (matching : SeparatePorts D) (few : D.card ≤ 3) (out : supp (del G (range v) ∪ D) ⊆ supp G \ range v)
    (outer : ∀ e ∈ D, ∀ w ∈ portPair e, ∃ i, p i = w) : ∀ S ⊆ del G (range v) ∪ D, ¬ Obstruction S := by
  intro S sub bad
  rcases obstruction_models bad with long | ⟨l,shape,model⟩
  · have old : S \ D ⊆ G := fun _ he => del_subset ((Finset.mem_union.1 (sub (Finset.mem_sdiff.1 he).1)).resolve_right
      (Finset.mem_sdiff.1 he).2)
    have four := long.four_erasures old girth
    omega
  · exact small_impossible table v p iv interior contact girth sep matching few outer ((supp_mono sub).trans out) sub shape model

end Seven.Through.Frame
