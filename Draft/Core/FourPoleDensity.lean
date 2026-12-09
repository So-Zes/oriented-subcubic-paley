module

public import Draft.Core.FourPoleExterior
public import Draft.Parts.Arcs.Transport

@[expose] public section

/-!
# Counting the old arcs of a one-arc request

Every old set of at least two vertices leaves at least four incidences
free. If a set containing the new arc leaves precisely two incidences free,
its remaining arcs comprise the entire induced graph on its support.
-/

namespace Seven

variable {G A S : Finset (ℕ × ℕ)} {X Y : Finset ℕ} {e : ℕ × ℕ}

/-- The four-cut bound for a possibly non-induced old subgraph, on a
specified enclosing vertex set. -/
theorem C4C.exterior_density (h : C4C G) (sub : X ⊆ supp G) (large : 2 ≤ X.card)
    (old : Y ⊆ supp G \ X) (pair : 2 ≤ Y.card) (inc : A ⊆ G) (sites : supp A ⊆ Y) :
    2 * A.card + 4 ≤ 3 * Y.card := by
  have lo := (h.cut_bounds_away sub large old (Finset.card_pos.1 (by omega))).2 pair
  have count := cubic_cut (A := G) (X := Y) fun v hv => h.cubic v (Finset.mem_sdiff.1 (old hv)).1
  have internal : A ⊆ inside G Y := fun a ha =>
    mem_inside.2 ⟨inc ha, sites (fst_mem_supp ha), sites (snd_mem_supp ha)⟩
  have := Finset.card_le_card internal
  omega

theorem C4C.one_arc_density (h : C4C G) (sub : X ⊆ supp G) (large : 2 ≤ X.card)
    (old : supp S ⊆ supp G \ X) (pair : 2 ≤ (supp S).card) (insideOld : S.erase e ⊆ G) :
    2 * S.card + 2 ≤ 3 * (supp S).card := by
  have bound := h.exterior_density sub large old pair insideOld (supp_mono (Finset.erase_subset _ _))
  have := Finset.pred_card_le_card_erase (s := S) (a := e)
  omega

/-- The equality case of the one-arc estimate. -/
theorem C4C.one_arc_tight (h : C4C G) (sub : X ⊆ supp G) (large : 2 ≤ X.card)
    (old : supp S ⊆ supp G \ X) (pair : 2 ≤ (supp S).card) (insideOld : S.erase e ⊆ G)
    (eq : 2 * S.card + 2 = 3 * (supp S).card) :
    e ∈ S ∧ (cut G (supp S)).card = 4 ∧ inside G (supp S) = S.erase e := by
  have keep : S.erase e ⊆ inside G (supp S) := fun a ha =>
    mem_inside.2 ⟨insideOld ha, fst_mem_supp (Finset.mem_of_mem_erase ha),
      snd_mem_supp (Finset.mem_of_mem_erase ha)⟩
  have low := (h.cut_bounds_away sub large old (Finset.card_pos.1 (by omega))).2 pair
  have count := cubic_cut (A := G) (X := supp S) fun v hv =>
    h.cubic v (Finset.mem_sdiff.1 (old hv)).1
  have k := Finset.card_le_card keep
  have present : e ∈ S := by
    by_contra absent
    simp only [Finset.erase_eq_of_notMem absent] at k
    omega
  have := Finset.card_erase_add_one present
  exact ⟨present, by omega, (Finset.eq_of_subset_of_card_le keep (by omega)).symm⟩

/-- A necessary density condition for a finite template in the exterior
with one requested arc. The support used for the bound is taken before
the arc is erased, so an isolated vertex need not be recovered. -/
theorem C4C.copied_shore_density {V : Type*} [DecidableEq V] {L D : Finset (V × V)}
    {g : V → ℕ} (h : C4C G) (sub : X ⊆ supp G) (large : 2 ≤ X.card)
    (hg : Set.InjOn g (supp L)) (small : D ⊆ L) {m : V × V} (hm : m ∈ L)
    (inPatch : Seven.ren g L ⊆ insert (g m.1, g m.2) (del G X))
    (old : supp (Seven.ren g L) ⊆ supp G \ X) (pair : 2 ≤ (supp D).card) :
    2 * (D.erase m).card + 4 ≤ 3 * (supp D).card := by
  let E := Seven.ren g (D.erase m)
  let Y := supp (Seven.ren g D)
  have onD : Set.InjOn g (supp D) := hg.mono (by exact_mod_cast supp_mono small)
  have size : Y.card = (supp D).card := card_supp_ren onD
  have names : Y ⊆ supp G \ X := (supp_mono (ren_mono small)).trans old
  have oldArcs : E ⊆ G := by
    intro a ha
    obtain ⟨b, hb, rfl⟩ := mem_ren.1 ha
    have bL := small (Finset.mem_of_mem_erase hb)
    have named := inPatch (map_mem_ren (g := g) (u := b.1) (v := b.2) bL)
    apply del_subset
    refine (Finset.mem_insert.1 named).resolve_left fun same => (Finset.mem_erase.1 hb).1 ?_
    exact injOn_arcs hg bL hm same
  have cap := h.exterior_density sub large names (size ▸ pair) oldArcs
    (supp_mono (ren_mono (Finset.erase_subset m D)))
  have card : E.card = (D.erase m).card := card_ren_sub onD (Finset.erase_subset m D)
  rwa [card, size] at cap

end Seven
