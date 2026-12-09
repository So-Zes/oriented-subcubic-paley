module

public import Draft.Core.WordTrace

@[expose] public section

/-!
# Extend a graph map along a path with no open arm

The data below involve only the graph and the named path with its marked
and retained contacts. The proof uses the word to colour the path, checks
each remaining arc, and restores the marked arms.
-/

namespace Seven.PathWord

open Finset

private theorem next_in_names (last : ℕ) (xs : List (ℕ × Bool)) :
    nextName last xs ∈ xs.map Prod.fst ++ [last] := by
  cases xs <;> simp [nextName]

private theorem leg_support (a b : ℕ) (s : Bool) : supp {ArcPin.leg a b s} = {a,b} := by
  cases s <;> simp [ArcPin.leg, pair_comm]

theorem bond_support (last : ℕ) (xs : List (ℕ × Bool)) :
    supp (bonds last xs) ⊆ (xs.map Prod.fst ++ [last]).toFinset := by
  induction xs with
  | nil => simp [bonds]
  | cons x xs ih =>
    obtain ⟨a,s⟩ := x
    simp only [bonds, List.map_cons, List.cons_append, List.toFinset_cons]
    rw [← singleton_union, supp_union, leg_support]
    have tail := List.mem_toFinset.2 (next_in_names last xs)
    exact union_subset (insert_subset (mem_insert_self ..) (singleton_subset_iff.2 (mem_insert_of_mem tail)))
      (ih.trans (subset_insert ..))

theorem ClosedTrace.edge_sites {arms : Finset ℕ} (t : ClosedTrace arms) : supp t.edges ⊆ t.sites := by
  simpa [ClosedTrace.edges, ClosedTrace.sites, ClosedTrace.siteNames, List.map_map,
    Function.comp_def, RawSite.location] using bond_support t.last ((t.start,t.forward) :: t.inner.map RawSite.location)

theorem ClosedTrace.inner_site {arms : Finset ℕ} (t : ClosedTrace arms) {x : RawSite arms}
    (hx : x ∈ t.inner) : x.name ∈ t.sites := by
  exact List.mem_toFinset.2 (List.mem_cons_of_mem _ (List.mem_append_left [t.last] (List.mem_map_of_mem hx)))

private theorem leg_respects {s : Bool} {a b : ℕ} {f : ℕ → Colour} :
    paley (f (ArcPin.leg a b s).1) (f (ArcPin.leg a b s).2) ↔ incident s (f a) (f b) := by
  cases s <;> simp [ArcPin.leg]

/-- Geometric extraction of a no-open word. Edges after arm deletion are
exterior edges, path bonds, or the one retained contact of an inner site. -/
structure ClosedPatch (G H : Finset (ℕ × ℕ)) (arms : Finset ℕ) (t : ClosedTrace arms) where
  marked : MarkedArms G H t.sites arms
  nodup : t.siteNames.Nodup
  isolated : RawSite.isolated false t.inner
  placed : ∀ a ∈ arms,
    (∃ b, a = t.left b ∧ marked.owner a = t.start) ∨
    (∃ b, a = t.right b ∧ marked.owner a = t.last) ∨
    ∃ x ∈ t.inner, ∃ key : arms, x.contact = .marked key ∧ ↑key = a ∧ marked.owner a = x.name
  retained : ∀ x ∈ t.inner, ∀ b s, x.contact = .fixed b s → b ∉ t.sites
  cover : ∀ e ∈ del G arms, e ∈ H ∨ e ∈ t.edges ∨
    ∃ x ∈ t.inner, ∃ b s, x.contact = .fixed b s ∧ e = ArcPin.leg b x.name s

private theorem leaf_mem {G H : Finset (ℕ × ℕ)} {arms : Finset ℕ} {t : ClosedTrace arms}
    {P : MarkedArms G H t.sites arms} {f : ℕ → Colour} {ends : Bool → arms} {c : Colour}
    (h : c ∈ t.leaf P f ends) (b : Bool) : c ∈ P.palette f (ends b) := by
  cases b
  · exact (mem_inter.1 h).1
  · exact (mem_inter.1 h).2

/-- Every map of the actual pinned exterior extends, with all exterior
colours fixed. This includes a converted run whenever its two new single
contacts are represented by a retained arm and a mark at the leaf. -/
theorem ClosedPatch.extend {G H : Finset (ℕ × ℕ)} {arms : Finset ℕ} {t : ClosedTrace arms}
    (P : ClosedPatch G H arms t) (o : Oriented G) {f : ℕ → Colour} (hf : QMap H f) :
    ∃ g, QMap G g ∧ ∀ v ∈ supp H, g v = f v := by
  obtain ⟨k, bonds_fit, left, right, inner⟩ := t.colour P.marked hf P.nodup P.isolated
  have keep : QMap H (MarkedArms.onSites t.sites f k) := by
    apply hf.congr
    intro v hv
    have out : v ∉ t.sites := fun h => disjoint_left.1 P.marked.exterior hv (mem_union_left _ h)
    simp [MarkedArms.onSites, out]
  have path : QMap t.edges (MarkedArms.onSites t.sites f k) :=
    bonds_fit.congr fun v hv => by simp [MarkedArms.onSites, t.edge_sites hv]
  apply P.marked.restore o f k
  · intro e he
    rcases P.cover e he with old | bond | ⟨x,hx,b,s,eq,rfl⟩
    · exact keep _ old
    · exact path _ bond
    · have fit := inner x hx
      rw [RawSite.colours, eq, mem_row] at fit
      exact leg_respects.2 (by simpa [MarkedArms.onSites, P.retained x hx b s eq, t.inner_site hx] using fit)
  · intro a ha
    rcases P.placed a ha with ⟨b,rfl,site⟩ | ⟨b,rfl,site⟩ | ⟨x,hx,key,eq,rfl,site⟩
    · rw [site]
      exact leaf_mem left b
    · rw [site]
      exact leaf_mem right b
    · rw [site]
      simpa [RawSite.colours, eq] using inner x hx

end Seven.PathWord
