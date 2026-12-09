module

public import Draft.Core.RouteIntervals
public import Draft.Core.LegCut

@[expose] public section

/-!
# Available physical arm slots on a simple tree path

Every site has at most two arms. At an interior site the two different
path neighbours leave at most one arm. These bounds apply separately to
both orientations of a selected route and to arms retained in a truncation.
-/

namespace Seven

open Finset

variable {G : ArcPin.ArcSet} {K A : Finset ℕ} {D : ℕ} {v : ℕ → ℕ}

def siteArms (G : ArcPin.ArcSet) (A : Finset ℕ) (z : ℕ) := A.filter fun a => Nb G z a

private theorem room_at {z x : ℕ} (o : Oriented G) (cub : ∀ w ∈ supp G, deg G w = 3)
    (hx : x ∈ K) (zx : Nb G z x) (remote : ∀ a ∈ A, a ∉ K) : (siteArms G A z).card ≤ 2 := by
  obtain ⟨a,b,star⟩ := exists_star₁ o (cub z zx.left_mem) zx
  have sub : siteArms G A z ⊆ {a,b} := by
    intro t ht
    obtain ⟨member,edge⟩ := mem_filter.1 ht
    rcases (star.nb t).1 edge with eq | eq | eq
    · exact False.elim (remote t member (eq.symm ▸ hx))
    · exact mem_insert.2 (Or.inl eq)
    · exact mem_insert.2 (Or.inr (mem_singleton.2 eq))
  exact (card_le_card sub).trans (by simp [star.bc])

theorem RouteIndex.room (I : RouteIndex G K D v) (ctx : TreeContext G K) (positive : 0<D)
    (remote : ∀ a ∈ A, a ∉ K) (i : ℕ) (hi : i ≤ D) : (siteArms G A (v i)).card ≤ 2 := by
  by_cases zero : i=0
  · subst i
    exact room_at ctx.oriented ctx.cubic (I.inside 1 (by omega)) (I.next 0 positive) remote
  · have prev := I.next (i-1) (by omega)
    rw [show i-1+1=i by omega] at prev
    exact room_at ctx.oriented ctx.cubic (I.inside _ (by omega)) prev.symm remote

theorem RouteIndex.interior_room (I : RouteIndex G K D v) (ctx : TreeContext G K)
    (remote : ∀ a ∈ A, a ∉ K) (i : ℕ) (start : 0 < i) (last : i<D) : (siteArms G A (v i)).card ≤ 1 := by
  have before := (I.next (i-1) (by omega)).symm
  rw [show i-1+1=i by omega] at before
  have after := I.next i last
  have ne : v (i-1) ≠ v (i+1) := fun h => by have eq := I.distinct _ (by omega) _ (by omega) h; omega
  obtain ⟨arm,star⟩ := exists_star₂ ctx.oriented (ctx.cubic _ before.left_mem) before after ne
  have only {t : ℕ} (ht : t ∈ siteArms G A (v i)) : t=arm := by
    obtain ⟨member,near⟩ := mem_filter.1 ht
    rcases (star.nb t).1 near with eq | eq | eq
    · exact False.elim (remote t member (eq.symm ▸ I.inside _ (by omega)))
    · exact False.elim (remote t member (eq.symm ▸ I.inside _ (by omega)))
    · exact eq
  exact card_le_one.2 (fun _ a _ b => (only a).trans (only b).symm)

end Seven
