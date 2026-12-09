module

public import Draft.Core.FourFrames

@[expose] public section

/-!
# Identifying the exterior ports from their degrees

The four distinct names of a four-frame exhaust its cut endpoints. Each
exterior vertex of degree two has an incident cut arc and appears among
those four names.
-/

namespace Seven

theorem FourFrame.ports {G X t} (m : FourFrame G X t) (h : C4C G) :
    range t = outerPorts G X := by
  have sub : range t ⊆ outerPorts G X := by
    intro v mem
    obtain ⟨i,rfl⟩ := mem_range.1 mem
    exact mem_outerPorts.2 (m.outer i)
  have card := h.fourPole_ports m.subset (by have := m.large; omega) m.room m.four
  have names : (range t).card=4 := by simp [range,Finset.card_image_of_injective _ t.injective]
  exact Finset.eq_of_subset_of_card_le sub (by omega)

theorem FourFrame.degree_two {G X t} (m : FourFrame G X t) (h : C4C G) {v : ℕ}
    (low : deg (del G X) v = 2) : v ∈ range t := by
  have active : v ∈ supp (del G X) := deg_pos.1 (by omega)
  obtain ⟨old,away⟩ := Finset.mem_sdiff.1 (supp_del active)
  have bal := deg_del h.oriented away
  have cubic := h.cubic v old
  have nb : (nbs G v ∩ X).Nonempty := Finset.card_pos.1 (by omega)
  obtain ⟨w,hw⟩ := nb
  obtain ⟨edge,wx⟩ := Finset.mem_inter.1 hw
  rw [m.ports h]
  exact mem_outerPorts.2 ⟨away,w,wx,mem_nbs.1 edge⟩

end Seven
