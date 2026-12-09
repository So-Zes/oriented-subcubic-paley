module

public import Draft.Core.MarkGeometry
public import Draft.Core.Induction

@[expose] public section

/-!
# A family of marked through vertices

The deletion set also includes the part to be coloured later. Each marked
vertex had an incoming and an outgoing edge to the retained exterior. The
substitute edge has the reverse direction. At girth at least five two
different vertices never create the same marked edge.
-/

namespace Seven
open MarkTable

structure SmoothFamily (G : Finset (ℕ × ℕ)) (X : Finset ℕ) where
  arms : Finset ℕ
  left : ℕ → ℕ
  right : ℕ → ℕ
  removed : arms ⊆ X
  left_out : ∀ a ∈ arms, left a ∉ X
  right_out : ∀ a ∈ arms, right a ∉ X
  incoming : ∀ a ∈ arms, (left a,a) ∈ G
  outgoing : ∀ a ∈ arms, (a,right a) ∈ G

namespace SmoothFamily

variable {G : Finset (ℕ × ℕ)} {X : Finset ℕ}

def edge (p : SmoothFamily G X) (a : ℕ) : ℕ × ℕ := (p.right a, p.left a)

def marks (p : SmoothFamily G X) := p.arms.image p.edge

def graph (p : SmoothFamily G X) := del G X ∪ p.marks

noncomputable def middle (p : SmoothFamily G X) : (ℕ × ℕ) → ℕ :=
  Function.invFunOn p.edge ↑p.arms

theorem different (p : SmoothFamily G X) (o : Oriented G) {a : ℕ} (ha : a ∈ p.arms) :
    p.right a ≠ p.left a := fun eq => o _ _ (p.incoming _ ha) (eq ▸ p.outgoing _ ha)

theorem unique (p : SmoothFamily G X) (o : Oriented G) (girth : Girth5 G) :
    Set.InjOn p.edge ↑p.arms := by
  intro a ha b hb eq
  obtain ⟨r,l⟩ := Prod.mk.inj eq
  exact girth.unique (p.different o ha) (Or.inr (p.outgoing _ ha)) (Or.inl (p.incoming _ ha))
    (r ▸ Or.inr (p.outgoing _ hb)) (l ▸ Or.inl (p.incoming _ hb))

theorem middle_edge (p : SmoothFamily G X) (o : Oriented G) (girth : Girth5 G) {a : ℕ}
    (ha : a ∈ p.arms) : p.middle (p.edge a) = a := (p.unique o girth).leftInvOn_invFunOn ha

theorem supp_bound (p : SmoothFamily G X) : supp p.graph ⊆ supp G \ X := by
  rw [graph, supp_union]
  refine Finset.union_subset supp_del ?_
  intro v hv
  obtain ⟨w,nb⟩ := mem_supp.1 hv
  rcases nb with arc | arc
  · obtain ⟨a,ha,eq⟩ := Finset.mem_image.1 arc
    obtain ⟨r,_⟩ := Prod.mk.inj eq
    exact r ▸ Finset.mem_sdiff.2 ⟨snd_mem_supp (p.outgoing a ha),p.right_out a ha⟩
  · obtain ⟨a,ha,eq⟩ := Finset.mem_image.1 arc
    obtain ⟨_,l⟩ := Prod.mk.inj eq
    exact l ▸ Finset.mem_sdiff.2 ⟨fst_mem_supp (p.incoming a ha),p.left_out a ha⟩

theorem subdivision (p : SmoothFamily G X) (o : Oriented G) (girth : Girth5 G) :
    MarkedCopy p.graph G p.marks p.middle := by
  refine ⟨Finset.subset_union_right, ?_, ?_, ?_, ?_⟩
  · intro e he
    have ⟨a,b⟩ := Finset.mem_sdiff.1 he
    exact del_subset ((Finset.mem_union.1 a).resolve_right b)
  · intro u hu v hv eq
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.1 hu
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.1 hv
    rw [p.middle_edge o girth ha, p.middle_edge o girth hb] at eq
    exact congrArg p.edge eq
  · intro e he mem
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.1 he
    rw [p.middle_edge o girth ha] at mem
    exact (Finset.mem_sdiff.1 (p.supp_bound mem)).2 (p.removed ha)
  · intro e he
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.1 he
    rw [p.middle_edge o girth ha]
    exact ⟨Or.inr (p.outgoing _ ha),Or.inr (p.incoming _ ha)⟩

theorem legal (p : SmoothFamily G X) (o : Oriented G) (sc : Subcubic G) (girth : Girth5 G)
    (sub : X ⊆ supp G) (nonempty : X.Nonempty) :
    Oriented p.graph ∧ Subcubic p.graph ∧ (supp p.graph).card < (supp G).card := by
  have model := p.subdivision o girth
  have og := model.oriented o girth (fun e he => by
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.1 he
    exact p.different o ha)
  have total := Finset.card_sdiff_add_card_eq_card sub
  have bound := Finset.card_le_card p.supp_bound
  have pos := Finset.card_pos.2 nonempty
  exact ⟨og, fun v => (model.deg_le og o v).trans (sc v), by omega⟩

end SmoothFamily
end Seven
