module

public import Draft.Core.BoundedEntry
public import Draft.Core.FourFramePorts

@[expose] public section

/-!
# Transporting a bounded palette to the genuine four boundary vertices

Each named port has exterior degree two. Every such vertex is one of
the four ports. Thus the degrees and the finite renaming determine a
permutation between the menu order and the order of the actual square.
-/

namespace Seven
namespace Bounded

def HasMenu (A : Finset (ℕ × ℕ)) (t : Fin 4 ↪ ℕ) : Prop :=
  ∃ m : Menu, ∃ p : Fin 24, (m.data.2=true → (supp A).card=4) ∧
    ∀ j ∈ m.data.1, ∃ f, QMap A f ∧ f ∘ t = reindex p j

theorem Entry.transfer {G X t} (frame : FourFrame G X t) (h : C4C G)
    (r : Entry) (ok : r.valid) {g : V → ℕ} (inj : Set.InjOn g (supp (graph r.mask)))
    (eq : del G X=ren g (graph r.mask)) : HasMenu (del G X) t := by
  have supported (i : Fin 4) : r.site i ∈ supp (graph r.mask) := deg_pos.1 (by have := ok.2.1 i; omega)
  have port (i : Fin 4) : ∃ k : Fin 4, t k=g (r.site i) := by
    apply mem_range.1
    apply frame.degree_two h
    rw [eq,deg_ren inj (supported i),ok.2.1]
  choose k hk using port
  have kinj : Function.Injective k := by
    intro a b same
    apply ok.1 a b
    apply inj (supported a) (supported b)
    exact (hk a).symm.trans ((congrArg t same).trans (hk b))
  let π : Equiv.Perm (Fin 4) := Equiv.ofBijective k ⟨kinj,Finite.surjective_of_injective kinj⟩
  obtain ⟨p,order⟩ := order_of_perm π.symm
  refine ⟨r.menu,p,fun small => ?_,?_⟩
  · rw [eq,card_supp_ren inj,ok.2.2.1 small]
  · intro j member
    obtain ⟨f,map,sites⟩ := Entry.read ok member
    obtain ⟨F,draw,values⟩ := paint_image inj map
    refine ⟨F,eq ▸ draw,funext fun i => ?_⟩
    obtain ⟨v,rfl⟩ := π.surjective i
    change F (t (k v)) = point j (Bounded.order p (π v))
    rw [hk,values _ (supported v),order,Equiv.symm_apply_apply]
    exact congrFun sites v

end Bounded
end Seven
