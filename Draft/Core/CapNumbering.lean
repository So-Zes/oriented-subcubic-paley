module

public import Draft.Core.CapRows

@[expose] public section

/-! # Normalizing the orientations of the two cap hubs

An alpha or beta end can have its hubs exchanged so that its closing
arc or path points forward. The free pair remains in its original order.
The six positions below are precisely those used by the end table.
-/

namespace Seven.Bounded.Cap

open Finset

def exchange : Fin 5 ≃ Fin 5 := Equiv.swap 0 1

theorem normalize (s r long : Bool) (g : Fin 5 → ℕ) (inj : Function.Injective g) :
    ∃ h : Fin 5 → ℕ, Function.Injective h ∧ ren h (.square s false long : Bounded.Cap).arcs =
      ren g (.square s r long : Bounded.Cap).arcs ∧ h 2=g 2 ∧ h 3=g 3 ∧ h 4=g 4 := by
  cases r with
  | false => exact ⟨g,inj,rfl,rfl,rfl,rfl⟩
  | true =>
    have swap : ren exchange (.square s false long : Bounded.Cap).arcs =
        (.square s true long : Bounded.Cap).arcs := by cases s <;> cases long <;> decide +kernel
    exact ⟨g ∘ exchange,inj.comp exchange.injective,by rw [←ren_ren,swap],rfl,rfl,rfl⟩

def rawIndex (long : Bool) : Fin 6 → Fin 5 × Fin 5 :=
  ![(0,2),(2,1),(0,3),(3,1),(0,if long then 4 else 1),(4,1)]

def index (back long : Bool) (i : Fin 6) : Fin 5 × Fin 5 :=
  let e := rawIndex long i
  if (i=0 ∨ i=2) ∧ back=true ∨ (i=1 ∨ i=3) ∧ back=false then e.swap else e

def activeIndex (long : Bool) (i : Fin 6) := i ≠ 5 ∨ long=true

instance (long : Bool) (i : Fin 6) : Decidable (activeIndex long i) := by unfold activeIndex; infer_instance

theorem numbered : ∀ back long, (.square back false long : Bounded.Cap).arcs =
    (univ.filter (activeIndex long)).image (index back long) := by decide +kernel

theorem endpoint_order (back long : Bool) (g : Fin 5 → ℕ) (ig : Function.Injective g) (i : Fin 6) :
    let c := (Bounded.Cap.square back false long).frame g ig
    let e := Prod.map g g (index back long i)
    Endpoints e (c.edge i).1 (c.edge i).2 := by
  cases back <;> cases long <;> fin_cases i <;> first | exact Or.inl rfl | exact Or.inr rfl

theorem index_mem {back long : Bool} {i : Fin 6} (active : activeIndex long i) :
    index back long i ∈ (.square back false long : Bounded.Cap).arcs := by
  rw [numbered]
  exact mem_image_of_mem _ (mem_filter.2 ⟨mem_univ _,active⟩)

theorem covers {back long : Bool} {g : Fin 5 → ℕ} {e : ℕ × ℕ}
    (he : e ∈ ren g (.square back false long : Bounded.Cap).arcs) :
    ∃ i, activeIndex long i ∧ Prod.map g g (index back long i)=e := by
  obtain ⟨k,hk,rfl⟩ := mem_ren.1 he
  rw [numbered] at hk
  obtain ⟨i,live,rfl⟩ := mem_image.1 hk
  exact ⟨i,(mem_filter.1 live).2,rfl⟩

end Seven.Bounded.Cap
