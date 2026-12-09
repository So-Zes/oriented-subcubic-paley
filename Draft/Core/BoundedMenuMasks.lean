module

public import Draft.Core.BoundedMenus
public import Draft.Core.PrimaryPaletteData

@[expose] public section

/-! Reading the stored palette on the physical four-port order. -/

namespace Seven.Bounded
open SquareMasks

private theorem read_packed (p : Fin 24) (l : List Nat) : PaletteData.packed p l=packed p l := by
  induction l with
  | nil => rfl
  | cons j rest ih =>
    exact congrArg (fun n : Nat => 2^(number (reindex p j)) ||| n) ih

private theorem computed (m : Menu) (p : Fin 24) : m.mask p=packed p m.data.1 :=
  (m.mask_raw p).trans (read_packed p _)

theorem Menu.meets {m : Menu} {p : Fin 24} {mask : ℕ} (h : m.mask p &&& mask ≠ 0) :
    ∃ j ∈ m.data.1, mask.testBit (number (reindex p j)) = true := by
  obtain ⟨i,hit⟩ := Nat.exists_testBit_of_ne_zero h
  simp only [Nat.testBit_and,Bool.and_eq_true,computed,pack_bit] at hit
  obtain ⟨⟨j,mem,eq⟩,ok⟩ := hit
  exact ⟨j,mem,eq ▸ ok⟩

theorem Menu.growth_meets {m : Menu} {p : Fin 24} {mask : Nat} (h : m.growthMask p &&& mask ≠ 0) :
    ∃ j ∈ m.data.1, mask.testBit (number (reindex p j)) = true :=
  Menu.meets (m:=m) (p:=p) (mask:=mask) (by rwa [← m.growth_eq_mask p])

end Seven.Bounded
