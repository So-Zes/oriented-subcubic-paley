module

public import Draft.Core.GrownCheck
public import Draft.Core.PaletteCodes

@[expose] public section

/-! Shared four-port colour menus for the bounded completions. -/

namespace Seven.Bounded
open SquareMasks

private def permutations : Array ℕ := #[
  0xe4,0xb4,0xd8,0x78,0x9c,0x6c,0xe1,0xb1,
  0xc9,0x39,0x8d,0x2d,0xd2,0x72,0xc6,0x36,
  0x4e,0x1e,0x93,0x63,0x87,0x27,0x4b,0x1b]

def order (r : Fin 24) (i : Fin 4) : Fin 4 :=
  Fin.ofNat 4 ((permutations[r.val]?.getD 0) >>> (2*i.val))

def reindex (p : Fin 24) (j : ℕ) : Labels := point j ∘ order p

def number (b : Labels) := 49*(b 1-b 0).val + 7*(b 2-b 0).val + (b 3-b 0).val

def packed (p : Fin 24) : List ℕ → ℕ
  | [] => 0
  | j::rest => 2^(number (reindex p j)) ||| packed p rest

theorem pack_bit (p : Fin 24) (l : List ℕ) (i : ℕ) :
    (packed p l).testBit i = true ↔ ∃ j ∈ l, number (reindex p j) = i := by
  induction l with
  | nil => simp [packed]
  | cons j l ih =>
    simp only [packed,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_two_pow,decide_eq_true_eq,ih,List.mem_cons]
    constructor
    · rintro (eq | ⟨t,ht,eq⟩)
      · exact ⟨_,Or.inl rfl,eq⟩
      · exact ⟨_,Or.inr ht,eq⟩
    · rintro ⟨t,(rfl | ht),eq⟩
      · exact Or.inl eq
      · exact Or.inr ⟨t,ht,eq⟩

private theorem listed : ∀ i j k l : Fin 4, [i,j,k,l].Nodup → ∃ d : Fin 24,
    order d 0=i ∧ order d 1=j ∧ order d 2=k ∧ order d 3=l := by decide +kernel

theorem order_of_perm (π : Equiv.Perm (Fin 4)) : ∃ d : Fin 24, order d = π := by
  have distinct : [π 0,π 1,π 2,π 3].Nodup := by simp [List.nodup_cons,π.injective.eq_iff]
  obtain ⟨d,a,b,c,t⟩ := listed _ _ _ _ distinct
  refine ⟨d,funext fun i => ?_⟩
  fin_cases i <;> assumption

end Seven.Bounded
