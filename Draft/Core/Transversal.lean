module

public import Mathlib

@[expose] public section

/-!
# Nonadjacent representatives on the integer line

The two partitions of the integers into consecutive pairs cover every adjacency.
Hall's theorem for the first partition reserves two distinct pairs for each class,
with a single shared dummy to allow one missing reservation. Hall's theorem for the
second partition then selects one position per class.
-/

namespace Seven
namespace Transversal

open Finset

/-- The block of an integer in one of the two pair partitions. -/
def block (offset x : ℤ) : ℤ := (x + offset) / 2

/-- A block contains at most two integers. -/
theorem blocks_capacity (offset : ℤ) (s : Finset ℤ) :
    s.card ≤ (s.image (block offset)).card * 2 := by
  let bit (x : ℤ) : Bool := decide ((x + offset) % 2 = 0)
  let code (x : ℤ) := (block offset x, bit x)
  have hinj : Function.Injective code := by
    intro x y h
    have hq := congrArg Prod.fst h
    have hb := congrArg Prod.snd h
    change (x + offset) / 2 = (y + offset) / 2 at hq
    change bit x = bit y at hb
    by_cases hx : (x + offset) % 2 = 0 <;> by_cases hy : (y + offset) % 2 = 0
    all_goals simp_all [bit]
    omega
  have h := card_le_card_of_injOn (s := s)
    (t := (s.image (block offset)).product (univ : Finset Bool)) code
    (fun x hx => mem_product.2 ⟨mem_image_of_mem _ hx, mem_univ _⟩) hinj.injOn
  simpa using h

variable {ι : Type*} [Finite ι]

/-- Two reserved positions per class, allowing one absent position across all classes. -/
private theorem reserve (k : ℤ) (V : ι → Finset ℤ)
    (enough : ∀ J : Finset ι, 2 * J.card ≤ ((J.biUnion V).image (block k)).card + 1) :
    ∃ p : ι × Bool → Option ℤ, Function.Injective (fun i => (p i).map (block k)) ∧
      ∀ i x, p i = some x → x ∈ V i.1 := by
  classical
  let candidates (i : ι × Bool) := ((V i.1).image (block k)).insertNone
  have hall (S : Finset (ι × Bool)) : S.card ≤ (S.biUnion candidates).card := by
    rcases S.eq_empty_or_nonempty with rfl | hs
    · simp
    let J := S.image Prod.fst
    let U := J.biUnion V
    have hs' : S ⊆ J.product (univ : Finset Bool) := fun i hi =>
      mem_product.2 ⟨mem_image_of_mem _ hi, mem_univ _⟩
    have hsCard : S.card ≤ J.card * 2 := by simpa using card_le_card hs'
    have includeBlocks : (U.image (block k)).insertNone ⊆ S.biUnion candidates := by
      intro z hz
      cases z with
      | none =>
        obtain ⟨i, hi⟩ := hs
        exact mem_biUnion.2 ⟨i, hi, none_mem_insertNone⟩
      | some b =>
        obtain ⟨x, hx, rfl⟩ := mem_image.1 (some_mem_insertNone.1 hz)
        obtain ⟨j, hj, hx⟩ := mem_biUnion.1 hx
        obtain ⟨i, hi, rfl⟩ := mem_image.1 hj
        exact mem_biUnion.2 ⟨i, hi, some_mem_insertNone.2 (mem_image_of_mem _ hx)⟩
    have hcard := card_le_card includeBlocks
    rw [card_insertNone] at hcard
    have bound : 2 * J.card ≤ (U.image (block k)).card + 1 := enough J
    omega
  obtain ⟨f, hf, hmem⟩ := (all_card_le_biUnion_card_iff_existsInjective' candidates).1 hall
  have liftSlot (i : ι × Bool) : ∃ w : Option ℤ,
      w.map (block k) = f i ∧ ∀ x, w = some x → x ∈ V i.1 := by
    cases h : f i with
    | none => exact ⟨none, rfl, fun x hx => by cases hx⟩
    | some b =>
      have hb : some b ∈ candidates i := h ▸ hmem i
      obtain ⟨x, hx, hxb⟩ := mem_image.1 (some_mem_insertNone.1 hb)
      exact ⟨some x, congrArg some hxb, fun y hy => Option.some.inj hy ▸ hx⟩
  choose p hp hm using liftSlot
  exact ⟨p, fun i j hij => hf ((hp i).symm.trans (hij.trans (hp j))), hm⟩

/-- Match the reserved positions to distinct blocks of the shifted partition. -/
private theorem choose_blocks (k : ℤ) (p : ι × Bool → Option ℤ) (inj : Function.Injective p) :
    ∃ f : ι → ℤ, Function.Injective f ∧
      ∀ i, ∃ b x, p (i,b) = some x ∧ block (k + 1) x = f i := by
  classical
  let P (i : ι) := ((univ : Finset Bool).image fun b => p (i,b)).eraseNone
  let candidates (i : ι) := (P i).image (block (k + 1))
  have hall (S : Finset ι) : S.card ≤ (S.biUnion candidates).card := by
    let slots := S.product (univ : Finset Bool)
    have inside : slots.image p ⊆ (S.biUnion P).insertNone := by
      intro z hz
      obtain ⟨⟨i, b⟩, hi, rfl⟩ := mem_image.1 hz
      have his := (mem_product.1 hi).1
      cases h : p (i, b) with
      | none => exact none_mem_insertNone
      | some x =>
        apply some_mem_insertNone.2
        exact mem_biUnion.2 ⟨i, his, mem_eraseNone.2 (mem_image.2 ⟨b, mem_univ _, h⟩)⟩
    have hsCard := card_le_card inside
    rw [card_image_of_injective _ inj, card_insertNone] at hsCard
    have hslots : slots.card = S.card * 2 := by simp [slots]
    have capacity := blocks_capacity (k + 1) (S.biUnion P)
    rw [biUnion_image] at capacity
    change (S.biUnion P).card ≤ (S.biUnion candidates).card * 2 at capacity
    omega
  obtain ⟨f, hf, hmem⟩ := (all_card_le_biUnion_card_iff_existsInjective' candidates).1 hall
  refine ⟨f, hf, fun i => ?_⟩
  obtain ⟨x, hx, hxf⟩ := mem_image.1 (hmem i)
  obtain ⟨b, _, hb⟩ := mem_image.1 (mem_eraseNone.1 hx)
  exact ⟨b, x, hb, hxf⟩

/-- The first Hall matching only needs a bound on the number of occupied blocks. -/
theorem nonadjacent_of_block_count (k : ℤ) (V : ι → Finset ℤ)
    (enough : ∀ J : Finset ι, 2 * J.card ≤ ((J.biUnion V).image (block k)).card + 1) :
    ∃ f : ι → ℤ, (∀ i, f i ∈ V i) ∧ ∀ i j, i ≠ j → 2 ≤ |f i - f j| := by
  obtain ⟨p, hp, pmem⟩ := reserve k V enough
  have pinj : Function.Injective p := fun _ _ h => hp (congrArg (Option.map (block k)) h)
  obtain ⟨g, hg, slots⟩ := choose_blocks k p pinj
  choose slot f hslot hblock using slots
  refine ⟨f, fun i => pmem (i, slot i) (f i) (hslot i), ?_⟩
  intro i j hij
  have first : block k (f i) ≠ block k (f j) := by
    intro h
    apply hij
    apply congrArg Prod.fst (hp (a₁ := (i, slot i)) (a₂ := (j, slot j)) ?_)
    change (p (i, slot i)).map (block k) = (p (j, slot j)).map (block k)
    rw [hslot i, hslot j]
    exact congrArg some h
  have second : block (k + 1) (f i) ≠ block (k + 1) (f j) :=
    fun h => hij (hg ((hblock i).symm.trans (h.trans (hblock j))))
  unfold block at first second
  by_cases hl : 0 ≤ f i - f j
  · rw [abs_of_nonneg hl]
    omega
  · rw [abs_of_neg (lt_of_not_ge hl)]
    omega

/-- Lemma 13.3. Each class has a representative at distance at least two from the
representatives of all other classes. The union bound even allows classes to overlap. -/
theorem nonadjacent_representatives (V : ι → Finset ℤ)
    (big : ∀ J : Finset ι, 4 * J.card ≤ (J.biUnion V).card + 3) :
    ∃ f : ι → ℤ, (∀ i, f i ∈ V i) ∧ ∀ i j, i ≠ j → 2 ≤ |f i - f j| := by
  apply nonadjacent_of_block_count 0 V
  intro J
  have := blocks_capacity 0 (J.biUnion V)
  have := big J
  omega

end Transversal
end Seven
