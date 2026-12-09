module

public import Draft.Parts.Obst.Inv
public import Draft.Parts.Obst.Beta

@[expose] public section

/-!
# Members of the list in cubic graphs without small cuts

`Cub B`: B is oriented, all its vertices have degree three, and every nontrivial cut has at least three arcs.

`classify`: if such a B contains a member of the list, then B is a transitive K4, a sporadic member (a copy of
one of the four lists or of its reversal), or a necklace: a chain with two β ends z, z' plus an arc between z and z'.
-/
namespace Seven.Obst
open Seven

variable {V : Type*} [DecidableEq V]

structure Cub (B : Finset (V × V)) : Prop where
  ori : Oriented B
  cubic : ∀ v ∈ supp B, deg B v = 3
  three : ∀ X ⊆ supp B, X.Nonempty → X ≠ supp B → 3 ≤ (cut B X).card

/-- the transitive tournament on four vertices -/
def TT (a b c d : V) : Finset (V × V) := {(a, b), (a, c), (a, d), (b, c), (b, d), (c, d)}

/-- a necklace -/
def Necklace (B : Finset (V × V)) : Prop :=
  ∃ (P Q : Finset (V × V)) (x y z z' : V), FB z false P x y ∧ FB z' true Q x y ∧ supp P ∩ supp Q = {x, y} ∧
    (B = P ∪ Q ∪ {(z, z')} ∨ B = P ∪ Q ∪ {(z', z)})

def Cls (B : Finset (V × V)) : Prop :=
  (∃ a b c d : V, [a, b, c, d].Nodup ∧ B = TT a b c d) ∨
  (∃ l ∈ sporadic, ∃ g : Fin 8 → V, Set.InjOn g ↑(supp l.toFinset) ∧
    (B = arcsOf g l ∨ B = arcsOf g (l.map Prod.swap))) ∨
  Necklace B

variable {B S : Finset (V × V)}

theorem sum_lower (T : Finset V) (h : ∀ v ∈ supp S, 3 ≤ deg S v + (if v ∈ T then 1 else 0)) :
    3 * (supp S).card ≤ 2 * S.card + T.card := by
  rw [← sum_deg_supp]
  have := Finset.sum_le_sum h
  rw [Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.sum_const, Finset.sum_const, smul_eq_mul,
    smul_eq_mul] at this
  have := Finset.card_le_card (Finset.inter_subset_right (s₁ := supp S) (s₂ := T))
  omega

theorem Cub.spans (c : Cub B) (s : S ⊆ B) (ne : S.Nonempty) (h : 3 * (supp S).card ≤ 2 * S.card + 2) :
    supp S = supp B := by
  by_contra n
  have sub : supp S ⊆ supp B := supp_mono s
  obtain ⟨e, he⟩ := ne
  have := c.three _ sub ⟨e.1, fst_mem_supp he⟩ n
  have cc := cubic_cut (A := B) (X := supp S) (fun v hv => c.cubic v (sub hv))
  have i : S ⊆ inside B (supp S) := fun e he => mem_inside.2 ⟨s he, fst_mem_supp he, snd_mem_supp he⟩
  have := Finset.card_le_card i
  omega

theorem deg_lt_exists (_s : S ⊆ B) {v : V} (h : deg S v < deg B v) :
    ∃ e ∈ B, e ∉ S ∧ (e.1 = v ∨ e.2 = v) := by
  by_contra k
  push Not at k
  have a : B.filter (fun e => e.1 = v) ⊆ S.filter (fun e => e.1 = v) := by
    intro e he; rw [Finset.mem_filter] at he ⊢
    exact ⟨by_contra fun n => (k e he.1 n).1 he.2, he.2⟩
  have b : B.filter (fun e => e.2 = v) ⊆ S.filter (fun e => e.2 = v) := by
    intro e he; rw [Finset.mem_filter] at he ⊢
    exact ⟨by_contra fun n => (k e he.1 n).2 he.2, he.2⟩
  have := Finset.card_le_card a
  have := Finset.card_le_card b
  unfold deg at h; omega

/-- an arc of B outside S at a vertex where S is already full -/
theorem full_vertex (c : Cub B) (s : S ⊆ B) {e : V × V} (he : e ∈ B) (hS : e ∉ S) {w : V}
    (hw : e.1 = w ∨ e.2 = w) (d : 3 ≤ deg S w) : False := by
  have m : w ∈ supp B := by rcases hw with rfl | rfl; exact fst_mem_supp he; exact snd_mem_supp he
  have := deg_mono (Finset.insert_subset he s) w
  rw [deg_insert hS, c.cubic w m] at this
  have one : 1 ≤ (if e.1 = w then 1 else 0) + (if e.2 = w then 1 else 0) := by
    split_ifs <;> simp_all
  omega

theorem Cub.eq_of_full (c : Cub B) (s : S ⊆ B) (h : supp S = supp B) (d : ∀ v ∈ supp S, 3 ≤ deg S v) :
    S = B := by
  apply Finset.Subset.antisymm s
  intro e he
  by_contra hS
  exact full_vertex c s he hS (Or.inl rfl) (d _ (h ▸ fst_mem_supp he))

end Seven.Obst
