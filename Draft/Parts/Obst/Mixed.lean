module

public import Draft.Parts.Obst.Pass

@[expose] public section

/-!
# The least graph as a cubic graph with inequalities

Every vertex z of degree two of the least graph A is a pass vertex p z → z → q z.  Delete these vertices
(`R = del A Z`) and remember the pairs (p z, q z) as inequalities (`D`).

* `Mix R D`: a labelling that respects R and gives different labels at the ends of every pair of D.
* `Least.mixed`: R ∪ D is oriented, its vertices have degree three, `Mix R D` fails, but holds after the
  deletion of any arc of R or any pair of D; every pair of D is a path p → z → q of A through a vertex outside
  R ∪ D; R ⊆ A; the order of R ∪ D is the order of A minus the number of pairs.
-/
namespace Seven.Obst
open Seven

def Mix (R D : Finset (ℕ × ℕ)) : Prop := ∃ f : ℕ → Fin 7, QMap R f ∧ ∀ e ∈ D, f e.1 ≠ f e.2

variable {A : Finset (ℕ × ℕ)}

/-- the data of a pass vertex -/
def PassAt (A : Finset (ℕ × ℕ)) (z : ℕ) (uw : ℕ × ℕ) : Prop :=
  uw.1 ≠ uw.2 ∧ (uw.1, z) ∈ A ∧ (z, uw.2) ∈ A ∧ (∀ x, Nb A z x ↔ x = uw.1 ∨ x = uw.2) ∧
    ∀ f, QMap (del A {z}) f → f uw.1 = f uw.2

open Classical in
/-- the two neighbours of a vertex of degree two -/
noncomputable def ends (A : Finset (ℕ × ℕ)) (z : ℕ) : ℕ × ℕ :=
  if h : ∃ uw, PassAt A z uw then h.choose else (0, 0)

theorem Least.ends_spec (L : Least A) {z : ℕ} (hz : deg A z = 2) : PassAt A z (ends A z) := by
  have h : ∃ uw, PassAt A z uw := by
    obtain ⟨u, w, a, b, c, d, e⟩ := L.pass hz
    exact ⟨(u, w), a, b, c, d, e⟩
  simp only [ends, dite_eq_left h]
  exact h.choose_spec

/-- the vertices of degree two -/
def twos (A : Finset (ℕ × ℕ)) : Finset ℕ := (supp A).filter fun v => deg A v = 2

theorem mem_twos {v : ℕ} : v ∈ twos A ↔ v ∈ supp A ∧ deg A v = 2 := Finset.mem_filter

/-- the pairs -/
noncomputable def pairs (A : Finset (ℕ × ℕ)) : Finset (ℕ × ℕ) := (twos A).image (ends A)

section
variable (L : Least A)
include L

theorem Least.ends_not_two {z : ℕ} (hz : z ∈ twos A) :
    (ends A z).1 ∉ twos A ∧ (ends A z).2 ∉ twos A := by
  have P := L.ends_spec (mem_twos.1 hz).2
  constructor <;> intro m
  · exact L.two_not_adj (mem_twos.1 hz).2 (mem_twos.1 m).2 (Or.inr P.2.1)
  · exact L.two_not_adj (mem_twos.1 hz).2 (mem_twos.1 m).2 (Or.inl P.2.2.1)

/-- the ends of a pass vertex are not adjacent -/
theorem Least.ends_not_adj {z : ℕ} (hz : z ∈ twos A) : ¬ Nb A (ends A z).1 (ends A z).2 := by
  have P := L.ends_spec (mem_twos.1 hz).2
  intro n
  obtain ⟨f, hf⟩ := L.proper_del (X := {z}) ⟨z, by simp, (mem_twos.1 hz).1⟩
  have zu : (ends A z).1 ≠ z := L.ori.ne_of_nb (Or.inl P.2.1)
  have zw : (ends A z).2 ≠ z := (L.ori.ne_of_nb (Or.inl P.2.2.1)).symm
  have : Nb (del A {z}) (ends A z).1 (ends A z).2 := nb_del.2 ⟨n, by simpa using zu, by simpa using zw⟩
  exact hf.ne this (P.2.2.2.2 f hf)

/-- two pass vertices have different pairs of ends -/
theorem Least.ends_ne {z z' : ℕ} (hz : z ∈ twos A) (hz' : z' ∈ twos A) (ne : z ≠ z')
    (h : ((ends A z).1 = (ends A z').1 ∧ (ends A z).2 = (ends A z').2) ∨
      ((ends A z).1 = (ends A z').2 ∧ (ends A z).2 = (ends A z').1)) : False := by
  have P := L.ends_spec (mem_twos.1 hz).2
  have P' := L.ends_spec (mem_twos.1 hz').2
  obtain ⟨f, hf⟩ := L.proper_del (X := {z}) ⟨z, by simp, (mem_twos.1 hz).1⟩
  have e := P.2.2.2.2 f hf
  have zu : (ends A z').1 ≠ z := fun k => L.two_not_adj (mem_twos.1 hz).2 (mem_twos.1 hz').2
    (Or.inl (k ▸ P'.2.1))
  have zw : (ends A z').2 ≠ z := fun k => L.two_not_adj (mem_twos.1 hz).2 (mem_twos.1 hz').2
    (Or.inr (k ▸ P'.2.2.1))
  have a1 : (( ends A z').1, z') ∈ del A {z} := mem_del.2 ⟨P'.2.1, by simpa using zu, by simpa using Ne.symm ne⟩
  have a2 : (z', (ends A z').2) ∈ del A {z} := mem_del.2 ⟨P'.2.2.1, by simpa using Ne.symm ne, by simpa using zw⟩
  have d := exists_mid_iff.1 ⟨_, hf _ a1, hf _ a2⟩
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [← h1, ← h2] at d; exact d e
  · rw [← h1, ← h2] at d; exact d e.symm

theorem Least.ends_injOn : Set.InjOn (ends A) (twos A : Set ℕ) := by
  intro z hz z' hz' e
  by_contra ne
  exact L.ends_ne hz hz' ne (Or.inl ⟨congrArg Prod.fst e, congrArg Prod.snd e⟩)

theorem Least.card_pairs : (pairs A).card = (twos A).card :=
  Finset.card_image_of_injOn L.ends_injOn

/-- an arc at a pass vertex is one of its two arcs -/
theorem Least.arc_at_two {z : ℕ} (hz : z ∈ twos A) {e : ℕ × ℕ} (he : e ∈ A) (h : e.1 = z ∨ e.2 = z) :
    e = ((ends A z).1, z) ∨ e = (z, (ends A z).2) := by
  have P := L.ends_spec (mem_twos.1 hz).2
  obtain ⟨a, b⟩ := e
  simp only at h
  rcases h with rfl | rfl
  · rcases (P.2.2.2.1 b).1 (Or.inl he) with rfl | rfl
    · exact absurd he (L.ori _ _ P.2.1)
    · exact Or.inr rfl
  · rcases (P.2.2.2.1 a).1 (Or.inr he) with rfl | rfl
    · exact Or.inl rfl
    · exact absurd he (L.ori _ _ P.2.2.1)

/-- labelling the pass vertices -/
theorem Least.maps_of_mix {f : ℕ → Fin 7} (hf : QMap (del A (twos A)) f)
    (hd : ∀ z ∈ twos A, f (ends A z).1 ≠ f (ends A z).2) : Maps A := by
  classical
  have c : ∀ z, ∃ c : Fin 7, z ∈ twos A → paley (f (ends A z).1) c ∧ paley c (f (ends A z).2) := by
    intro z
    by_cases hz : z ∈ twos A
    · obtain ⟨c, h⟩ := exists_mid_iff.2 (hd z hz); exact ⟨c, fun _ => h⟩
    · exact ⟨0, fun h => absurd h hz⟩
  choose g hg using c
  refine ⟨fun v => if v ∈ twos A then g v else f v, fun e he => ?_⟩
  obtain ⟨a, b⟩ := e
  show paley (if a ∈ twos A then g a else f a) (if b ∈ twos A then g b else f b)
  by_cases h1 : a ∈ twos A
  · rcases L.arc_at_two h1 he (Or.inl rfl) with k | k
    · have k := Prod.mk.inj k
      exact absurd (show (ends A a).1 ∈ twos A by rw [← k.1]; exact h1) (L.ends_not_two h1).1
    · have k := Prod.mk.inj k
      have nb : b ∉ twos A := by rw [k.2]; exact (L.ends_not_two h1).2
      rw [ite_eq_left h1, ite_eq_right nb, k.2]; exact (hg _ h1).2
  by_cases h2 : b ∈ twos A
  · rcases L.arc_at_two h2 he (Or.inr rfl) with k | k
    · have k := Prod.mk.inj k
      rw [ite_eq_right h1, ite_eq_left h2, k.1]; exact (hg _ h2).1
    · have k := Prod.mk.inj k
      exact absurd (show (ends A b).2 ∈ twos A by rw [← k.2]; exact h2) (L.ends_not_two h2).2
  rw [ite_eq_right h1, ite_eq_right h2]
  exact hf _ (mem_del.2 ⟨he, h1, h2⟩)

theorem Least.not_mix : ¬ Mix (del A (twos A)) (pairs A) := by
  rintro ⟨f, hf, hd⟩
  exact L.nomap (L.maps_of_mix hf fun z hz => hd _ (Finset.mem_image_of_mem _ hz))

end

/-- a map of a part of A gives different labels at the ends of a pass vertex -/
theorem mix_of_qmap {B : Finset (ℕ × ℕ)} {f : ℕ → Fin 7} (hf : QMap B f) {z : ℕ}
    (h1 : ((ends A z).1, z) ∈ B) (h2 : (z, (ends A z).2) ∈ B) :
    f (ends A z).1 ≠ f (ends A z).2 :=
  exists_mid_iff.1 ⟨_, hf ((ends A z).1, z) h1, hf (z, (ends A z).2) h2⟩

end Seven.Obst
