module

public import Draft.Core.MixedRunData
public import Draft.Parts.Arcs.Patch

@[expose] public section

/-!
# The ten-vertex patch at a mixed leaf of a good-oriented run

The first nine listed arcs are fixed. The two closing paths can each be
reversed. At the four boundary sites only the last sense is fixed.
Twenty-six base maps and their affine images cover all signed boundary
colourings. Translation removes the label of the first port.
-/

namespace Seven.MixedRunPatch

/-- Vertex order: r, q, t₁, t₀, z, z′, A₁, A₂, w₁, p₁. -/
def innerEdges : List (Fin 10 × Fin 10) :=
  [(0,3),(2,1),(6,7),(1,6),(7,0),(8,6),(8,3),(9,8),(9,2),(0,4),(4,2),(1,5),(5,3)]

def spokes : List (Fin 10 × Fin 4) := [(4,0),(5,1),(7,2),(9,3)]

def sign (s t : Bool) (e : Fin 10 × Fin 10) : Bool :=
  if e = (0,4) ∨ e = (4,2) then s else if e = (1,5) ∨ e = (5,3) then t else true

def Inner (s t : Bool) (f : Fin 10 → Fin 7) : Prop :=
  ∀ e ∈ innerEdges, incident (sign s t e) (f e.1) (f e.2)

instance (s t : Bool) (f : Fin 10 → Fin 7) : Decidable (Inner s t f) := by
  unfold Inner
  infer_instance

def Outer (u v w : Bool) (f : Fin 10 → Fin 7) (a b c d : Fin 7) : Prop :=
  incident u (f 4) a ∧ incident v (f 5) b ∧ incident w (f 7) c ∧ paley (f 9) d

instance (u v w : Bool) (f : Fin 10 → Fin 7) (a b c d : Fin 7) : Decidable (Outer u v w f a b c d) := by
  unfold Outer
  infer_instance

def Labels : Prop := ∀ s t u v w a b c d, ∃ f, Inner s t f ∧ Outer u v w f a b c d

def base (s t : Bool) (j : Fin 7) (i : Fin 10) : Fin 7 :=
  let row := ((rows s t)[j.val]?).getD 0
  ⟨((row >>> (3 * i.val)) % 8) % 7, Nat.mod_lt _ (by decide)⟩

def scale (b : ℕ) : Fin 7 := if b / 8 % 4 = 0 then 1 else if b / 8 % 4 = 1 then 2 else 4

def code (s t u v w : Bool) (x y z : Fin 7) : ℕ :=
  (choices s t u v w >>> (8 * (49 * x.val + 7 * y.val + z.val))) % 256

def index (b : ℕ) : Fin 7 := ⟨b / 32 % 7, Nat.mod_lt _ (by decide)⟩
def shift (b : ℕ) : Fin 7 := ⟨b % 8 % 7, Nat.mod_lt _ (by decide)⟩
def colouring (s t : Bool) (b : ℕ) (i : Fin 10) : Fin 7 := scale b * base s t (index b) i + shift b

private theorem inner_base : ∀ s t j, Inner s t (base s t j) := by decide +kernel

set_option maxRecDepth 10000 in
private theorem outer₀₀ : ∀ u v w x y z, Outer u v w (colouring false false (code false false u v w x y z)) 0 x y z := by
  decide +kernel

set_option maxRecDepth 10000 in
private theorem outer₀₁ : ∀ u v w x y z, Outer u v w (colouring false true (code false true u v w x y z)) 0 x y z := by
  decide +kernel

set_option maxRecDepth 10000 in
private theorem outer₁₀ : ∀ u v w x y z, Outer u v w (colouring true false (code true false u v w x y z)) 0 x y z := by
  decide +kernel

set_option maxRecDepth 10000 in
private theorem outer₁₁ : ∀ u v w x y z, Outer u v w (colouring true true (code true true u v w x y z)) 0 x y z := by
  decide +kernel

private theorem outer_cert (s t u v w : Bool) (x y z : Fin 7) :
    Outer u v w (colouring s t (code s t u v w x y z)) 0 x y z := by
  cases s <;> cases t
  · exact outer₀₀ ..
  · exact outer₀₁ ..
  · exact outer₁₀ ..
  · exact outer₁₁ ..

private theorem Inner.aut {s t : Bool} {f : Fin 10 → Fin 7} (hf : Inner s t f) {g : Fin 7 → Fin 7}
    (aut : Aut g) : Inner s t (g ∘ f) := fun e he => aut.incident (hf e he)

private theorem Outer.aut {u v w : Bool} {f : Fin 10 → Fin 7} {a b c d : Fin 7} (hf : Outer u v w f a b c d)
    {g : Fin 7 → Fin 7} (aut : Aut g) : Outer u v w (g ∘ f) (g a) (g b) (g c) (g d) :=
  ⟨aut.incident hf.1, aut.incident hf.2.1, aut.incident hf.2.2.1, aut.paley hf.2.2.2⟩

/-- The complete finite table of §10.3(b), including equal exterior colours. -/
theorem labels : Labels := by
  intro s t u v w a b c d
  let n := code s t u v w (b - a) (c - a) (d - a)
  have m : scale n = 1 ∨ scale n = 2 ∨ scale n = 4 := by
    unfold scale
    split
    · exact Or.inl rfl
    · split
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
  let translate := fun x : Fin 7 => x + a
  have tr : Aut translate := by simpa [translate] using aut_affine 1 (Or.inl rfl) a
  have inner : Inner s t (colouring s t n) :=
    (inner_base s t (index n)).aut (aut_affine (scale n) m (shift n))
  have bound := outer_cert s t u v w (b - a) (c - a) (d - a)
  refine ⟨translate ∘ colouring s t n, inner.aut tr, ?_⟩
  simpa only [n, translate, zero_add, sub_add_cancel] using bound.aut tr

end Seven.MixedRunPatch
