module

public import Draft.Core.OverlapMasks
public import Draft.Core.PatchPortGraph
public import Draft.Core.PatchBoundary

@[expose] public section

/-!
# Physical realisation of a two-pentagon strategy

A layout optionally identifies the two middle ports. Both layouts use
the same six-coordinate colour masks. The mask of admissible tuples
enforces the one equality in the identified layout.
-/

namespace Seven.PentagonUnion.Overlap
open NamedQuery ThreeLimb

structure Palette where
  table : BoundaryMasks (Fin 6)
  eq_table : table = baseMasks

structure Layout (r : ℕ) where
  slot : Fin 6 → Fin r
  rep : Fin r → Fin 6
  section_rep : ∀ j, slot (rep j) = j
  ban : Fin r → Fin r → Bool
  cert : Fin r → Fin r → Reason 8 r
  noarc : ∀ i j, ban i j = true → (cert i j).Fits six slot {(i,j)}
  reasons : Array (Reason 8 r)
  fallback : Reason 8 r
  active : ℕ
  equality : ∀ b : Fin r → C, b (slot 0) = 0 → active.testBit (index (b ∘ slot)) = true

variable {r : ℕ}

def Layout.impossible (l : Layout r) (t : ℕ) (K : Finset (Fin r × Fin r)) : Bool :=
  decide ((l.reasons[t]?.getD l.fallback).Fits six l.slot K)

def Layout.palette (l : Layout r) (c : Palette) : BoundaryMasks (Fin r) where
  full := c.table.full
  arc i j := c.table.arc (l.rep i) (l.rep j)
  diff i j := c.table.diff (l.rep i) (l.rep j)

theorem Layout.encodes (l : Layout r) (c : Palette) (b : Fin r → C) (zero : b (l.slot 0) = 0) :
    (l.palette c).Encodes (index (b ∘ l.slot)) b := by
  have base := Overlap.encodes (b := b ∘ l.slot) zero
  rw [← c.eq_table] at base
  refine ⟨base.full,?_,?_⟩
  · intro i j
    simpa only [Layout.palette,Function.comp_apply,l.section_rep] using base.arc (l.rep i) (l.rep j)
  · intro i j
    simpa only [Layout.palette,Function.comp_apply,l.section_rep] using base.diff (l.rep i) (l.rep j)

structure Checked (l : Layout r) (c : Palette) where
  moves : Plan (Fin r)
  allowed : ℕ
  playable : moves.check l.ban l.impossible 8 ∅ = true
  spectrum : Plan.bits (l.palette c) moves &&& l.active = allowed

theorem Checked.extends {l : Layout r} {c : Palette} (strategy : Checked l c)
    (lib : ThreeLimb.Library) {s t : Fin 128} (cover : strategy.allowed &&& ext lib s t = strategy.allowed)
    {b : Fin r → C} (real : strategy.moves.Spectrum b) : ∃ a, Fits s t a (b ∘ l.slot) := by
  let d (i : Fin r) := b i + -b (l.slot 0)
  have zero : d (l.slot 0) = 0 := add_neg_cancel _
  have spectrum := Plan.bits_spec (l.palette c) (l.encodes c d zero) strategy.moves
  have member := spectrum.2 (Plan.shift real (-b (l.slot 0)))
  have hit : strategy.allowed.testBit (index (d ∘ l.slot)) = true := by
    rw [←strategy.spectrum,Nat.testBit_and,member,l.equality d zero,Bool.and_true]
  obtain ⟨a,fit⟩ := extend (b := d ∘ l.slot) zero (BoundaryMasks.bit_of_cover cover hit)
  have moved := fit.shift (b (l.slot 0))
  have undo : (fun i => (d ∘ l.slot) i + b (l.slot 0)) = b ∘ l.slot := by
    funext i
    simp [Function.comp_apply,d,add_assoc]
  exact ⟨_,undo ▸ moved⟩

theorem Checked.realize {l : Layout r} {c : Palette} (strategy : Checked l c)
    {n G} (failure : CoreFailure n G) (sTheorem : Stmt.ObstructionTheorem) (tips : ObstructionTipSquare)
    (girth : Girth5 G) (theta : NoTheta G) {v : Fin 8 → ℕ} {p : Fin r → ℕ}
    (copy : TemplateCopy six.edges G v) (q : six.Chart G v (p ∘ l.slot)) (inj : Function.Injective p) :
    ∃ f, QMap (del G (range v)) f ∧ strategy.moves.Spectrum (f ∘ p) := by
  have outer (j : Fin r) : OuterAt G (range v) (p j) := by
    simpa only [Function.comp_apply,l.section_rep] using q.outerAt (l.rep j)
  have apart (i j) : v i ≠ p j := fun eq => (outer j).1 (mem_range.2 ⟨i,eq⟩)
  have banned (i j) (bad : l.ban i j = true) : (p i,p j) ∉ G := by
    intro edge
    apply (l.cert i j).denies copy q inj apart failure.graph girth theta (l.noarc i j bad)
    intro e he
    obtain rfl := Finset.mem_singleton.1 he
    exact edge
  apply strategy.moves.realize (impossible := fun t K => l.impossible t K = true) failure sTheorem tips girth q.subset
    ⟨v 0,mem_range.2 ⟨0,rfl⟩⟩ p inj outer banned
    (fun t K ok => Reason.denies copy q inj apart failure.graph girth theta _ (of_decide_eq_true ok))
    (failure.graph.no_six_exception (q.cut_size failure.graph.oriented (fun {_ _} e => (by decide +kernel :
      ∀ i j : Fin 6, six.spot i = six.spot j → i = j) _ _ e)))
  · simpa only [q.size] using Plan.check_sound strategy.playable
  · simp [Seen]

end Seven.PentagonUnion.Overlap
