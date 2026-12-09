module

public import Draft.Core.HalfProfiles
public import Draft.Parts.Arcs.ObsTransport

@[expose] public section

/-!
# Combining two-terminal colour profiles

Two old slots of a layer are already coloured in the child graph. The two
new slots are fresh and can receive the values supplied by the finite
table. A missing arc of the combined graph is missing from the child or
from the layer. Both cases preserve the requested terminal labels.
-/

namespace Seven.HalfProfiles

open Finset

variable {V : Type*} [DecidableEq V]

def Supports (A : Finset (V × V)) (a b : V) (k : Kind) : Prop :=
  ∀ x y, k.Allows x y → ∃ f : V → Colour, QMap A f ∧ f a = x ∧ f b = y

omit [DecidableEq V] in
theorem Supports.mono {A B : Finset (V × V)} {a b : V} {k : Kind} (sub : B ⊆ A)
    (h : Supports A a b k) : Supports B a b k := by
  intro x y ok
  obtain ⟨f,hf,l,r⟩ := h x y ok
  exact ⟨f,hf.mono sub,l,r⟩

omit [DecidableEq V] in
theorem Supports.swap_free {A : Finset (V × V)} {a b : V} (h : Supports A a b .free) :
    Supports A b a .free := by
  intro x y _
  obtain ⟨f,m,l,r⟩ := h y x trivial
  exact ⟨f,m,r,l⟩

/-- The labels on an isolated layer transfer through injective vertex names. -/
theorem Rule.stamp (r : Rule) (φ : Node → V) (inj : Function.Injective φ) :
    Supports (ren φ r.edges) (φ 2) (φ 3) r.output := by
  intro x y ok
  obtain ⟨c,l,h,_,map⟩ := r.realize x y ok
  let f := Function.extend φ c (fun _ => 0)
  have atSlot (i : Node) : f (φ i) = c i := inj.extend_apply ..
  refine ⟨f, ?_, (atSlot 2).trans l, (atSlot 3).trans h⟩
  intro e he
  obtain ⟨i,hi,rfl⟩ := mem_ren.1 he
  change paley (f (φ i.1)) (f (φ i.2))
  rw [atSlot,atSlot]
  exact map i hi

/-- Attach a layer to the old graph on its two old slots. -/
theorem Rule.attach (r : Rule) (φ : Node → V) (inj : Function.Injective φ) (A : Finset (V × V))
    (p : φ 2 ∉ supp A) (q : φ 3 ∉ supp A) (old : Supports A (φ 0) (φ 1) r.input) :
    Supports (A ∪ ren φ r.edges) (φ 2) (φ 3) r.output := by
  classical
  intro x y ok
  obtain ⟨c,l,h,go,map⟩ := r.realize x y ok
  obtain ⟨f,hf,a,b⟩ := old (c 0) (c 1) go
  let g := Function.update (Function.update f (φ 2) x) (φ 3) y
  have stays {v} (v₂ : v ≠ φ 2) (v₃ : v ≠ φ 3) : g v = f v := by simp [g, v₂, v₃]
  have slot (i : Node) : g (φ i) = c i := by
    fin_cases i
    · exact (stays (inj.ne (by decide)) (inj.ne (by decide))).trans a
    · exact (stays (inj.ne (by decide)) (inj.ne (by decide))).trans b
    · simpa [g, inj.ne (by decide : (2 : Node) ≠ 3)] using l.symm
    · simpa [g] using h.symm
  refine ⟨g,qmap_union.2 ⟨hf.congr (fun v hv => stays (fun eq => p (eq ▸ hv))
    (fun eq => q (eq ▸ hv))),?_⟩,(slot 2).trans l,(slot 3).trans h⟩
  intro e he
  obtain ⟨i,hi,rfl⟩ := mem_ren.1 he
  change paley (g (φ i.1)) (g (φ i.2))
  rw [slot,slot]
  exact map i hi

/-- The six kinds of undamaged grammar layers, with both possible input
orientations for squares. -/
inductive Cell where
  | alpha | beta | gamma | square (sense child : Bool) | join
deriving DecidableEq, Fintype

def Cell.intact : Cell → Rule
  | .alpha => .alpha false
  | .beta => .beta 0
  | .gamma => .gamma 0
  | .square s t => .square s t 0
  | .join => .join 0

private theorem has_row : ∀ (c : Cell) (e : Edge), e ∈ c.intact.edges →
    ∃ r : Rule, r.edges = c.intact.edges.erase e ∧ r.input = c.intact.input ∧ r.output = .free := by
  decide +kernel

private theorem erase_ren_sub (φ : Node → V) (E : Finset Edge) (e : Edge) :
    (ren φ E).erase (φ e.1,φ e.2) ⊆ ren φ (E.erase e) := by
  intro p hp
  obtain ⟨different,mem⟩ := mem_erase.1 hp
  obtain ⟨i,hi,rfl⟩ := mem_ren.1 mem
  exact mem_ren.2 ⟨i,mem_erase.2 ⟨fun eq => different (congrArg (fun t : Edge => (φ t.1,φ t.2)) eq),hi⟩,rfl⟩

/-- Any arc of a single layer can be removed, leaving both terminals free. -/
theorem Cell.erase_stamp (c : Cell) (φ : Node → V) (inj : Function.Injective φ)
    {e : V × V} (he : e ∈ ren φ c.intact.edges) :
    Supports ((ren φ c.intact.edges).erase e) (φ 2) (φ 3) .free := by
  obtain ⟨i,hi,rfl⟩ := mem_ren.1 he
  obtain ⟨r,edges,_,out⟩ := has_row c i hi
  have labels := r.stamp φ inj
  rw [edges,out] at labels
  exact labels.mono (erase_ren_sub φ c.intact.edges i)

/-- When the erased arc belongs to the new layer, the intact child
provides its two terminal labels. -/
theorem Cell.erase_attached (c : Cell) (φ : Node → V) (inj : Function.Injective φ)
    (A : Finset (V × V)) (p : φ 2 ∉ supp A) (q : φ 3 ∉ supp A)
    (old : Supports A (φ 0) (φ 1) c.intact.input) {e : V × V}
    (he : e ∈ ren φ c.intact.edges) :
    Supports ((A ∪ ren φ c.intact.edges).erase e) (φ 2) (φ 3) .free := by
  obtain ⟨i,hi,rfl⟩ := mem_ren.1 he
  obtain ⟨r,edges,input,out⟩ := has_row c i hi
  have child : Supports A (φ 0) (φ 1) r.input := input.symm ▸ old
  have full := r.attach φ inj A p q child
  rw [edges,out] at full
  apply full.mono
  intro v hv
  obtain ⟨diff,mem⟩ := mem_erase.1 hv
  exact (mem_union.1 mem).elim (mem_union_left _) fun h =>
    mem_union_right _ (erase_ren_sub φ c.intact.edges i (mem_erase.2 ⟨diff,h⟩))

end Seven.HalfProfiles
