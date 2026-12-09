module

public import Draft.Core.ClosedWord
public import Draft.Core.WordArm
public import Draft.Core.PinPullback

@[expose] public section

/-!
# Reading a reduced path as a word

The trace records the vertex and outgoing sign at each site. A single
marked arm contributes its five-colour palette. A retained arm or branch
vertex contributes a signed neighbourhood of its exterior colour.
-/

namespace Seven.PathWord

open Finset

/-- Ordered path arcs from a list of vertices with signs toward their
successors. The last vertex has no outgoing path arc. -/
def nextName (last : ℕ) (word : List (ℕ × Bool)) : ℕ :=
  ((word.head?).map Prod.fst).getD last

def bonds (last : ℕ) : List (ℕ × Bool) → Finset (ℕ × ℕ)
  | [] => ∅
  | (v, s) :: xs => insert (ArcPin.leg v (nextName last xs) s) (bonds last xs)

theorem qmap_bond {u v : ℕ} {s : Bool} {f : ℕ → Colour} {A : Finset (ℕ × ℕ)} :
    QMap (insert (ArcPin.leg u v s) A) f ↔ incident s (f u) (f v) ∧ QMap A f := by
  cases s <;> simp [ArcPin.leg]

private def siteLocation (x : Site) : ℕ × Bool := (x.name, x.forward)

private theorem next_site (last : ℕ) (xs : List Site) :
    nextName last (xs.map siteLocation) = first last xs := by cases xs <;> rfl

theorem Fits.bonds {last : ℕ} {finish : Colours} {f : ℕ → Colour} {xs : List Site}
    (h : Fits last finish f xs) : QMap (bonds last (xs.map siteLocation)) f := by
  induction xs with
  | nil => exact qmap_empty
  | cons x xs ih =>
    apply qmap_bond.2
    exact ⟨by simpa only [next_site] using h.2.1, ih h.2.2⟩

theorem Fits.palette {last : ℕ} {finish : Colours} {f : ℕ → Colour} {xs : List Site}
    (h : Fits last finish f xs) {x : Site} (hx : x ∈ xs) : f x.name ∈ x.labels := by
  induction xs with
  | nil => exact (List.not_mem_nil hx).elim
  | cons a xs ih =>
    rcases List.mem_cons.1 hx with rfl | mem
    · exact h.1
    · exact ih h.2.2 mem

theorem Fits.last {last : ℕ} {finish : Colours} {f : ℕ → Colour} {xs : List Site}
    (h : Fits last finish f xs) : f last ∈ finish := by
  induction xs with
  | nil => exact h
  | cons a xs ih => exact ih h.2.2

inductive ArmContact (arms : Finset ℕ) where
  | marked (a : arms)
  | fixed (arm : ℕ) (toward : Bool)
deriving DecidableEq

structure RawSite (arms : Finset ℕ) where
  name : ℕ
  forward : Bool
  contact : ArmContact arms

namespace RawSite

variable {G H : Finset (ℕ × ℕ)} {vset arms : Finset ℕ} (P : MarkedArms G H vset arms)

def location (x : RawSite arms) : ℕ × Bool := (x.name,x.forward)

def fixed (x : RawSite arms) : Bool :=
  match x.contact with | .marked _ => false | .fixed _ _ => true

def colours (f : ℕ → Colour) (x : RawSite arms) : Colours :=
  match x.contact with | .marked a => P.palette f a | .fixed a s => row s (f a)

def read {f : ℕ → Colour} (hf : QMap H f) (x : RawSite arms) : Site where
  name := x.name
  labels := colours P f x
  forward := x.forward
  pinned := fixed x
  enough := by
    cases e : x.contact with
    | marked a => simpa [colours, fixed, e] using (P.palette_card hf a.property).ge
    | fixed a s => simp [colours, fixed, e, row_card]

def isolated (pinned : Bool) : List (RawSite arms) → Prop
  | [] => True
  | x :: xs => (pinned = true → x.fixed = false) ∧ isolated x.fixed xs

theorem isolated_read {f : ℕ → Colour} (hf : QMap H f) (xs : List (RawSite arms)) {b : Bool}
    (h : isolated b xs) : Isolated b (xs.map (read P hf)) := by
  induction xs generalizing b with
  | nil => trivial
  | cons x xs ih => exact ⟨h.1, ih h.2⟩

end RawSite

/-- The raw word between the two leaves, before assigning the exterior
colours. Each leaf has two marked arms. -/
structure ClosedTrace (arms : Finset ℕ) where
  start : ℕ
  last : ℕ
  forward : Bool
  inner : List (RawSite arms)
  left : Bool → arms
  right : Bool → arms

namespace ClosedTrace

variable {G H : Finset (ℕ × ℕ)} {arms : Finset ℕ} (t : ClosedTrace arms)

def siteNames := t.start :: (t.inner.map RawSite.name ++ [t.last])
def sites := t.siteNames.toFinset
def edges := bonds t.last ((t.start,t.forward) :: t.inner.map RawSite.location)

def leaf (P : MarkedArms G H t.sites arms) (f : ℕ → Colour) (ends : Bool → arms) : Colours :=
  P.palette f (ends false) ∩ P.palette f (ends true)

theorem big_leaf (P : MarkedArms G H t.sites arms) {f : ℕ → Colour} (hf : QMap H f)
    (ends : Bool → arms) : 3 ≤ (t.leaf P f ends).card := by
  have h := inter_count (P.palette f (ends false)) (P.palette f (ends true))
  rw [P.palette_card hf (ends false).property, P.palette_card hf (ends true).property] at h
  unfold leaf
  omega

/-- The graph-facing form of W assigns labels to the original path vertices
and respects their actual directed path arcs. -/
theorem colour (P : MarkedArms G H t.sites arms) {f : ℕ → Colour} (hf : QMap H f)
    (nd : t.siteNames.Nodup) (apart : RawSite.isolated false t.inner) :
    ∃ k : ℕ → Colour, QMap t.edges k ∧ k t.start ∈ t.leaf P f t.left ∧
      k t.last ∈ t.leaf P f t.right ∧
      ∀ x ∈ t.inner, k x.name ∈ RawSite.colours P f x := by
  let word := t.inner.map (RawSite.read P hf)
  have names_eq : names word t.last = t.inner.map RawSite.name ++ [t.last] := by
    simp [word, names, List.map_map, Function.comp_def, RawSite.read]
  have distinct : (t.start :: names word t.last).Nodup := by rwa [names_eq]
  obtain ⟨k,left,edge,fit⟩ := no_open t.start t.last t.forward _ _ word
    (t.big_leaf P hf t.left) (t.big_leaf P hf t.right) (RawSite.isolated_read P hf t.inner apart) distinct
  have loc : word.map siteLocation = t.inner.map RawSite.location := by
    simp [word, List.map_map, Function.comp_def, siteLocation, RawSite.read, RawSite.location]
  refine ⟨k, ?_, left, fit.last, fun x hx => fit.palette (List.mem_map_of_mem hx)⟩
  unfold edges
  rw [← loc]
  exact qmap_bond.2 ⟨by simpa only [next_site] using edge, fit.bonds⟩

end ClosedTrace
end Seven.PathWord
