module

public import Draft.Core.HalfTransfer

@[expose] public section

/-!
# The actual layers of a forcing chain

Four physical vertex names suffice for each transition. A missing child
arc supplies arbitrary labels on the old pair, so the intact outer layer
is read with a free input profile.
-/

namespace Seven.HalfProfiles

open Finset

variable {V : Type*} [DecidableEq V]

def quad (a b x y : V) : Node → V := ![a,b,x,y]

omit [DecidableEq V] in
theorem quad_inj {a b x y : V} (d : [a,b,x,y].Nodup) : Function.Injective (quad a b x y) := by
  intro i j
  fin_cases i <;> fin_cases j
  all_goals simp_all [quad, List.nodup_cons]
  all_goals grind

theorem fresh_quad {k : Bool} {A : Finset (V × V)} {a b x y : V}
    (old : Forces k A a b) (freshX : x ∉ supp A) (freshY : y ∉ supp A) (xy : x ≠ y) :
    Function.Injective (quad a b x y) := by
  have ax : a ≠ x := fun eq => freshX (eq ▸ old.left_mem)
  have bx : b ≠ x := fun eq => freshX (eq ▸ old.right_mem)
  have ay : a ≠ y := fun eq => freshY (eq ▸ old.left_mem)
  have by' : b ≠ y := fun eq => freshY (eq ▸ old.right_mem)
  apply quad_inj
  simp [old.ne, ax,bx,ay,by',xy]

@[simp] theorem stamp_alpha (a b x y : V) :
    ren (quad a b x y) Cell.alpha.intact.edges = {(x,y)} := ren_singleton

@[simp] theorem stamp_beta (a b x y : V) :
    ren (quad a b x y) Cell.beta.intact.edges = {(x,a),(a,y)} := by
  change ren _ (insert (2,0) {(0,3)}) = _
  rw [ren_insert,ren_singleton]
  rfl

@[simp] theorem stamp_gamma (a b x y : V) :
    ren (quad a b x y) Cell.gamma.intact.edges = {(a,x),(a,y),(x,b),(y,b),(a,b)} := by
  change ren _ (insert (0,2) (insert (0,3) (insert (2,1) (insert (3,1) {(0,1)})))) = _
  simp only [ren_insert,ren_singleton]
  rfl

@[simp] theorem stamp_square (a b x y : V) (s t : Bool) :
    ren (quad a b x y) (Cell.square s t).intact.edges = Seven.square s a b x y := by
  cases s <;> simp [Cell.intact,Rule.edges,Rule.squareList,Rule.part,Seven.square,quad]

@[simp] theorem stamp_join (a b x y : V) :
    ren (quad a b x y) Cell.join.intact.edges = {(a,x),(y,b)} := by
  change ren _ (insert (0,2) {(3,1)}) = _
  rw [ren_insert,ren_singleton]
  rfl

/-- The intact layer, together with every possible missing arc of the combined graph. -/
theorem Cell.attach_all (c : Cell) (free : Rule) (same : free.edges = c.intact.edges)
    (freeInput : free.input = .free) (freeOutput : free.output = .free)
    (φ : Node → V) (inj : Function.Injective φ) (A : Finset (V × V))
    (p : φ 2 ∉ supp A) (q : φ 3 ∉ supp A) (old : Supports A (φ 0) (φ 1) c.intact.input)
    (cut : ∀ e ∈ A, Supports (A.erase e) (φ 0) (φ 1) .free) :
    Supports (A ∪ ren φ c.intact.edges) (φ 2) (φ 3) c.intact.output ∧
    ∀ e ∈ A ∪ ren φ c.intact.edges,
      Supports ((A ∪ ren φ c.intact.edges).erase e) (φ 2) (φ 3) .free := by
  refine ⟨c.intact.attach φ inj A p q old, ?_⟩
  intro e he
  rcases mem_union.1 he with left | right
  · have h := cut e left
    have valid := free.attach φ inj (A.erase e)
      (fun hp => p (supp_mono (erase_subset _ _) hp))
      (fun hq => q (supp_mono (erase_subset _ _) hq)) (freeInput.symm ▸ h)
    rw [same,freeOutput] at valid
    apply valid.mono
    intro v hv
    obtain ⟨different,edge⟩ := mem_erase.1 hv
    exact (mem_union.1 edge).elim (fun k => mem_union_left _ (mem_erase.2 ⟨different,k⟩)) (mem_union_right _)
  · exact c.erase_attached φ inj A p q old right

/-- A seed and each of its one-arc deletions. -/
theorem Cell.seed_all (c : Cell) (φ : Node → V) (inj : Function.Injective φ) :
    Supports (ren φ c.intact.edges) (φ 2) (φ 3) c.intact.output ∧
      ∀ e ∈ ren φ c.intact.edges, Supports ((ren φ c.intact.edges).erase e) (φ 2) (φ 3) .free :=
  ⟨c.intact.stamp φ inj, fun _ he => c.erase_stamp φ inj he⟩

/-- Combine colourings across their shared terminals, including when a
deletion has made one of the terminals isolated. -/
theorem maps_union_free {A B : Finset (V × V)} {x y : V} (flex : Supports A x y .free)
    (live : Maps B) (overlap : ∀ z ∈ supp A, z ∈ supp B → z = x ∨ z = y) : Maps (A ∪ B) := by
  obtain ⟨g,hg⟩ := live
  obtain ⟨f,hf,l,r⟩ := flex (g x) (g y) trivial
  obtain ⟨k,map,_,_⟩ := hf.glue hg fun z h₁ h₂ => (overlap z h₁ h₂).elim
    (fun eq => eq.symm ▸ l) (fun eq => eq.symm ▸ r)
  exact ⟨k,map⟩

end Seven.HalfProfiles
