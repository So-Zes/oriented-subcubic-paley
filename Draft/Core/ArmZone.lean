module

public import Draft.Core.LegMove

@[expose] public section

/-!
# Ordinary, paired and shared arms at a selected tree deletion

Select the deleted tree sites and the deleted arms first. A shared arm has
no new shore arc. An arm whose paired partner is retained is ordinary in
this deletion and its retained partner is one of its exterior ports.
-/

namespace Seven

open Finset

variable {G : ArcPin.ArcSet} {K V A : Finset ℕ}

structure ArmZone (G : ArcPin.ArcSet) (K V A : Finset ℕ) : Prop where
  sites : V ⊆ K
  outside : ∀ a ∈ A, a ∉ K
  attached : ∀ a ∈ A, ∃ z ∈ V, Nb G a z

namespace ArmZone

def UniqueSite (G : ArcPin.ArcSet) (V : Finset ℕ) (a : ℕ) := ∃! z, z ∈ V ∧ Nb G a z

def Isolated (G : ArcPin.ArcSet) (A : Finset ℕ) (a : ℕ) := ∀ b ∈ A, ¬ Nb G a b

noncomputable def singles (G : ArcPin.ArcSet) (V A : Finset ℕ) : Finset ℕ := by
  classical
  exact A.filter fun a => UniqueSite G V a ∧ Isolated G A a

def pairs (G : ArcPin.ArcSet) (A : Finset ℕ) : ArcPin.ArcSet := G.filter fun e => e.1 ∈ A ∧ e.2 ∈ A

noncomputable def keys (G : ArcPin.ArcSet) (V A : Finset ℕ) :=
  (singles G V A).image (fun a => (a,a)) ∪ pairs G A

theorem mem_singles {a : ℕ} : a ∈ singles G V A ↔ a ∈ A ∧ UniqueSite G V a ∧ Isolated G A a := by
  classical
  exact Finset.mem_filter

theorem mem_keys {e : ℕ × ℕ} : e ∈ keys G V A ↔ (e.1=e.2 ∧ e.1 ∈ singles G V A) ∨ e ∈ pairs G A := by
  rcases e with ⟨a,b⟩
  simp only [keys,mem_union,mem_image,Prod.mk.injEq]
  grind

theorem outer (Z : ArmZone G K V A) {a : ℕ} (ha : a ∈ A) : OuterAt G K a := by
  obtain ⟨u,hu,edge⟩ := Z.attached _ ha
  exact ⟨Z.outside _ ha,u,Z.sites hu,edge⟩

theorem pair_run (Z : ArmZone G K V A) {e : ℕ × ℕ} (he : e ∈ pairs G A) :
    ∃ x ∈ V, ∃ y ∈ V, ArmRun G K x e.1 e.2 y := by
  obtain ⟨arc,ha,hb⟩ := mem_filter.1 he
  obtain ⟨x,hx,ax⟩ := Z.attached _ ha
  obtain ⟨y,hy,by'⟩ := Z.attached _ hb
  exact ⟨x,hx,y,hy,Z.sites hx,Z.sites hy,Z.outside _ ha,Z.outside _ hb,ax,arc,by'⟩

/-- The index of a physical mark has a canonical kind, and shared arms are exactly
those omitted from both lists. -/
theorem unmarked (Z : ArmZone G K V A) {a : ℕ} (ha : a ∈ A) (missing : a ∉ singles G V A)
    (unpaired : ∀ e ∈ pairs G A, a ≠ e.1 ∧ a ≠ e.2) : ∃ x ∈ V, ∃ y ∈ V, x ≠ y ∧ Nb G a x ∧ Nb G a y := by
  obtain ⟨x,hx,ax⟩ := Z.attached _ ha
  by_contra! no
  have only (y : ℕ) (hy : y ∈ V) (ay : Nb G a y) : y=x := by
    by_contra different
    exact no x hx y hy (Ne.symm different) ax ay
  apply missing (mem_singles.2 ⟨ha,⟨x,⟨hx,ax⟩,fun y hy => only y hy.1 hy.2⟩,?_⟩)
  intro b hb edge
  rcases edge with out | inc
  · exact (unpaired (a,b) (mem_filter.2 ⟨out,ha,hb⟩)).1 rfl
  · exact (unpaired (b,a) (mem_filter.2 ⟨inc,hb,ha⟩)).2 rfl

/-- The two retained ports and exact physical sites of every indexed move. -/
theorem framed (Z : ArmZone G K V A) (ctx : TreeContext G K) (d : Subcubic G) (girth : Girth5 G)
    (clean : NoGoodRun G K) {e : ℕ × ℕ} (he : e ∈ keys G V A) :
    ∃ m : LegMove, m.first=e.1 ∧ m.last=e.2 ∧ m.firstSite ∈ V ∧ m.lastSite ∈ V ∧ m.Valid G K (V ∪ A) := by
  rcases mem_keys.1 he with ⟨equal,single⟩ | pair
  · obtain ⟨ha,⟨u,⟨hu,au⟩,unique⟩,alone⟩ := mem_singles.1 single
    obtain ⟨q,r,star,qa,ar⟩ := ctx.arm_ports (Z.sites hu) (Z.outside _ ha) au
    have qout : q ∉ V ∪ A := notMem_union.2 ⟨fun h => star.ab (unique q ⟨h,star.nb₂⟩).symm,
      fun h => alone q h star.nb₂⟩
    have rout : r ∉ V ∪ A := notMem_union.2 ⟨fun h => star.ac (unique r ⟨h,star.nb₃⟩).symm,
      fun h => alone r h star.nb₃⟩
    let m : LegMove := ⟨q,e.1,e.1,r,u,u,star.bc⟩
    exact ⟨m,rfl,equal,hu,hu,qa,ar,mem_union_right _ ha,mem_union_right _ ha,qout,rout,
      Or.inl ⟨rfl,rfl,Z.sites hu,Z.outside _ ha,star⟩⟩
  · obtain ⟨x,hx,y,hy,run⟩ := Z.pair_run pair
    obtain ⟨q,r,sa,sb,qa,br,diff,_⟩ := run.ends ctx.oriented ctx.cubic ctx.tree girth
    obtain ⟨qK,qN,rK,rN⟩ := run.outside_ends clean ctx.oriented d ctx.tree sa sb
    let m : LegMove := ⟨q,e.1,e.2,r,x,y,diff⟩
    obtain ⟨_,ha,hb⟩ := mem_filter.1 pair
    exact ⟨m,rfl,rfl,hx,hy,qa,br,mem_union_right _ ha,mem_union_right _ hb,
      notMem_union.2 ⟨fun h => qK (Z.sites h),fun h => qN (Z.outer h)⟩,
      notMem_union.2 ⟨fun h => rK (Z.sites h),fun h => rN (Z.outer h)⟩,Or.inr ⟨run,sa,sb⟩⟩

end ArmZone
end Seven
