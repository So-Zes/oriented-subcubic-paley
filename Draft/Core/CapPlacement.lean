module

public import Draft.Core.CapGateColours
public import Draft.Core.GammaPins

@[expose] public section

/-! # Normalized physical ends in a saturated two-cap cluster

The free pair keeps the order of the joining arcs. The only possible
degree-two site of an attached cap is the subdivision on a beta axis.
-/

namespace Seven

open Finset ChainEnds

structure CapPlacement (E : ArcPin.ArcSet) (a b : ℕ) where
  back : Bool
  long : Bool
  name : Fin 5 → ℕ
  injective : Function.Injective name
  image : E = ren name (Bounded.Cap.square back false long).arcs
  first : name 2 = a
  second : name 3 = b

namespace CapPlacement

variable {E C : ArcPin.ArcSet} {a b : ℕ} (T : CapPlacement E a b)

abbrev model := (Bounded.Cap.square T.back false T.long).arcs

theorem active {j : Fin 5} (hj : j ∈ supp T.model) : T.name j ∈ supp E := by
  apply (congrArg (fun D : ArcPin.ArcSet => T.name j ∈ supp D) T.image).mpr
  rw [supp_ren]
  exact mem_image_of_mem _ hj

theorem tip_mem (l : T.long=true) : T.name 4 ∈ supp E := by
  apply T.active
  change (4 : Fin 5) ∈ supp (Bounded.Cap.square T.back false T.long).arcs
  rw [l]
  cases T.back <;> decide +kernel

include T in
theorem ports : a ∈ supp E ∧ b ∈ supp E := by
  have used := (Bounded.Cap.square T.back false T.long).terminals
  exact ⟨T.first ▸ T.active used.1,T.second ▸ T.active used.2⟩

private theorem degree_two : ∀ s l (j : Fin 5), j ∈ supp (Bounded.Cap.square s false l).arcs →
    2≤deg (Bounded.Cap.square s false l).arcs j := by decide +kernel

include T in
theorem lower (sub : E ⊆ C) {z : ℕ} (here : z ∈ supp E) : 2≤deg C z := by
  rw [T.image,supp_ren] at here
  obtain ⟨j,hj,rfl⟩ := mem_image.1 here
  calc
    2 ≤ deg T.model j := degree_two T.back T.long j hj
    _ = deg (ren T.name T.model) (T.name j) := (deg_ren T.injective.injOn hj).symm
    _ = deg E (T.name j) := congrArg (fun D : ArcPin.ArcSet => deg D (T.name j)) T.image.symm
    _ ≤ deg C (T.name j) := deg_mono sub _

theorem thin (sub : E ⊆ C) (o : Oriented C) (d : Subcubic C) (ports : SquareChain.Attached C E a b)
    {z : ℕ} (here : z ∈ supp E) (low : deg C z≤2) : T.long=true ∧ z=T.name 4 := by
  let cap := Bounded.Cap.square T.back false T.long
  let frame := cap.frame T.name T.injective
  have sub' : ren T.name cap.arcs ⊆ C := T.image ▸ sub
  have open' : frame.Exposed C := by
    change SquareChain.Attached C (ren T.name cap.arcs) (T.name 2) (T.name 3)
    rwa [←T.image,T.first,T.second]
  obtain ⟨left,right⟩ := frame.hubs sub' o d
  obtain ⟨_,_,_,_,top,bot⟩ := frame.star_ports sub' o d open'
  have full : deg C (T.name 0)=3 ∧ deg C (T.name 1)=3 ∧ deg C (T.name 2)=3 ∧ deg C (T.name 3)=3 :=
    ⟨left.deg o,right.deg o,top.deg o,bot.deg o⟩
  obtain ⟨deg₀,deg₁,deg₂,deg₃⟩ := full
  rw [T.image,supp_ren] at here
  obtain ⟨j,hj,rfl⟩ := mem_image.1 here
  have cases' : ∀ k : Fin 5, k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 := by decide +kernel
  have last : j=4 := by
    rcases cases' j with rfl | rfl | rfl | rfl | last
    · omega
    · omega
    · omega
    · omega
    · exact last
  subst j
  refine ⟨?_,rfl⟩
  cases flag : T.long with
  | true => rfl
  | false =>
    rw [flag] at hj
    have off : ∀ s, (4 : Fin 5) ∉ supp (Bounded.Cap.square s false false).arcs := by decide +kernel
    exact False.elim (off T.back hj)

theorem exists_of_tight {G : ArcPin.ArcSet} {K X : Finset ℕ} {F : MoveFamily G K X}
    (end' : EndPiece E a b) (ports : SquareChain.Attached C E a b) (sub : E ⊆ C) (shore : C ⊆ F.graph)
    (o : Oriented G) (d : Subcubic C) (legal : Oriented F.graph) (girth : Girth5 G) (sep : NoSharedPentagon G)
    (keep : LegMove → Bool) (test : F.PinTest keep C E) (tight : (F.effectiveOn keep C E).card+(F.runOn E).card=3) :
    Nonempty (CapPlacement E a b) := by
  obtain ⟨cap,g,ig,eq,first,second⟩ := Bounded.cap_copy end'
  cases cap with
  | diamond =>
    have used : SquareChain.Attached C E (g 0) (g 1) := by
      change g 0=a at first
      change g 1=b at second
      rwa [first,second]
    exact False.elim (GammaPins.not_diamond g ig eq used sub shore o d legal girth sep keep test tight)
  | square s r l =>
    obtain ⟨f,inj,slide,two,three,_⟩ := Bounded.Cap.normalize s r l g ig
    exact ⟨s,l,f,inj,eq.trans slide.symm,two.trans first,three.trans second⟩

end CapPlacement
end Seven
