module

public import Draft.Core.CapSignature

@[expose] public section

/-! # Restoring the physical end from a numbered end row

The table chooses two hub colours. The prescribed colours of the free
pair and the beta tip fill the other active names. Every physical
replacement sees its original site labels, including repeated labels.
-/

namespace Seven.Bounded.Cap

open Finset EndGate

variable {G : ArcPin.ArcSet} {K X : Finset ℕ} (F : MoveFamily G K X)

theorem end_values {back long : Bool} {e : Fin 6 → Elem} {a b z : Label}
    (row : End (kind long) back e a b z) :
    ∃ c : Fin 5 → Label, c 2=a ∧ c 3=b ∧ c 4=z ∧ ∀ i, activeIndex long i →
      (e i).Fits (c (index back long i).1) (c (index back long i).2) := by
  obtain ⟨x,y,p0,p1,p2,p3,close⟩ := row
  refine ⟨![x,y,a,b,z],rfl,rfl,rfl,?_⟩
  intro i active
  fin_cases i <;> cases back <;> cases long
  all_goals simp [index,rawIndex,EndGate.kind,Elem.Side,Closing,activeIndex] at p0 p1 p2 p3 close active ⊢
  all_goals tauto

theorem restore {back long : Bool} {g : Fin 5 → ℕ} (inj : Function.Injective g) (f : ℕ → Label)
    {a b z : Label} (row : End (kind long) back (signature F f back long g) a b z)
    (sites : ∀ m ∈ F.moves, m.firstSite ∉ supp (ren g (.square back false long : Cap).arcs) ∧
      m.lastSite ∉ supp (ren g (.square back false long : Cap).arcs)) :
    let E := ren g (.square back false long : Cap).arcs
    ∃ h : ℕ → Label, h (g 2)=a ∧ h (g 3)=b ∧ (long=true → h (g 4)=z) ∧
      (∀ v ∉ supp E, h v=f v) ∧ ∀ e ∈ E, (F.piece e).Fits h := by
  let T := (Cap.square back false long).arcs
  let E := ren g T
  obtain ⟨vals,first,last,tip,colours⟩ := end_values row
  let h (v : ℕ) := if v ∈ supp E then Function.extend g vals f v else f v
  have fixed {i : Fin 5} (inT : i ∈ supp T) : h (g i)=vals i := by
    have active : g i ∈ supp E := by rw [show E=ren g T from rfl,supp_ren]; exact mem_image_of_mem _ inT
    exact (ite_eq_left active).trans (inj.extend_apply ..)
  have old (v : ℕ) (outside : v ∉ supp E) : h v=f v := ite_eq_right outside
  have ends := (Cap.square back false long).terminals
  have keep (m : LegMove) (hm : m ∈ F.moves) : h m.firstSite=f m.firstSite ∧ h m.lastSite=f m.lastSite :=
    ⟨old _ (sites m hm).1,old _ (sites m hm).2⟩
  refine ⟨h,(fixed ends.1).trans first,(fixed ends.2).trans last,?_,old,?_⟩
  · intro yes
    cases long with
    | false => contradiction
    | true => exact (fixed (by cases back <;> decide +kernel)).trans tip
  · intro e he
    obtain ⟨i,active,eq⟩ := covers he
    have fit := colours i active
    have arc : index back long i ∈ T := index_mem active
    rw [signature,ite_eq_left active] at fit
    apply (F.fits_piece keep e).1
    rw [←eq]
    exact (by simpa only [Prod.map_fst,Prod.map_snd,fixed (fst_mem_supp arc),fixed (snd_mem_supp arc)] using fit)

end Seven.Bounded.Cap

namespace Seven.LegCut

open Finset

variable {G : ArcPin.ArcSet} {K : Finset ℕ} {u w : ℕ} {mid : List ℕ} {br : Option (ℕ × ℕ)}
    {legs : TreeLegs G K u w mid br} {girth : Girth5 G} {sel : (legs.runIndex girth).Selection}

theorem cap_contacts {C : ArcPin.ArcSet} (T : MoveCatalog G K (sites sel) (arms sel)) (sub : C ⊆ T.family.graph)
    (m : LegMove) (hm : m ∈ T.family.moves) : m.firstSite ∉ supp C ∧ m.lastSite ∉ supp C := by
  have free {v : ℕ} (vS : v ∈ sites sel) : v ∉ supp C :=
    fun hit => (mem_sdiff.1 (T.family.support (supp_mono sub hit))).2 (mem_union_left _ vS)
  exact ⟨free (T.names m hm).2.1,free (T.names m hm).2.2⟩

end Seven.LegCut
