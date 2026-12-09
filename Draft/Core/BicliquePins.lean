module

public import Draft.Core.BicliqueFrame
public import Draft.Core.BicliqueTable
public import Draft.Core.PinEffectiveness

@[expose] public section

/-!
# Effective arcs on the actual six vertices of a multiple-obstruction cluster

The nine physical directions determine a table row. At least seven
arcs have a colouring after deletion with different colours at their
ends. Either a run conversion or either orientation of a pin at a fresh
arm works on each of these arcs.
-/

namespace Seven.BicliqueFrame

open Finset BicliqueTable

variable {C : ArcPin.ArcSet} (B : BicliqueFrame C)

def name : Fin 6 → ℕ := ![B.z,B.r,B.t,B.w,B.a,B.b]

theorem name_inj : Function.Injective B.name := by
  have d := B.names
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at d
  intro i j
  fin_cases i <;> fin_cases j
  all_goals simp [name]
  all_goals grind

private def bits (x : Slot → Bool) : Mask :=
  ⟨(BitVec.ofBoolListLE (List.ofFn x)).toNat,by
    have h := (BitVec.ofBoolListLE (List.ofFn x)).isLt
    simpa using h⟩

private theorem sign_bits (x : Slot → Bool) (i : Slot) : sign (bits x) i = x i := by
  change (BitVec.ofBoolListLE (List.ofFn x)).toNat.testBit i.val = x i
  rw [BitVec.testBit_toNat,BitVec.getLsbD_ofBoolListLE,List.getD_eq_getElem _ _ (by simp)]
  exact List.getElem_ofFn _

def mask : Mask := bits fun e => dir C (B.name (row e)) (B.name (col e))

def physical (e : Slot) : ℕ × ℕ := (B.name (edge B.mask e).1,B.name (edge B.mask e).2)

private theorem slot_inj (m : Mask) : Function.Injective (edge m) := by
  let number (p : Fin 6 × Fin 6) := min p.1.val p.2.val * 3 + (max p.1.val p.2.val - 3)
  have decode (i : Slot) : number (edge m i) = i.val := by
    unfold edge
    split <;> fin_cases i <;> rfl
  intro i j eq
  exact Fin.ext ((decode i).symm.trans ((congrArg number eq).trans (decode j)))

theorem physical_inj : Function.Injective B.physical := by
  intro i j eq
  exact slot_inj B.mask (Prod.ext (B.name_inj (congrArg Prod.fst eq)) (B.name_inj (congrArg Prod.snd eq)))

theorem physical_mem (e : Slot) : B.physical e ∈ C := by
  have r : B.name (row e) ∈ ({B.z,B.r,B.t} : Finset ℕ) := by fin_cases e <;> simp [name,row]
  have c : B.name (col e) ∈ ({B.w,B.a,B.b} : Finset ℕ) := by fin_cases e <;> simp [name,col]
  have valid := sarc_dir (B.cross _ r _ c)
  have s : sign B.mask e = dir C (B.name (row e)) (B.name (col e)) := sign_bits _ _
  unfold physical edge
  rw [s]
  split <;> rename_i h
  · exact sarc_true.1 (h ▸ valid)
  · exact sarc_false.1 (Bool.eq_false_iff.2 h ▸ valid)

theorem decoded (d : Subcubic C) (support : B.sites = supp C) :
    ren B.name (model B.mask) = C := by
  apply eq_of_subset_of_card_le
  · intro k hk
    obtain ⟨e,he,rfl⟩ := mem_ren.1 hk
    obtain ⟨s,_,rfl⟩ := mem_image.1 he
    exact B.physical_mem s
  · have sites : B.sites = [B.z,B.r,B.t,B.w,B.a,B.b].toFinset := by
      ext x
      simp [BicliqueFrame.sites]
      tauto
    have six : (supp C).card = 6 := by rw [← support,sites,List.toFinset_card_of_nodup B.names]; rfl
    have size := subcubic_cut d (supp C)
    rw [inside_supp,cut_supp,card_empty,six] at size
    rw [card_ren B.name_inj.injOn,model,card_image_of_injective _ (slot_inj _),card_univ,Fintype.card_fin]
    omega

def usable : ArcPin.ArcSet := (univ.filter fun e : Slot => good B.mask e).image B.physical

theorem seven_usable : 7 ≤ B.usable.card := by
  rw [usable,card_image_of_injective _ B.physical_inj]
  exact count_good B.mask

theorem usable_effective (d : Subcubic C) (support : B.sites = supp C) (p : ArcPin)
    (he : p.old ∈ B.usable) (fresh : p.middle ∉ supp C) : p.Effective C := by
  obtain ⟨e,goodE,same⟩ := mem_image.1 he
  obtain ⟨f,hf,diff⟩ := puncture B.mask e (mem_filter.1 goodE).2
  let g := Function.extend B.name f (fun _ => 0)
  have atName (i) : g (B.name i) = f i := B.name_inj.extend_apply ..
  have used : p.old ∈ C := same ▸ B.physical_mem e
  have old : QMap (C.erase p.old) g := by
    intro k hk
    obtain ⟨ne,mem⟩ := mem_erase.1 hk
    rw [← B.decoded d support] at mem
    obtain ⟨i,old,rfl⟩ := mem_ren.1 mem
    have ine : i ≠ edge B.mask e := fun eq => ne (eq ▸ same)
    simpa only [atName] using hf i (mem_erase.2 ⟨ine,old⟩)
  have distinct : g p.left ≠ g p.right := by
    have l : B.name (edge B.mask e).1 = p.left := congrArg Prod.fst same
    have r : B.name (edge B.mask e).2 = p.right := congrArg Prod.snd same
    rwa [← l,← r,atName,atName]
  unfold ArcPin.Effective
  split
  · exact ⟨g,old⟩
  · obtain ⟨c,l,r⟩ := exists_between distinct p.fromLeft p.fromRight
    exact ArcPin.maps_of_contacts used fresh old l r

end Seven.BicliqueFrame
