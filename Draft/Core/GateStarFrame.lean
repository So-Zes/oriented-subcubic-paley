module

public import Draft.Core.GateStarBoundary
public import Draft.Core.GateStarPaintable
public import Draft.Core.GateBoxes

@[expose] public section

/-! # Restoring the six named sites of an elementary biclique gate -/

namespace Seven.GateStar

open GateTable

structure Face where
  shape : Shape
  slots : Ports
  center : ℕ

def Face.rules (F : Face) (u : Ports) : List Rule :=
  [rule F.shape.a F.slots.first F.center u.first,rule F.shape.b F.slots.second F.center u.second,
   rule F.shape.c F.slots.last F.center u.last]

structure Frame where
  hubs : Ports
  first : Face
  second : Face
  last : Face

def Frame.vertex (F : Frame) : Fin 6 → ℕ :=
  ![F.hubs.first,F.hubs.second,F.hubs.last,F.first.center,F.second.center,F.last.center]

def Frame.rules (F : Frame) := F.first.rules F.hubs ++ F.second.rules F.hubs ++ F.last.rules F.hubs

def shifted (O : Outside) (z : Fin 7) : Outside :=
  ⟨O.toward,fun j => O.first j-z,fun j => O.last j-z⟩

theorem shift_fit {r : Rule} {f : ℕ → Fin 7} {O : Outside} {z : Fin 7} (fit : r.Fits f (shifted O z)) :
    r.Fits (fun i => f i+z) O := by
  have iso : Aut (fun x => x+z) := by simpa using (aut_affine 1 (Or.inl rfl) z)
  cases r with
  | direct x y => exact iso.paley fit
  | port k x y j =>
    cases k with
    | tip =>
      change incident (O.toward j) (f x+z) (O.first j)
      simpa [shifted] using iso.incident fit
    | mark =>
      obtain ⟨a,one,two,three⟩ := fit
      exact ⟨a+z,iso.paley one,iso.paley two,by simpa [shifted] using iso.incident three⟩
    | run =>
      obtain ⟨a,b,one,two,three,four,five⟩ := fit
      exact ⟨a+z,b+z,iso.paley one,iso.paley two,iso.paley three,by simpa [shifted] using iso.paley four,
        by simpa [shifted] using iso.paley five⟩

private theorem Face.restore {F : Face} {u : Ports} {O : Outside} {f : ℕ → Fin 7} {normal : Bool} {h i : ℕ}
    (zero : normal=true → O.first (F.shape.anchor F.slots)=0)
    (center : (f F.center).val=i)
    (one : (f u.first).val=fetch [7,7,7] h 0) (two : (f u.second).val=fetch [7,7,7] h 1)
    (three : (f u.last).val=fetch [7,7,7] h 2)
    (localRule : F.shape.Local normal (F.shape.index normal O F.slots) h i) :
    ∀ r ∈ F.rules u, r.Fits f O := by
  obtain ⟨a,b,c⟩ := localRule
  rw [F.shape.index_digit normal O F.slots 0 (by decide)] at a
  rw [F.shape.index_digit normal O F.slots 1 (by decide)] at b
  rw [F.shape.index_digit normal O F.slots 2 (by decide)] at c
  intro r hr
  rcases (by simpa only [Face.rules,List.mem_cons,List.not_mem_nil,or_false] using hr :
      r=rule F.shape.a F.slots.first F.center u.first ∨ r=rule F.shape.b F.slots.second F.center u.second ∨
      r=rule F.shape.c F.slots.last F.center u.last) with rfl | rfl | rfl
  · apply rule_fit _ _ _ _ normal O f
    · intro n live
      simpa [Shape.anchor,live] using zero n
    · rw [center,one]; exact a
  · apply rule_fit _ _ _ _ (normal && (F.shape.a%3==0)) O f
    · intro n live
      obtain ⟨first,ra⟩ := Bool.and_eq_true_iff.1 n
      have da := beq_iff_eq.1 ra
      simpa [Shape.anchor,da,live] using zero first
    · rw [center,two]; exact b
  · apply rule_fit _ _ _ _ (normal && (F.shape.a%3==0) && (F.shape.b%3==0)) O f
    · intro n _
      obtain ⟨ab,rb⟩ := Bool.and_eq_true_iff.1 n
      obtain ⟨first,ra⟩ := Bool.and_eq_true_iff.1 ab
      have da := beq_iff_eq.1 ra
      have db := beq_iff_eq.1 rb
      simpa [Shape.anchor,da,db] using zero first
    · rw [center,three]; exact c

/-- The finite hub check colours the original numbered rules, independently
of the names and signs of their port slots. -/
theorem Frame.of_labels {F : Frame} {rs : List Rule} (ks : List Kind)
    (labelsFor : AllLabels F.first.shape F.second.shape F.last.shape) (distinct : Function.Injective F.vertex)
    (listed : ∀ r ∈ rs, r ∈ F.rules) : Covers ks rs [] := by
  classical
  intro O _ _
  let z := O.first (F.first.shape.anchor F.first.slots)
  let E := shifted O z
  obtain ⟨h,hh,⟨i,hi,ai⟩,⟨j,hj,bj⟩,k,hk,ck⟩ := labelsFor
    (F.first.shape.index_lt true E F.first.slots) (F.second.shape.index_lt false E F.second.slots)
    (F.last.shape.index_lt false E F.last.slots)
  have hhub : h < Slice.size [7,7,7] := hh
  let colors : Fin 6 → Fin 7 :=
    ![⟨_,fetch_ok hhub 0 (by decide)⟩,⟨_,fetch_ok hhub 1 (by decide)⟩,⟨_,fetch_ok hhub 2 (by decide)⟩,
      ⟨i,hi⟩,⟨j,hj⟩,⟨k,hk⟩]
  let f := Function.extend F.vertex colors (fun _ => 0)
  have pick (n : Fin 6) : f (F.vertex n)=colors n := distinct.extend_apply ..
  have one := congrArg Fin.val (pick 0)
  have two := congrArg Fin.val (pick 1)
  have three := congrArg Fin.val (pick 2)
  have first := Face.restore (F:=F.first) (u:=F.hubs) (f:=f) (by intro _; simp [E,shifted,z])
    (congrArg Fin.val (pick 3)) one two three ai
  have second := Face.restore (F:=F.second) (u:=F.hubs) (f:=f) (by simp)
    (congrArg Fin.val (pick 4)) one two three bj
  have last := Face.restore (F:=F.last) (u:=F.hubs) (f:=f) (by simp)
    (congrArg Fin.val (pick 5)) one two three ck
  refine ⟨fun v => f v+z,fun r hr => shift_fit ?_⟩
  have found := listed r hr
  simp only [Frame.rules,List.mem_append] at found
  rcases found with (fa | fb) | fc
  · exact first r fa
  · exact second r fb
  · exact last r fc

theorem Frame.covers {F : Frame} {fuel : ℕ} {rs : List Rule} (ks : List Kind)
    (done : verify F.first.shape F.second.shape F.last.shape fuel=true) (distinct : Function.Injective F.vertex)
    (listed : ∀ r ∈ rs, r ∈ F.rules) : Covers ks rs [] :=
  F.of_labels ks (six_labels done) distinct listed

end Seven.GateStar
