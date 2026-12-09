module

public import Draft.Core.EndGateRead

@[expose] public section

/-!
# Joining two tight ends

An index returned by the intersection identifies both free colours and,
for a necklace, the colour at the second tip. The witnesses for the
projected relation give the labels at the first end and the two arcs
between them. The unprojected relation colours the second end.
-/

namespace Seven.EndGate
open Compute

theorem two_of_rows (rows : Rows)
    (k k' : Kind) (back back' dir s s' : Bool) (e e' : Fin 6 → Elem) (w w' : Label)
    (h : Tight k (fun i => (e i).cost)) (h' : Tight k' (fun i => (e' i).cost)) :
    ∃ a b a' b', PairRel k back e s w a b ∧ PairRel k' back' e' s' w' a' b' ∧
      incident dir a a' ∧ incident dir b' b := by
  let r (i : Fin 6) := (e' i).cost
  let l (i : Fin 6) := (e i).cost
  have rawOn := Slice.ones_bit (digits_ok (w:=r) (e:=e') (fun _ => rfl) (Mode.extra_lt .plain k' s' w'))
  have joinedOn := Slice.ones_bit (digits_ok (w:=l) (e:=e) (fun _ => rfl) (Mode.extra_lt .plain k s w))
  have raw := Diagonal.raw_of_check (c:=Diagonal.planes (k' == .beta) back' none r) rawOn (pair_read rows k' back' e' h' none)
  have joined := Diagonal.crossed_of_check (c:=Diagonal.planes (k == .beta) back (some dir) l) joinedOn (pair_read rows k back e h (some dir))
  obtain ⟨d,t,rawHit,joinedHit⟩ := Diagonal.meet raw joined
  obtain ⟨u,v,zr,right,ru,rv,tr⟩ := columns_sound (mode:=.plain) (k:=k') (w:=r) (e:=e')
    (fun _ => rfl) (fun _ => rfl) back' none s' w' 0 (t+d) t rawHit
  obtain ⟨a,b,z,left,pa,pb,tl⟩ := columns_sound (mode:=.plain) (k:=k) (w:=l) (e:=e)
    (fun _ => rfl) (fun _ => rfl) back (some dir) s w 0 (t+d) t joinedHit
  change u=t+d at ru
  change v=t at rv
  subst u
  subst v
  exact ⟨a,b,_,_,⟨z,left,tl⟩,⟨zr,right,tr⟩,pa,incident_not.1 pb⟩

private theorem three_of_rows (rows : Rows)
    (back back' dir forward mark s : Bool) (w : Label) (e e' : Fin 6 → Elem)
    (h : Tight .beta (fun i => (e i).cost)) (h' : Tight .beta (fun i => (e' i).cost)) :
    ∃ a b z a' b' z', End .beta back e a b z ∧ End .beta back' e' a' b' z' ∧
      incident dir a a' ∧ incident dir b' b ∧ (if mark then Elem.mark s w else .direct).Side forward z z' := by
  let r (i : Fin 6) := (e' i).cost
  let l (i : Fin 6) := (e i).cost
  let mode := Mode.sew mark forward
  have rawOn := Slice.ones_bit (digits_ok (w:=r) (e:=e') (fun _ => rfl) (Mode.extra_lt .triple .beta false 0))
  have joinedOn := Slice.ones_bit (digits_ok (w:=l) (e:=e) (fun _ => rfl) (Mode.extra_lt mode .beta s w))
  have raw := Profile.raw_of_check (c:=Profile.planes .triple back' none r) rawOn (triple_read rows back' e' h')
  have joined := Profile.crossed_of_check (c:=Profile.planes mode back (some dir) l) joinedOn (sew_read rows back e h mark forward dir)
  obtain ⟨t,i,rawHit,joinedHit⟩ := Profile.meet raw joined
  obtain ⟨u,v,zr,right,ru,rv,tr⟩ := columns_sound (mode:=.triple) (k:=.beta) (w:=r) (e:=e')
    (fun h => by contradiction) (fun _ => rfl) back' none false 0 t (coord (i.val/7)) (coord i.val) rawHit
  obtain ⟨a,b,z,left,pa,pb,tl⟩ := columns_sound (mode:=mode) (k:=.beta) (w:=l) (e:=e)
    (fun h => by contradiction) (fun _ => rfl) back (some dir) s w t (coord (i.val/7)) (coord i.val) joinedHit
  change u=coord (i.val/7) at ru
  change v=coord i.val at rv
  change zr=t at tr
  subst u
  subst v
  subst zr
  exact ⟨a,b,z,_,_,_,left,right,pa,incident_not.1 pb,tl⟩

theorem necklace_of_rows (rows : Rows)
    (back back' dir forward : Bool) (e e' : Fin 6 → Elem) (seam : Elem) (short : seam.cost≠2)
    (h : Tight .beta (fun i => (e i).cost)) (h' : Tight .beta (fun i => (e' i).cost)) :
    ∃ a b z a' b' z', End .beta back e a b z ∧ End .beta back' e' a' b' z' ∧
      incident dir a a' ∧ incident dir b' b ∧ seam.Side forward z z' := by
  cases seam with
  | direct => exact three_of_rows rows back back' dir forward false false 0 e e' h h'
  | mark s w => exact three_of_rows rows back back' dir forward true s w e e' h h'
  | run u v => exact False.elim (short rfl)

end Seven.EndGate
