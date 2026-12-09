module

public import Std

@[expose] public section

/-! Normalized Paley boundary menus for the bounded exteriors. -/

namespace Seven.Bounded

def menus : Array (List Nat × Bool) := #[
  ([12,86], false),
  ([10,69,73], false),
  ([66,190], false),
  ([66,180], true),
  ([12,13,83], false),
  ([8,9,58,175], false),
  ([9,80,161], false),
  ([10,22], false),
  ([10,60,167], false),
  ([8,58,59,165], false),
  ([66,80,158], false),
  ([10,69], true),
  ([8,65], true),
  ([12,62,176], false),
  ([66,69], true),
  ([9,59,80], false),
  ([9,66,154], false),
  ([12,61,158], false),
  ([67,188], false),
  ([26,94,95], false),
  ([13,68,158], false)]

abbrev Menu := Fin 21
def Menu.data (i : Menu) := menus[i.val]?.getD ([],false)

def point (j : Nat) (i : Fin 4) : Fin 7 :=
  match i.val with
  | 0 => 0
  | 1 => Fin.ofNat 7 (j/49)
  | 2 => Fin.ofNat 7 (j/7)
  | _ => Fin.ofNat 7 j

end Seven.Bounded
