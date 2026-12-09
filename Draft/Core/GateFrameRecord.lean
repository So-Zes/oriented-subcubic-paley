module

public import Draft.Parts.Kernel.Rows
public import Draft.Core.GatePrintedModels
public import Draft.Core.GateStarPaintable

@[expose] public section

/-! # Checking the printed rules of a biclique frame before importing graph geometry -/

namespace Seven.GateSheet

def fromDigit (d : Nat) : GateMirror.Mode := if d=0 then .direct else if d=1 then .mark else .run

def unpack : List (Nat×Nat) → Nat → (Nat×Nat) → GateMirror.Mode
  | [], _, _ => .direct
  | x::xs, w, e => if x=e then fromDigit (w%3) else unpack xs (w/3) e

def stencil (m : GateBits.PrintModel) (w : Nat) : GateMirror.Stencil :=
  ⟨m.tips,m.arcs,unpack m.arcs w⟩

structure Triple where
  a : Nat
  b : Nat
  c : Nat

structure Face where
  shape : GateStar.Shape
  slots : Triple
  center : Nat

structure Frame where
  hubs : Triple
  first : Face
  second : Face
  last : Face

def arcRule (t p center hub : Nat) : GateMirror.Rule :=
  let x := if t < 3 then hub else center
  let y := if t < 3 then center else hub
  match t%3 with
  | 0 => .direct x y
  | 1 => .port .mark x y p
  | _ => .port .run x y p

def Face.rules (f : Face) (h : Triple) : List GateMirror.Rule :=
  [arcRule f.shape.a f.slots.a f.center h.a,arcRule f.shape.b f.slots.b f.center h.b,
    arcRule f.shape.c f.slots.c f.center h.c]

def Frame.rules (f : Frame) := f.first.rules f.hubs ++ f.second.rules f.hubs ++ f.last.rules f.hubs

def Frame.sites (f : Frame) := [f.hubs.a,f.hubs.b,f.hubs.c,f.first.center,f.second.center,f.last.center]

def turned : GateMirror.Rule → GateMirror.Rule
  | .direct a b => .direct b a
  | .port .tip a b j => .port .tip a b j
  | .port k a b j => .port k b a j

def orient (rev : Bool) (r : GateMirror.Rule) := if rev then turned r else r

structure Receipt where
  word : Nat
  rev : Bool
  frame : Frame

def Receipt.HasLabels (r : Receipt) := GateStar.AllLabels r.frame.first.shape r.frame.second.shape r.frame.last.shape

def Receipt.valid (entry : Receipt) (m : GateBits.PrintModel) : Bool :=
  decide entry.frame.sites.Nodup &&
    (stencil m entry.word).rules.all fun r => decide (orient entry.rev r ∈ entry.frame.rules)

def Covered (m : GateBits.PrintModel) (w : Nat) : Prop :=
  ∃ r : Receipt, r.word=w ∧ r.valid m=true ∧ r.HasLabels

theorem covered {m : GateBits.PrintModel} {entries : List Receipt}
    (ok : entries.all (fun r => r.valid m)=true) (labels : ∀ r ∈ entries, r.HasLabels) {w : Nat} (mem : w ∈ entries.map Receipt.word) : Covered m w := by
  obtain ⟨r,member,eq⟩ := List.mem_map.1 mem
  exact ⟨r,eq,List.all_eq_true.1 ok r member,labels r member⟩

end Seven.GateSheet
