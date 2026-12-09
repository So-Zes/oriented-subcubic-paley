module

public import Draft.Core.EndGateDiagrams

@[expose] public section

/-!
# Exhaustion of the signed tight width diagrams

There are six base-three digits, including the unused final digit of a
short closing arc. The three circuit lengths and the two possibilities
for effective marks and runs select the tight diagrams.
-/

namespace Seven.EndGate.Compute

def IsTight (long : Bool) (d : Width) : Prop :=
  let p := 2+(d 0).val+(d 1).val
  let q := 2+(d 2).val+(d 3).val
  let r := if long then 2+(d 4).val+(d 5).val else 1+(d 4).val
  let runs := (List.finRange 6).countP fun i => d i == 2
  let marks := (List.finRange 6).countP fun i => d i == 1 && (long || i.val < 4)
  (long=false → d 5=0) ∧ 5≤p+q ∧ 5≤p+r ∧ 5≤q+r ∧
    ¬ (p+q=5 ∧ p+r=5) ∧ ¬ (p+q=5 ∧ q+r=5) ∧ ¬ (p+r=5 ∧ q+r=5) ∧
    ((runs=0 ∧ marks=3) ∨ (runs=1 ∧ marks=1))

instance (long : Bool) (d : Width) : Decidable (IsTight long d) := by unfold IsTight; infer_instance

def code (w : Width) : Fin 729 := ⟨(w 0).val+3*(w 1).val+9*(w 2).val+27*(w 3).val+81*(w 4).val+243*(w 5).val,
  by have := (w 0).isLt; have := (w 1).isLt; have := (w 2).isLt; have := (w 3).isLt
     have := (w 4).isLt; have := (w 5).isLt; omega⟩

theorem unpack_code (w : Width) : unpack (code w).val=w := by
  funext i
  apply Fin.ext
  have h0 := (w 0).isLt
  have h1 := (w 1).isLt
  have h2 := (w 2).isLt
  have h3 := (w 3).isLt
  have h4 := (w 4).isLt
  have h5 := (w 5).isLt
  rcases i with ⟨i,hi⟩
  have indices : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 := by omega
  rcases indices with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [unpack,code] <;> omega

def locate (long back : Bool) (c : Fin 729) : Fin 112 :=
  ⟨(diagrams.findIdx (fun s => s.long==long && s.back==back && s.code==c.val))%112, Nat.mod_lt _ (by decide)⟩

set_option maxRecDepth 10000 in
theorem cover_codes : ∀ long back (c : Fin 729), IsTight long (unpack c.val) →
    diagram (locate long back c) = ⟨long,back,c.val⟩ := by decide +kernel

theorem covers (long back : Bool) (w : Width) (ok : IsTight long w) :
    ∃ i : Fin 112, (diagram i).long=long ∧ (diagram i).back=back ∧ unpack (diagram i).code=w := by
  have found := cover_codes long back (code w) (by rwa [unpack_code])
  exact ⟨locate long back (code w),congrArg Diagram.long found,congrArg Diagram.back found,
    (congrArg (fun s : Diagram => unpack s.code) found).trans (unpack_code w)⟩

end Seven.EndGate.Compute
