module

public import Draft.Core.GateStarPalette
public import Draft.Core.GateMaskBlocks

@[expose] public section

/-! # Checking biclique exteriors at one representative of the palette orbit

The specified coordinate belongs to either of the first two stars. Any
value at that coordinate can be scaled to a digit with last colour 0, 1
or 3. A rectangular cover just on those digits therefore colours the three
stars in every boundary assignment.
-/

namespace Seven.GateStar.Palette

open GateTable Masks

def coordinate (s : Shape) (normal : Bool) (j : Fin 3) : Nat :=
  Slice.dig (s.bases normal) j.val representatives

def area (a b : Shape) (right : Bool) (j : Fin 3) : Nat :=
  let m := Slice.size (a.bases true)
  let n := Slice.size (b.bases false)
  if right then Joint.grid m n (Joint.mask m) (coordinate b false j)
  else Joint.grid m n (coordinate a true j) (Joint.mask n)

private theorem coordinate_hit {s : Shape} (hs : signed s) {n : Bool} {w : Nat}
    (hw : w < Slice.size (s.bases n)) (j : Fin 3) :
    let k := choose (fetch (s.bases n) w j)
    (coordinate s n j).testBit (word s n k w) = true := by
  dsimp only
  let k := choose (fetch (s.bases n) w j)
  have inside := word_lt hs hw k
  have e := Slice.dig_bit representatives (fetch_ok inside) j.isLt
  rw [encode_fetch inside] at e
  exact e.trans (canonical hs hw j)

private theorem full {x m : Nat} (hx : x < m) : (Joint.mask m).testBit x = true := by
  rw [Joint.mask, Nat.testBit_two_pow_sub_one]
  exact decide_eq_true hx

def multiplier (a b : Shape) (right : Bool) (j : Fin 3) (x y : Nat) : Fin 3 :=
  if right then choose (fetch (b.bases false) y j) else choose (fetch (a.bases true) x j)

private theorem in_area {a b : Shape} (ha : signed a) (hb : signed b) {x y : Nat}
    (hx : x < Slice.size (a.bases true)) (hy : y < Slice.size (b.bases false)) (right : Bool) (j : Fin 3) :
    let k := multiplier a b right j x y
    (area a b right j).testBit (word a true k x * Slice.size (b.bases false) + word b false k y) = true := by
  dsimp only
  cases right with
  | false =>
    let k := choose (fetch (a.bases true) x j)
    change (Joint.grid _ _ (coordinate a true j) (Joint.mask _)).testBit
      (word a true k x * _ + word b false k y) = true
    rw [Joint.grid_bit _ _ (word_lt ha hx k) (word_lt hb hy k)]
    exact Bool.and_eq_true_iff.2 ⟨coordinate_hit ha hx j, full (word_lt hb hy k)⟩
  | true =>
    let k := choose (fetch (b.bases false) y j)
    change (Joint.grid _ _ (Joint.mask _) (coordinate b false j)).testBit
      (word a true k x * _ + word b false k y) = true
    rw [Joint.grid_bit _ _ (word_lt ha hx k) (word_lt hb hy k)]
    exact Bool.and_eq_true_iff.2 ⟨full (word_lt ha hx k), coordinate_hit hb hy j⟩

/-- A rectangle proof covering the specified palette representatives suffices for
every exterior assignment to all three signed stars of the physical biclique. -/
theorem labels {a b c : Shape} (sa : signed a) (sb : signed b) (sc : signed c)
    {pa pb pc : Projection} {ta tb tc : HubTable}
    (left : pa.Matches a true) (mid : pb.Matches b false) (right : pc.Matches c false)
    (va : ta.Span pa 0 343) (vb : tb.Span pb 0 343) (vc : tc.Span pc 0 343)
    (side : Bool) (j : Fin 3) {w : Nat} (enough : area a b side j &&& w = area a b side j)
    (checked : Cover ⟨Slice.size (a.bases true),Slice.size (b.bases false),Slice.size (c.bases false)⟩
      (Tables.stored ta tb tc) w) : AllLabels a b c := by
  intro x y z hx hy hz
  let k := multiplier a b side j x y
  let X := word a true k x
  let Y := word b false k y
  let Z := word c false k z
  have xok : X < _ := word_lt sa hx k
  have yok : Y < _ := word_lt sb hy k
  have zok : Z < _ := word_lt sc hz k
  let index := X * Slice.size (b.bases false) + Y
  have admitted : (area a b side j).testBit index = true := in_area sa sb hx hy side j
  have bit := congrArg (fun mask : Nat => mask.testBit index) enough
  change (area a b side j &&& w).testBit index = (area a b side j).testBit index at bit
  rw [Nat.testBit_and, admitted, Bool.true_and] at bit
  obtain ⟨h,hh,first,second,last⟩ := checked.read xok yok zok bit
  change (ta.entry h).testBit X = true at first
  change (tb.entry h).testBit Y = true at second
  change (tc.entry h).testBit Z = true at last
  rw [va h (Nat.zero_le _) hh] at first
  rw [vb h (Nat.zero_le _) hh] at second
  rw [vc h (Nat.zero_le _) hh] at last
  obtain ⟨i,hi,fi⟩ := pa.read left hh xok first
  obtain ⟨p,hp,fp⟩ := pb.read mid hh yok second
  obtain ⟨q,hq,fq⟩ := pc.read right hh zok last
  exact ⟨hub k h,hub_lt hh k,
    ⟨unscale k i,colour_lt k i,pull sa hx hh hi k fi⟩,
    ⟨unscale k p,colour_lt k p,pull sb hy hh hp k fp⟩,
    unscale k q,colour_lt k q,pull sc hz hh hq k fq⟩

end Seven.GateStar.Palette
