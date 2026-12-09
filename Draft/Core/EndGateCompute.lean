module

public import Draft.Parts.Kernel.Slice
public import Draft.Core.SlicedCounts

@[expose] public section

/-!
# Bit-sliced computation for the two ends of a chain

Each bit fixes all of the exterior colours, mark directions and the
optional tip or seam. This computation only uses the bit-slice library.
Its interpretation for actual Paley colours is proved separately.
-/

namespace Seven.EndGate

inductive Mode where
  | plain
  | triple
  | sew (mark forward : Bool)
  deriving DecidableEq

namespace Compute

abbrev C := Fin 7
abbrev Width := Fin 6 → Fin 3
abbrev EdgeLib := Fin 6 → C → C → ℕ

def arity (w : Fin 3) : ℕ := #[1,14,49][w.val]!

def markCode (s : Bool) (v : C) := 7*s.toNat+v.val

def rad (w : Width) (last : ℕ) : List ℕ :=
  [arity (w 0),arity (w 1),arity (w 2),arity (w 3),arity (w 4),arity (w 5),last]
def primitive (w : Fin 3) (x y : C) : ℕ :=
  let data : Array (Array ℕ) := #[
    #[0,1,1,0,1,0,0,0,0,1,1,0,1,0,0,0,0,1,1,0,1,1,0,0,0,1,1,0,0,1,0,0,0,1,1,1,0,1,0,0,0,1,1,1,0,1,0,0,0],
    #[0,15070,7670,8858,10174,1460,6342,12557,0,13757,15213,1460,4092,2920,5713,8858,0,11258,14043,2920,8057,15987,11299,1460,0,6133,11703,5713,11299,15591,6342,2920,0,12139,7150,14173,6342,14799,12557,5713,0,7895,15663,11963,12557,13215,8858,11299,0],
    #[558515128606464,519896912691262,274816313605982,274809188327220,231928433189750,519001411167046,3236993400858,270084046068224,553534709760125,233022863457901,547147965488892,545357987525756,268297474111208,3774471161581,403349023665536,461621476065402,404481483226619,544108202323432,458290450316537,21998370041,4224961669370,518674325240448,241906626707511,518591701072593,527418496252855,243095391037687,228730609662417,1233536219520,311421317005312,491786251976811,3601560778606,470600373686763,474130264356719,307891135903726,3842871251432,420825089026176,347913723052045,359440895192031,359049872240256,2405365296087,347471376510935,2739532197517,138370289159424,207781687246911,115422682680607,260390714597283,155958977151011,57187249149824,2181699721119]]
  (data[w.val]!.getD (7*x.val+y.val) 0)

def edgeCol (w : Width) (last : ℕ) (i : Fin 6) (x y : C) : ℕ :=
  Slice.dig (rad w last) i.val (primitive (w i) x y)

def near (s : Bool) (x : C) : ℕ := if s then #[22,44,88,49,98,69,11][x.val]! else #[104,81,35,70,13,26,52][x.val]!

def tipCol (w : Width) (z : C) : ℕ := Slice.dig (rad w 14) 6 (near false z ||| (near true z <<< 7))

def seamCol (w : Width) (x y : C) : ℕ := Slice.dig (rad w 14) 6 (primitive 1 x y)

def any7 (f : C → ℕ) : ℕ := f 0 ||| (f 1 ||| (f 2 ||| (f 3 ||| (f 4 ||| (f 5 ||| f 6)))))

def guarded (flag : Bool) (v : ℕ) := if flag then v else 0

def tab3 {n m l : ℕ} (f : Fin n → Fin m → Fin l → ℕ) : Fin n → Fin m → Fin l → ℕ :=
  let data := Vector.ofFn fun i => Vector.ofFn fun j => Vector.ofFn (f i j)
  fun i j k => data[i.val][j.val][k.val]

def project (passing : Option Bool) (u : C) (f : C → ℕ) : ℕ :=
  match passing with
  | none => f u
  | some s => any7 fun a => guarded ((near s a).testBit u.val) (f a)

def side (col : EdgeLib) (i : Fin 6) (s : Bool) (x y : C) :=
  if s then col i x y else col i y x

def leg (col : EdgeLib) (i j : Fin 6) (back : Bool) (passing : Option Bool) :=
  tab3 fun x y u => project passing u fun a => side col i (!back) x a &&& side col j back a y

def last (m : Mode) (long : Bool) : ℕ :=
  match m with
  | .plain => if long then 14 else 1
  | .triple => 1
  | .sew mark _ => if mark then 14 else 1

def lastLeg (mode : Mode) (long : Bool) (w : Width) (col : EdgeLib) (x y t : C) : ℕ :=
  if long then
    let ax (z : C) := col 4 x z &&& col 5 z y
    match mode with
    | .plain => any7 fun z => ax z &&& tipCol w z
    | .triple => ax t
    | .sew true forward => any7 fun z => ax z &&& (if forward then seamCol w z t else seamCol w t z)
    | .sew false forward => any7 fun z => guarded ((near forward z).testBit t.val) (ax z)
  else col 4 x y

def reversePass (p : Option Bool) := p.map Bool.not

def columns (mode : Mode) (long back : Bool) (passing : Option Bool) (w : Width) : C → C → C → ℕ :=
  let col := tab3 (edgeCol w (last mode long))
  let left := leg col 0 1 back passing
  let right := leg col 2 3 back (reversePass passing)
  let closing := tab3 (lastLeg mode long w col)
  fun z a b => any7 fun x => any7 fun y => left x y a &&& (right x y b &&& closing x y z)

def dim : Mode → ℕ
  | .plain => 49
  | _ => 343

def coord (x : ℕ) : C := ⟨x%7,Nat.mod_lt _ (by decide)⟩

def output (mode : Mode) (long back : Bool) (pass : Option Bool) (w : Width) : Fin (dim mode) → ℕ :=
  let c := columns mode long back pass w
  fun i => c (coord (i.val/49)) (coord (i.val/7)) (coord i.val)

def rowCheck (mode : Mode) (long back : Bool) (pass : Option Bool) (w : Width) (min : ℕ) (bank : List ℕ) :=
  SlicedCounts.quality (Slice.ones (rad w (last mode long))) min bank
    ((List.finRange (dim mode)).map fun i => (i.val,output mode long back pass w i))

end Compute
end Seven.EndGate
