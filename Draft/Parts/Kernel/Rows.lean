module

public import Draft.Parts.Kernel.Slice

@[expose] public section

/-!
# Numbered gate rows: the computational definitions

A verbatim copy of the definitions that the numbered gate rows of the other workspace compute with (the masks of
tips, marks and runs, the rules of a stencil, the columns, rows and the coverage of a list of words, the reading of
signs and ports), so that the gate tables can be checked here.  Only definitions; the meaning of a row is proved
there, and a table is used there through one bridge lemma per definition (expected by `rfl`).

Source: the working tree of the other workspace at its commit 714072c (2026-12-06; the files were not yet
committed there), files `Draft/Core/GateDigits.lean` (`Kind`, `tips`, `marks`, `runs`, `fetch`),
`GateMaskColumns.lean` (`signed`, `paired`, `atZero`), `NumberedGate.lean` (`Kind.mask`, `Kind.atPort`, `Rule`,
`Rule.column`, `colour`, `row`, `coverage`, `exceptions`), `GateReading.lean` (`Kind.base`, `radices`),
`GateSkeleton.lean` (`Mode`), `GateStencil.lean` (`Source`, `Stencil` and its `ports` … `rules`),
`GateRequestIndex.lean` (`readSign`, `Port`, `Port.slot`, `Port.read`, `signatureFits`, `shortCheck`).
There the namespace is `Seven.GateTable`; `ℕ` there is `Nat` here.  `planCheck` at the end is not copied.
-/
namespace Seven.GateMirror

local notation "ℕ" => Nat

def signed (s : Bool) (w : Fin 7) : ℕ := w.val + 7 * s.toNat

def paired (u v : Fin 7) : ℕ := 7 * u.val + v.val

def tips : Array Nat := #[
  2920, 5713, 11299, 6342, 12557, 8858, 1460]

def marks : Array Nat := #[
  0, 15070, 7670, 8858, 10174, 1460, 6342,
  12557, 0, 13757, 15213, 1460, 4092, 2920,
  5713, 8858, 0, 11258, 14043, 2920, 8057,
  15987, 11299, 1460, 0, 6133, 11703, 5713,
  11299, 15591, 6342, 2920, 0, 12139, 7150,
  14173, 6342, 14799, 12557, 5713, 0, 7895,
  15663, 11963, 12557, 13215, 8858, 11299, 0]

def runs : Array Nat := #[
  558515128606464, 519896912691262, 274816313605982, 274809188327220, 231928433189750, 519001411167046, 3236993400858,
  270084046068224, 553534709760125, 233022863457901, 547147965488892, 545357987525756, 268297474111208, 3774471161581,
  403349023665536, 461621476065402, 404481483226619, 544108202323432, 458290450316537, 21998370041, 4224961669370,
  518674325240448, 241906626707511, 518591701072593, 527418496252855, 243095391037687, 228730609662417, 1233536219520,
  311421317005312, 491786251976811, 3601560778606, 470600373686763, 474130264356719, 307891135903726, 3842871251432,
  420825089026176, 347913723052045, 359440895192031, 359049872240256, 2405365296087, 347471376510935, 2739532197517,
  138370289159424, 207781687246911, 115422682680607, 260390714597283, 155958977151011, 57187249149824, 2181699721119]

def atZero (pairedPort : Bool) (M : ℕ) : ℕ :=
  if pairedPort then M &&& 127 else (M &&& 1) ||| ((M >>> 6) &&& 2)

inductive Kind where
  | tip | mark | run
deriving DecidableEq

def Kind.mask : Kind → Fin 7 → Fin 7 → ℕ
  | .tip, x, _ => tips[x.val]!
  | .mark, x, y => marks[paired x y]!
  | .run, x, y => runs[paired x y]!

def Kind.atPort (j : ℕ) (k : Kind) (x y : Fin 7) : ℕ :=
  if j=0 then atZero (decide (k=.run)) (k.mask x y) else k.mask x y

inductive Rule where
  | direct (x y : ℕ)
  | port (kind : Kind) (x y j : ℕ)
deriving DecidableEq

def Rule.column (rad : List ℕ) (c : ℕ → Fin 7) : Rule → ℕ
  | .direct x y => if Slice.arcN (c x).val (c y).val = 0 then 0 else Slice.ones rad
  | .port k x y j => Slice.dig rad j (k.atPort j (c x) (c y))

def colour (word v : ℕ) : Fin 7 := Fin.ofNat 7 ((word >>> (3*v)) &&& 7)

def row (rad : List ℕ) (word : ℕ) : List Rule → ℕ
  | [] => Slice.ones rad
  | e :: es => e.column rad (colour word) &&& row rad word es

def coverage (rad : List ℕ) (rs : List Rule) : List ℕ → ℕ
  | [] => 0
  | w :: ws => row rad w rs ||| coverage rad rs ws

def exceptions : List ℕ → ℕ
  | [] => 0
  | i :: rest => 2^i ||| exceptions rest

def Kind.base (j : ℕ) (k : Kind) : ℕ :=
  if j=0 then (if k=.run then 7 else 2) else (if k=.run then 49 else 14)

def radices (ks : List Kind) : List ℕ :=
  List.ofFn fun j : Fin ks.length => ks[j.val].base j.val

inductive Mode where
  | direct | mark | run
deriving DecidableEq

inductive Source where
  | tip (z : ℕ)
  | moved (e : ℕ × ℕ)
deriving DecidableEq

structure Stencil where
  tips : List ℕ
  edges : List (ℕ × ℕ)
  state : ℕ × ℕ → Mode

def fetch : List Nat → Nat → Nat → Nat
  | [], _, _ => 0
  | _ :: bs, i, 0 => i / Slice.size bs
  | _ :: bs, i, j+1 => fetch bs (i % Slice.size bs) j

def readSign (j digit : ℕ) : Bool := if j=0 then digit==1 else decide (7≤digit)

inductive Port where
  | first (j : ℕ)
  | last (j : ℕ)
deriving DecidableEq

def Port.slot : Port → ℕ
  | .first j | .last j => j

def Port.read (ks : List Kind) (i : ℕ) : Port → ℕ
  | .first j => if j=0 then 0 else
      let d := fetch (radices ks) i j
      if ks[j]? = some .run then d/7 else d%7
  | .last j => fetch (radices ks) i j % 7

def signatureFits (ks : List Kind) (signs i : ℕ) : Bool :=
  (List.range ks.length).all fun j => ks[j]? == some .run ||
    (readSign j (fetch (radices ks) i j) == signs.testBit j)

def shortCheck (ks : List Kind) (bad : List ℕ) (signs : ℕ) (a b : Port) : Bool :=
  bad.all fun i => !signatureFits ks signs i ||
    !Slice.arcT.testBit (7 * a.read ks i + b.read ks i)

namespace Stencil

def ports (P : Stencil) : List Source :=
  P.tips.map Source.tip ++ (P.edges.filter fun e => P.state e != .direct).map Source.moved

def addr (P : Stencil) (p : Source) := P.ports.idxOf p

def kind (P : Stencil) : Source → Kind
  | .tip _ => .tip
  | .moved e => if P.state e = .run then .run else .mark

def kinds (P : Stencil) := P.ports.map P.kind

def tipRule (P : Stencil) (z : ℕ) : Rule := .port .tip z z (P.addr (.tip z))

def edgeRule (P : Stencil) (e : ℕ × ℕ) : Rule :=
  match P.state e with
  | .direct => .direct e.1 e.2
  | .mark => .port .mark e.1 e.2 (P.addr (.moved e))
  | .run => .port .run e.1 e.2 (P.addr (.moved e))

def rules (P : Stencil) := P.tips.map P.tipRule ++ P.edges.map P.edgeRule

end Stencil

/-- the strategy of a table for each sign pattern of the ports (not part of the copied text): `none` if no exceptional
index has these signs, `some (a, b)` for the directed request from the port `a` to the port `b` -/
def planCheck (ks : List Kind) (bad : List ℕ) (plan : List (Option (Port × Port))) : Bool :=
  plan.length == 2 ^ ks.length && (List.range plan.length).all fun s =>
    match plan.getD s none with
    | none => bad.all fun i => !signatureFits ks s i
    | some (a, b) => shortCheck ks bad s a b

end Seven.GateMirror
