module

public import Draft.Core.GateBits

@[expose] public section

/-!
# Kernel gate checks on consecutive blocks of exterior assignments

A block fixes a mixed-radix prefix. A central word which admits that
prefix tiles just the remaining digits. Each exceptional index is tested
only in the unique block to which it belongs.
-/

namespace Seven.GateBits

structure Chunk where
  number : Nat
  words : List Nat

def fibre (signs : Option Nat) (word j : Nat) : Nat → Nat → List Cell → Nat
  | 0, _, cells => rectangle signs word j cells
  | _+1, _, [] => 0
  | k+1, n, c::cs =>
    let step := Slice.size ((bases signs (j+1) cs).take k)
    if (c.allowed signs j word).testBit (n/step) then fibre signs word (j+1) k (n%step) cs else 0

def fibreCover (signs : Option Nat) (edges : List (Nat×Nat)) (cells : List Cell) (k n : Nat) : List Nat → Nat
  | [] => 0
  | w::ws => (if direct edges w then fibre signs w 0 k n cells else 0) ||| fibreCover signs edges cells k n ws

def badInside (bad : List Nat) (n width : Nat) : List Nat :=
  bad.filterMap fun w => if n*width ≤ w && w < (n+1)*width then some (w-n*width) else none

def goodChunk (signs : Option Nat) (edges : List (Nat×Nat)) (cells : List Cell) (k : Nat) (bad : List Nat) (c : Chunk) : Bool :=
  let suffix := (bases signs 0 cells).drop k
  let size := Slice.size suffix
  (fibreCover signs edges cells k c.number c.words ||| errors (badInside bad c.number size))==Slice.ones suffix

structure Layout where
  direct : List (Nat×Nat)
  cells : List Cell

structure PrintModel where
  tips : List Nat
  arcs : List (Nat×Nat)
deriving Inhabited

def edgeLayout : List (Nat × Nat) → Nat → Layout
  | [], _ => ⟨[],[]⟩
  | e::es, w =>
    let data := edgeLayout es (w/3)
    match w%3 with
    | 0 => ⟨e::data.direct,data.cells⟩
    | 1 => ⟨data.direct,⟨.mark,e.1,e.2⟩::data.cells⟩
    | _ => ⟨data.direct,⟨.run,e.1,e.2⟩::data.cells⟩

def PrintModel.layout (m : PrintModel) (w : Nat) : Layout :=
  let result := edgeLayout m.arcs w
  ⟨result.direct,(m.tips.map fun i => (⟨.tip,i,i⟩ : Cell))++result.cells⟩

structure ModeRow where
  code : Nat
  cut : Nat
  bad : List Nat

/-- One row covers all its prefixes, in order. The contiguous-number check
can be made independently from the costly rectangle calculations. -/
def ModeRow.complete (row : ModeRow) (m : PrintModel) (chunks : List Chunk) : Bool :=
  let cells := (m.layout row.code).cells
  decide (row.cut ≤ cells.length) && (chunks.map Chunk.number == List.range (Slice.size ((bases none 0 cells).take row.cut)))

def ModeRow.check (row : ModeRow) (m : PrintModel) (chunk : Chunk) : Bool :=
  let shape := m.layout row.code
  goodChunk none shape.direct shape.cells row.cut row.bad chunk

/-- Central words occupy fixed-width fields in the stored certificate. -/
def wordBlock (bits count packed : Nat) : List Nat :=
  (List.range count).map fun j => (packed >>> (bits*j)) &&& ((1 <<< bits)-1)

structure ChunkGroup where
  row : ModeRow
  chunks : List Chunk

def ChunkGroup.check (g : ChunkGroup) (m : PrintModel) : Bool := g.chunks.all (g.row.check m)

end Seven.GateBits
