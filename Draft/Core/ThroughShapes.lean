module

public import Draft.Core.ThroughFrameCheck

@[expose] public section

/-! The distinct unoriented supports of the signed obstruction models. -/

namespace Seven.Through.Frame
open PairTable

def shape0 : List Edge := [(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]
def shape1 : List Edge := [(0,2),(0,3),(0,4),(1,2),(1,3),(1,4),(2,3)]
def shape2 : List Edge := [(0,1),(0,2),(0,3),(1,2),(1,3),(2,5),(3,5)]
def shape3 : List Edge := [(0,2),(0,3),(0,4),(1,2),(1,3),(1,4),(2,5),(3,5)]
def shape4 : List Edge := [(0,1),(0,2),(0,3),(1,2),(1,4),(2,5),(3,4),(3,5),(4,5)]
def shape5 : List Edge := [(0,1),(0,2),(0,3),(1,2),(1,4),(2,5),(3,4),(3,6),(4,7),(5,6),(5,7),(6,7)]
def shape6 : List Edge := [(0,1),(0,2),(0,4),(1,3),(1,5),(2,3),(2,6),(3,7),(4,5),(4,6),(5,7),(6,7)]

def forms : List (List Edge) := [shape0,shape1,shape2,shape3,shape4,shape5,shape6]

theorem listed {l : List Edge} (shape : Shape l) : canonical l ∈ forms := by
  cases shape with
  | gamma r k => exact (by decide +kernel : ∀ r k, canonical (diamond r k) ∈ forms) r k
  | square s a b c d => exact (by decide +kernel : ∀ s a b c d, canonical (four s a b c d) ∈ forms) s a b c d
  | spor l mem => exact (by decide +kernel : ∀ l ∈ sporadic, canonical l ∈ forms) l mem
  | reversed l mem => exact (by decide +kernel : ∀ l ∈ sporadic, canonical (l.map Prod.swap) ∈ forms) l mem

end Seven.Through.Frame
