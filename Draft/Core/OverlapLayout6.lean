module

public import Draft.Core.OverlapPalette

@[expose] public section

/-! Finite witnesses for the forbidden adjacencies and all impossible branches. -/

namespace Seven.PentagonUnion.Overlap
namespace Slots6

def slot : Fin 6 → Fin 6 := ![0,1,2,3,4,5]
def rep : Fin 6 → Fin 6 := ![0,1,2,3,4,5]
def forbidden (i j : Fin 6) : Bool := #[ false,true,true,false,false,false,true,false,true,false,false,false,true,true,false,false,false,false,false,false,false,false,true,true,false,false,false,true,false,true,false,false,false,true,true,false][6*i.val+j.val]?.getD false

def adjacency : Array (Reason 8 6) := #[
    (.both (0,0)),(.fault (.quadrangle 8 2 3 9)),(.fault (.theta ![2,4,3,0,1,8,10])),
    (.both (0,3)),(.both (0,4)),(.both (0,5)),
    (.fault (.quadrangle 8 2 3 9)),(.both (1,1)),(.fault (.quadrangle 9 3 4 10)),
    (.both (1,3)),(.both (1,4)),(.both (1,5)),
    (.fault (.theta ![2,4,3,0,1,8,10])),(.fault (.quadrangle 9 3 4 10)),(.both (2,2)),
    (.both (2,3)),(.both (2,4)),(.both (2,5)),
    (.both (3,0)),(.both (3,1)),(.both (3,2)),
    (.both (3,3)),(.fault (.quadrangle 11 5 6 12)),(.fault (.theta ![5,7,6,0,1,11,13])),
    (.both (4,0)),(.both (4,1)),(.both (4,2)),
    (.fault (.quadrangle 11 5 6 12)),(.both (4,4)),(.fault (.quadrangle 12 6 7 13)),
    (.both (5,0)),(.both (5,1)),(.both (5,2)),
    (.fault (.theta ![5,7,6,0,1,11,13])),(.fault (.quadrangle 12 6 7 13)),(.both (5,5))]

def reason : Array (Reason 8 6) := #[
    (.fault (.theta ![5,8,11,0,2,6,12])),(.fault (.theta ![2,11,8,0,5,3,9])),(.fault (.degree 8 2 11 12 13)),
    (.both (1,3)),(.both (0,3)),(.both (0,4)),
    (.fault (.degree 9 3 11 12 13)),(.fault (.theta ![7,10,13,6,12,1,4])),(.both (1,5)),
    (.fault (.theta ![4,13,10,3,9,1,7])),(.both (1,4)),(.fault (.degree 11 5 8 9 10)),
    (.both (2,3))]

def layout : Layout 6 where
  slot := slot
  rep := rep
  section_rep := by decide +kernel
  ban := forbidden
  cert i j := adjacency[6*i.val+j.val]?.getD (.both (0,0))
  noarc := by decide +kernel
  reasons := reason
  fallback := .both (0,0)
  active := Slice.ones radix
  equality := by
    intro b zero
    exact full_bit (b := b ∘ slot) zero

end Slots6
end Seven.PentagonUnion.Overlap
