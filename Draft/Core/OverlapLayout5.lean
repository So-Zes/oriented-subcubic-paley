module

public import Draft.Core.OverlapPalette

@[expose] public section

/-! Finite witnesses for the forbidden adjacencies and all impossible branches. -/

namespace Seven.PentagonUnion.Overlap
namespace Slots5

def slot : Fin 6 → Fin 5 := ![0,1,2,3,1,4]
def rep : Fin 5 → Fin 6 := ![0,1,2,3,5]
def forbidden (i j : Fin 5) : Bool := #[ false,true,true,false,false,true,false,true,true,true,true,true,false,false,false,false,true,false,false,true,false,true,false,true,false][5*i.val+j.val]?.getD false

def adjacency : Array (Reason 8 5) := #[
    (.both (0,0)),(.fault (.quadrangle 8 2 3 9)),(.fault (.theta ![2,4,3,0,1,8,10])),
    (.both (0,3)),(.both (0,4)),(.fault (.quadrangle 8 2 3 9)),
    (.both (1,1)),(.fault (.quadrangle 9 3 4 10)),(.fault (.quadrangle 9 6 5 11)),
    (.fault (.quadrangle 9 6 7 12)),(.fault (.theta ![2,4,3,0,1,8,10])),(.fault (.quadrangle 9 3 4 10)),
    (.both (2,2)),(.both (2,3)),(.both (2,4)),
    (.both (3,0)),(.fault (.quadrangle 9 6 5 11)),(.both (3,2)),
    (.both (3,3)),(.fault (.theta ![5,7,6,0,1,11,12])),(.both (4,0)),
    (.fault (.quadrangle 9 6 7 12)),(.both (4,2)),(.fault (.theta ![5,7,6,0,1,11,12])),
    (.both (4,4))]

def reason : Array (Reason 8 5) := #[
    (.fault (.quadrangle 9 6 5 11)),(.fault (.quadrangle 9 6 7 12)),(.fault (.degree 9 3 6 11 12)),
    (.fault (.quadrangle 9 3 4 10)),(.fault (.quadrangle 2 3 9 8)),(.fault (.degree 9 3 6 8 10))]

def layout : Layout 5 where
  slot := slot
  rep := rep
  section_rep := by decide +kernel
  ban := forbidden
  cert i j := adjacency[5*i.val+j.val]?.getD (.both (0,0))
  noarc := by decide +kernel
  reasons := reason
  fallback := .both (0,0)
  active := middleEqual
  equality := by
    intro b zero
    rw [middleEqual_ok]
    exact eq_bit (b := b ∘ slot) zero 1 4 rfl

end Slots5
end Seven.PentagonUnion.Overlap
