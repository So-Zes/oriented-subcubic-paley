module

public import Draft.Core.EndGateTypes

@[expose] public section

/-! # All signed tight square ends -/

namespace Seven.EndGate.Compute

def diagrams : Array Diagram := #[
  ⟨false,false,138⟩,⟨false,true,138⟩,⟨false,false,120⟩,⟨false,true,120⟩,
  ⟨false,false,102⟩,⟨false,true,102⟩,⟨false,false,114⟩,⟨false,true,114⟩,
  ⟨false,false,96⟩,⟨false,true,96⟩,⟨false,false,136⟩,⟨false,true,136⟩,
  ⟨false,false,118⟩,⟨false,true,118⟩,⟨false,false,100⟩,⟨false,true,100⟩,
  ⟨false,false,112⟩,⟨false,true,112⟩,⟨false,false,94⟩,⟨false,true,94⟩,
  ⟨false,false,110⟩,⟨false,true,110⟩,⟨false,false,92⟩,⟨false,true,92⟩,
  ⟨true,false,513⟩,⟨true,true,513⟩,⟨true,false,351⟩,⟨true,true,351⟩,
  ⟨true,false,189⟩,⟨true,true,189⟩,⟨true,false,297⟩,⟨true,true,297⟩,
  ⟨true,false,135⟩,⟨true,true,135⟩,⟨true,false,495⟩,⟨true,true,495⟩,
  ⟨true,false,333⟩,⟨true,true,333⟩,⟨true,false,171⟩,⟨true,true,171⟩,
  ⟨true,false,279⟩,⟨true,true,279⟩,⟨true,false,117⟩,⟨true,true,117⟩,
  ⟨true,false,261⟩,⟨true,true,261⟩,⟨true,false,99⟩,⟨true,true,99⟩,
  ⟨true,false,489⟩,⟨true,true,489⟩,⟨true,false,327⟩,⟨true,true,327⟩,
  ⟨true,false,165⟩,⟨true,true,165⟩,⟨true,false,273⟩,⟨true,true,273⟩,
  ⟨true,false,111⟩,⟨true,true,111⟩,⟨true,false,57⟩,⟨true,true,57⟩,
  ⟨true,false,255⟩,⟨true,true,255⟩,⟨true,false,93⟩,⟨true,true,93⟩,
  ⟨true,false,39⟩,⟨true,true,39⟩,⟨true,false,21⟩,⟨true,true,21⟩,
  ⟨true,false,249⟩,⟨true,true,249⟩,⟨true,false,87⟩,⟨true,true,87⟩,
  ⟨true,false,33⟩,⟨true,true,33⟩,⟨true,false,15⟩,⟨true,true,15⟩,
  ⟨true,false,487⟩,⟨true,true,487⟩,⟨true,false,325⟩,⟨true,true,325⟩,
  ⟨true,false,163⟩,⟨true,true,163⟩,⟨true,false,271⟩,⟨true,true,271⟩,
  ⟨true,false,109⟩,⟨true,true,109⟩,⟨true,false,55⟩,⟨true,true,55⟩,
  ⟨true,false,253⟩,⟨true,true,253⟩,⟨true,false,91⟩,⟨true,true,91⟩,
  ⟨true,false,37⟩,⟨true,true,37⟩,⟨true,false,19⟩,⟨true,true,19⟩,
  ⟨true,false,247⟩,⟨true,true,247⟩,⟨true,false,85⟩,⟨true,true,85⟩,
  ⟨true,false,31⟩,⟨true,true,31⟩,⟨true,false,13⟩,⟨true,true,13⟩,
  ⟨true,false,245⟩,⟨true,true,245⟩,⟨true,false,83⟩,⟨true,true,83⟩,
  ⟨true,false,29⟩,⟨true,true,29⟩,⟨true,false,11⟩,⟨true,true,11⟩]

def diagram (i : Fin 112) : Diagram := diagrams[i.val]!

end Seven.EndGate.Compute
