module

public import Draft.Core.GateBits

@[expose] public section

/-! # Least scalar prefix numbers in the two-tip elementary gate -/

namespace Seven.GateBits.GammaPrefixes

def p0 : Array Nat := #[
  0]

def p3 : Array Nat := #[
  0,1]

def p31 : Array Nat := #[
  0,1,3,7,8,10,14,15,17,21,22,24]

def p32 : Array Nat := #[
  0,1,3,7,8,9,10,11,12,13,21,22,23,24,25,26,27,49,50,52,56,57,58,59,60,
  61,62,70,71,72,73,74,75,76]


end Seven.GateBits.GammaPrefixes
