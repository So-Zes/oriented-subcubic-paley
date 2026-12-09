module

public import Draft.Core.ThroughFrameMasks

@[expose] public section

/-!
# Reading the contacts of a through-pentagon from four-bit port digits

A digit is the actual patch vertex. The two ports on the smooth neighbour
therefore have the same digit. The order in the list still distinguishes the
six physical ports when we enumerate injections.
-/

namespace Seven.Through.Frame
open TwoSites PairTable

def portCode : List Port → Nat
  | [] => 0
  | p :: ps => (patchVertex (site p)).val + 16 * portCode ps

def contactBits : List Nat → Nat → Nat
  | [], _ => 0
  | v :: vs, code => (2 ^ (16*v + code % 16)) ||| contactBits vs (code / 16)

theorem contactBits_eq (xs : List (Fin 8)) (ns : List Port) (size : xs.length = ns.length) :
    contactBits (xs.map Fin.val) (portCode ns) = pack (contacts xs ns) := by
  induction xs generalizing ns with
  | nil => simp [contactBits, contacts, pack]
  | cons x xs ih =>
    cases ns with
    | nil => simp at size
    | cons p ps =>
      have small := (patchVertex (site p)).isLt
      have low : ((patchVertex (site p)).val + 16 * portCode ps) % 16 = (patchVertex (site p)).val := by omega
      have high : ((patchVertex (site p)).val + 16 * portCode ps) / 16 = portCode ps := by omega
      change (2 ^ (16*x.val + ((patchVertex (site p)).val + 16 * portCode ps) % 16)) |||
        contactBits (xs.map Fin.val) (((patchVertex (site p)).val + 16 * portCode ps) / 16) =
        (2 ^ (16*x.val + (patchVertex (site p)).val)) ||| pack (contacts xs ps)
      rw [low, high, ih ps (by simpa using size)]

theorem choice_length {n : Nat} {ns : List Port} (present : ns ∈ choices n) : ns.length = n := by
  induction n generalizing ns with
  | zero =>
    have h : ns = [] := by simpa [choices] using present
    simp [h]
  | succ n ih =>
    obtain ⟨tail, ht, added⟩ := List.mem_flatMap.1 present
    obtain ⟨p, _, rfl⟩ := List.mem_map.1 added
    exact congrArg Nat.succ (ih ht)

/-- Read the low witness index, then discard its sixteen bits. -/
def checkCodes (keys : Nat → Nat) (count fixed : Nat) (xs : List Nat) :
    Nat → List Nat → Bool
  | _, [] => true
  | word, c :: cs => maskFits keys count word 0 (fixed ||| contactBits xs c) &&
      checkCodes keys count fixed xs (word >>> 16) cs

theorem checkCodes_at {keys count fixed xs} {codes : List Nat} {word i c : Nat}
    (ok : checkCodes keys count fixed xs word codes = true) (entry : codes[i]? = some c) :
    maskFits keys count word i (fixed ||| contactBits xs c) = true := by
  induction codes generalizing word i with
  | nil => simp at entry
  | cons head tail ih =>
    obtain ⟨here, later⟩ := Bool.and_eq_true_iff.1 ok
    cases i with
    | zero =>
      have e : head = c := Option.some.inj entry
      simpa only [e] using here
    | succ i =>
      have h := ih later (show tail[i]? = some c from entry)
      have shift : word >>> (16 * (i+1)) = (word >>> 16) >>> (16*i) := by
        rw [show 16*(i+1) = 16+16*i by omega, Nat.shiftRight_add]
      simpa only [maskFits, shift] using h

end Seven.Through.Frame
