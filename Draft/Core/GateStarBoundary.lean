module

public import Draft.Core.GateStarViews
public import Draft.Core.GateRequestIndex

@[expose] public section

/-! # The actual signed exterior colours supplied to a three-star check -/

namespace Seven.GateStar

open GateTable

structure Ports where
  first : ℕ
  second : ℕ
  last : ℕ

def exterior (t : ℕ) (normal : Bool) (O : Outside) (p : ℕ) : ℕ :=
  match t%3 with
  | 0 => 0
  | 1 => if normal then (O.toward p).toNat else signed (O.toward p) (O.first p)
  | _ => if normal then (O.last p).val else paired (O.first p) (O.last p)

private theorem modes (t : ℕ) : t%3=0 ∨ t%3=1 ∨ t%3=2 := by have := Nat.mod_lt t (by decide : 0 < 3); omega

theorem exterior_lt (t : ℕ) (normal : Bool) (O : Outside) (p : ℕ) : exterior t normal O p < states t normal := by
  have x := (O.first p).isLt
  have y := (O.last p).isLt
  rcases modes t with h | h | h <;> cases normal <;> cases s : O.toward p <;> simp [exterior,states,h,s,signed,paired] <;> omega

def Shape.digits (s : Shape) (normal : Bool) (O : Outside) (p : Ports) : List ℕ :=
  [exterior s.a normal O p.first, exterior s.b (normal && (s.a%3==0)) O p.second,
    exterior s.c (normal && (s.a%3==0) && (s.b%3==0)) O p.last]

def Shape.index (s : Shape) (normal : Bool) (O : Outside) (p : Ports) : ℕ :=
  Slice.enc (s.bases normal) (fun j => (s.digits normal O p).getD j 0)

private theorem index_ok (s : Shape) (normal : Bool) (O : Outside) (p : Ports) :
    Slice.Ok (s.bases normal) (fun j => (s.digits normal O p).getD j 0) := by
  intro j hj
  have upper : j < 3 := by simpa [Shape.bases] using hj
  rcases (show j=0 ∨ j=1 ∨ j=2 by omega) with rfl | rfl | rfl <;> exact exterior_lt _ _ _ _

theorem Shape.index_lt (s : Shape) (normal : Bool) (O : Outside) (p : Ports) : s.index normal O p < Slice.size (s.bases normal) :=
  Slice.enc_lt (index_ok s normal O p)

theorem Shape.index_digit (s : Shape) (normal : Bool) (O : Outside) (p : Ports) (i : ℕ) (hi : i < 3) :
    fetch (s.bases normal) (s.index normal O p) i=(s.digits normal O p).getD i 0 :=
  fetch_enc (index_ok s normal O p) (by simpa [Shape.bases] using hi)

def Shape.anchor (s : Shape) (p : Ports) := if s.a%3≠0 then p.first else if s.b%3≠0 then p.second else p.last

/-- A tag lists the direct core endpoints in their printed direction.
For a subdivided edge the same two endpoints index its local rule. -/
def rule (t p privateSite hub : ℕ) : Rule :=
  let x := if t < 3 then hub else privateSite
  let y := if t < 3 then privateSite else hub
  match t%3 with
  | 0 => .direct x y
  | 1 => .port .mark x y p
  | _ => .port .run x y p

private theorem uncompress (t : ℕ) (normal : Bool) (O : Outside) (p : ℕ)
    (zero : normal=true → t%3≠0 → O.first p=0) : stretch t (exterior t normal O p) normal=
    (match t%3 with | 0 => 0 | 1 => signed (O.toward p) (O.first p) | _ => paired (O.first p) (O.last p)) := by
  rcases modes t with h | h | h <;> cases normal
  all_goals simp [exterior,stretch,h,signed,paired,zero]

theorem rule_fit (t p privateSite hub : ℕ) (normal : Bool) (O : Outside) (f : ℕ → Fin 7)
    (zero : normal=true → t%3≠0 → O.first p=0)
    (hit : (labels t (f privateSite).val (f hub).val).testBit (stretch t (exterior t normal O p) normal)=true) :
    (rule t p privateSite hub).Fits f O := by
  let x := if t < 3 then hub else privateSite
  let y := if t < 3 then privateSite else hub
  have read : labels t (f privateSite).val (f hub).val=
      (match t%3 with
       | 0 => (Slice.arcT.testBit (7*(f x).val+(f y).val)).toNat
       | 1 => marks[paired (f x) (f y)]!
       | _ => runs[paired (f x) (f y)]!) := by
    rcases modes t with m | m | m <;> by_cases ori : t < 3 <;> simp [labels,paired,x,y,ori,m]
  rw [read,uncompress t normal O p zero] at hit
  rcases modes t with mode | mode | mode
  · rw [mode] at hit
    have allowed : Slice.Arc (f x).val (f y).val := by
      cases h : Slice.arcT.testBit (7*(f x).val+(f y).val) <;> simp [h,Slice.Arc] at hit ⊢
    simpa only [rule,mode,Rule.Fits,x,y] using (palette_arc_iff (f x) (f y)).1 allowed
  · simpa only [rule,mode,Rule.Fits,Kind.Fits,x,y] using (mark_bit (f x) (f y) (O.first p) (O.toward p)).1 (by simpa only [mode] using hit)
  · simpa only [rule,mode,Rule.Fits,Kind.Fits,x,y] using (run_bit (f x) (f y) (O.first p) (O.last p)).1 (by simpa only [mode] using hit)

end Seven.GateStar
