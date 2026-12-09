module

public import Draft.Core.GateStarPlanes

@[expose] public section

/-! # Reusing the projection of one hub triple across biclique rectangles -/

namespace Seven.GateStar

/-- The seven pages correspond to the first colour of the hub triple.
The remaining two colours index the 49 entries in each page. -/
abbrev HubTable := Array (Array Nat)

namespace HubTable

def entry (t : HubTable) (h : Nat) : Nat := t[h/49]![h%49]!

def Span (t : HubTable) (p : Projection) (lo hi : Nat) : Prop :=
  ∀ h, lo ≤ h → h < hi → t.entry h=p.view h

def interval (t : HubTable) (p : Projection) (lo count : Nat) : Bool :=
  (List.range count).all fun i => t.entry (lo+i)==p.view (lo+i)

theorem verified {t : HubTable} {p : Projection} {lo count : Nat} (ok : t.interval p lo count=true) :
    t.Span p lo (lo+count) := by
  intro h lower upper
  have index : h-lo < count := by omega
  have hit := beq_iff_eq.1 (List.all_eq_true.1 ok (h-lo) (List.mem_range.2 index))
  simpa only [Nat.add_sub_of_le lower] using hit

theorem Span.append {t : HubTable} {p : Projection} {i j k : Nat}
    (a : t.Span p i j) (b : t.Span p j k) : t.Span p i k := by
  intro h lower upper
  by_cases earlier : h < j
  · exact a h lower earlier
  · exact b h (Nat.le_of_not_gt earlier) upper

end HubTable

def Rectangle.withViews (r : Rectangle) (a b c : Nat → Nat) (top : Nat) : Bool :=
  r.hubs.all (fun h => decide (h < 343) && (r.first &&& a h)==r.first && (r.second &&& b h)==r.second) &&
    ((r.hubs.foldr (fun h acc => acc ||| c h) 0)==top)

theorem Rectangle.from_tables {r : Rectangle} {x y z : HubTable} {a b c : Projection} {top : Nat}
    (left : x.Span a 0 343) (mid : y.Span b 0 343) (right : z.Span c 0 343)
    (ok : r.withViews x.entry y.entry z.entry top=true) : r.valid a b c top=true := by
  obtain ⟨stored,whole⟩ := Bool.and_eq_true_iff.1 ok
  have bound (h : Nat) (mem : h ∈ r.hubs) : h < 343 :=
    of_decide_eq_true (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 (List.all_eq_true.1 stored h mem)).1).1
  apply Bool.and_eq_true_iff.2
  constructor
  · apply List.all_eq_true.2
    intro h mem
    simpa only [left h (Nat.zero_le _) (bound h mem),mid h (Nat.zero_le _) (bound h mem)] using List.all_eq_true.1 stored h mem
  · apply beq_iff_eq.2
    rw [←beq_iff_eq.1 whole]
    have fold (hs : List Nat) (each : ∀ h ∈ hs, h < 343) :
        hs.foldr (fun h n => n ||| c.view h) 0=hs.foldr (fun h n => n ||| z.entry h) 0 := by
      induction hs with
      | nil => rfl
      | cons h hs ih =>
        rw [List.foldr_cons,List.foldr_cons,right h (Nat.zero_le _) (each h List.mem_cons_self)]
        exact congrArg (fun n => n ||| c.view h) (ih fun k hk => each k (List.mem_cons_of_mem _ hk))
    exact fold r.hubs bound

end Seven.GateStar
