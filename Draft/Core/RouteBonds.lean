module

public import Draft.Core.WordTrace
public import Draft.Core.TreeRoute

@[expose] public section

/-!
# The signed word of an induced tree route

The forward sign is read from the actual arc at each consecutive pair,
including the last step. Chordlessness then identifies every original arc
whose two ends are sites with one of these path bonds.
-/

namespace Seven.PathWord

open Finset

variable {G : ArcPin.ArcSet} {K A : Finset ℕ} {nodes : List ℕ}

/-- The original oriented arcs of a listed path. -/
def pathBonds (G : ArcPin.ArcSet) : List ℕ → ArcPin.ArcSet
  | a :: b :: rest => insert (ArcPin.leg a b (dir G a b)) (pathBonds G (b :: rest))
  | _ => ∅

private theorem more_bonds (pre xs : List ℕ) : pathBonds G xs ⊆ pathBonds G (pre ++ xs) := by
  induction pre with
  | nil => exact Subset.rfl
  | cons z zs ih =>
    apply ih.trans
    change pathBonds G (zs ++ xs) ⊆ pathBonds G (z :: (zs ++ xs))
    cases zs ++ xs <;> simp [pathBonds]

theorem pathBonds_of_infix {a b : ℕ} (edge : [a,b] <:+: nodes) :
    ArcPin.leg a b (dir G a b) ∈ pathBonds G nodes := by
  obtain ⟨pre,post,eq⟩ := edge
  have direct : ArcPin.leg a b (dir G a b) ∈ pathBonds G ([a,b] ++ post) := mem_insert_self ..
  rw [← eq,List.append_assoc]
  exact more_bonds (G := G) pre ([a,b] ++ post) direct

/-- Arc coverage on an actual induced route. -/
theorem inside_bond (route : TreeRoute G K nodes) (o : Oriented G) {a b : ℕ}
    (ha : a ∈ nodes) (hb : b ∈ nodes) (edge : (a,b) ∈ G) : (a,b) ∈ pathBonds G nodes := by
  rcases route.chordless ha hb (Or.inl edge) with forward | backward
  · simpa [ArcPin.leg,dir,edge] using pathBonds_of_infix (G := G) forward
  · simpa [ArcPin.leg,dir,o _ _ edge] using pathBonds_of_infix (G := G) backward

/-- Read the inner sites with their given physical contacts. -/
def siteList (G : ArcPin.ArcSet) (contact : ℕ → ArmContact A) (last : ℕ) :
    List ℕ → List (RawSite A)
  | [] => []
  | x :: xs => ⟨x,dir G x (xs.head?.getD last),contact x⟩ :: siteList G contact last xs

@[simp] theorem siteList_names (contacts : ℕ → ArmContact A) (last : ℕ) (xs : List ℕ) :
    (siteList G contacts last xs).map RawSite.name = xs := by
  induction xs <;> simp [siteList, *]

theorem siteList_contacts (contacts : ℕ → ArmContact A) (last : ℕ) (xs : List ℕ)
    {x : RawSite A} (member : x ∈ siteList G contacts last xs) : x.contact = contacts x.name := by
  induction xs with
  | nil => exact (List.not_mem_nil member).elim
  | cons i xs ih =>
    rcases List.mem_cons.1 member with rfl | part
    · rfl
    · exact ih part

theorem siteList_vertex (contacts : ℕ → ArmContact A) (last : ℕ) (xs : List ℕ)
    {v : ℕ} (member : v ∈ xs) : ∃ x ∈ siteList G contacts last xs, x.name = v := by
  have occurs : v ∈ (siteList G contacts last xs).map RawSite.name := by simpa using member
  exact List.mem_map.1 occurs

private theorem siteList_bonds (contacts : ℕ → ArmContact A) (last first : ℕ) (xs : List ℕ) :
    bonds last ((first,dir G first (xs.head?.getD last)) ::
       (siteList G contacts last xs).map RawSite.location) = pathBonds G (first :: (xs ++ [last])) := by
  induction xs generalizing first with
  | nil => rfl
  | cons y ys ih =>
    change insert (ArcPin.leg first y (dir G first y)) _ =
      insert (ArcPin.leg first y (dir G first y)) _
    exact congrArg (insert _) (ih y)

/-- Construct the full closed trace from the original vertex and arm names. -/
def realTrace (G : ArcPin.ArcSet) (contact : ℕ → ArmContact A) (start last : ℕ) (mid : List ℕ)
    (left right : Bool → A) : ClosedTrace A :=
  ⟨start,last,dir G start (mid.head?.getD last),siteList G contact last mid,left,right⟩

@[simp] theorem realTrace_names (G : ArcPin.ArcSet) (contact : ℕ → ArmContact A) (start last : ℕ)
    (mid : List ℕ) (left right : Bool → A) :
    (realTrace G contact start last mid left right).siteNames = start :: (mid ++ [last]) := by
  simp [realTrace,ClosedTrace.siteNames]

@[simp] theorem realTrace_sites (G : ArcPin.ArcSet) (contact : ℕ → ArmContact A) (start last : ℕ)
    (mid : List ℕ) (left right : Bool → A) :
    (realTrace G contact start last mid left right).sites = (start :: (mid ++ [last])).toFinset := by
  rw [ClosedTrace.sites,realTrace_names]

@[simp] theorem realTrace_edges (G : ArcPin.ArcSet) (contact : ℕ → ArmContact A) (start last : ℕ)
    (mid : List ℕ) (left right : Bool → A) :
    (realTrace G contact start last mid left right).edges = pathBonds G (start :: (mid ++ [last])) :=
  siteList_bonds contact last start mid

end Seven.PathWord
