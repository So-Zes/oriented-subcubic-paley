module

public import Draft.Core.GrownCheck

@[expose] public section

/-!
# Requested arcs and their two free directions

The four certificate tables list the oriented squares in numerical order, then
both sites in numerical order. Above each requested arc the signed tables list
the four possible directions of the new incidences. A table can establish
coverage with a single equality of lists of short keys.
-/

namespace Seven.SquareRequests

structure Site where
  o : Fin 256
  i : Fin 4
  j : Fin 4
  deriving DecidableEq

structure Key where
  site : Site
  x : Bool
  y : Bool
  deriving DecidableEq

def sites : List Site := (List.finRange 256).flatMap fun o =>
  (List.finRange 4).flatMap fun i => (List.finRange 4).flatMap fun j =>
    if (i,j) ∈ SquareGrow.requests (SquareMasks.strategy o) then [⟨o,i,j⟩] else []

def keys : List Key := sites.flatMap fun s =>
  [⟨s,false,false⟩,⟨s,false,true⟩,⟨s,true,false⟩,⟨s,true,true⟩]

private theorem site_mem {o i j} (asked : (i,j) ∈ SquareGrow.requests (SquareMasks.strategy o)) :
    Site.mk o i j ∈ sites := by
  refine List.mem_flatMap.2 ⟨o,List.mem_finRange _,List.mem_flatMap.2 ⟨i,List.mem_finRange _,
    List.mem_flatMap.2 ⟨j,List.mem_finRange _,?_⟩⟩⟩
  simp [asked]

private theorem key_mem {o i j} (x y : Bool) (asked : (i,j) ∈ SquareGrow.requests (SquareMasks.strategy o)) :
    Key.mk ⟨o,i,j⟩ x y ∈ keys := by
  refine List.mem_flatMap.2 ⟨_,site_mem asked,?_⟩
  cases x <;> cases y <;> simp

theorem find_site {α : Type*} (rows : List α) (tag : α → Site) (checked : rows.map tag = sites)
    (o : Fin 256) (i j : Fin 4) (asked : (i,j) ∈ SquareGrow.requests (SquareMasks.strategy o)) :
    ∃ r ∈ rows, (tag r).o=o ∧ (tag r).i=i ∧ (tag r).j=j := by
  have mem := site_mem asked
  rw [← checked] at mem
  obtain ⟨r,hr,eq⟩ := List.mem_map.1 mem
  exact ⟨r,hr,congrArg Site.o eq,congrArg Site.i eq,congrArg Site.j eq⟩

theorem find_key {α : Type*} (rows : List α) (tag : α → Key) (checked : rows.map tag = keys)
    (o : Fin 256) (i j : Fin 4) (x y : Bool) (asked : (i,j) ∈ SquareGrow.requests (SquareMasks.strategy o)) :
    ∃ r ∈ rows, (tag r).site.o=o ∧ (tag r).site.i=i ∧ (tag r).site.j=j ∧ (tag r).x=x ∧ (tag r).y=y := by
  have mem := key_mem x y asked
  rw [← checked] at mem
  obtain ⟨r,hr,eq⟩ := List.mem_map.1 mem
  exact ⟨r,hr,congrArg (fun a => a.site.o) eq,congrArg (fun a => a.site.i) eq,
    congrArg (fun a => a.site.j) eq,congrArg Key.x eq,congrArg Key.y eq⟩

end Seven.SquareRequests
