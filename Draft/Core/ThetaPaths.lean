module

public import Draft.Core.Pentagon

@[expose] public section

/-! # Three internally disjoint paths between two vertices

The union of two limbs has length at least five. For three limbs, at most
one pair can have length exactly five: two such cycles would share the
first edge of the limb common to both.
-/

namespace Seven.Theta

variable {G : Finset (ℕ × ℕ)} {x y z : ℕ} {p q r : List ℕ}

structure Path (G : Finset (ℕ × ℕ)) (x y : ℕ) (inner : List ℕ) : Prop where
  simple : (x :: (inner ++ [y])).Nodup
  steps : (x :: (inner ++ [y])).IsChain (Nb G)

def Apart (p q : List ℕ) := ∀ a ∈ p, a ∉ q

theorem Apart.symm (h : Apart p q) : Apart q p := fun a hq hp => h a hp hq

private theorem small {s : List ℕ} (P : Path G x z s) (edge : Nb G x z) (g : Girth5 G)
    (pos : 0 < s.length) : 3 ≤ s.length := by
  rcases s with _ | ⟨a,s⟩
  · simp at pos
  rcases s with _ | ⟨b,s⟩
  · have ar := P.steps
    simp only [List.cons_append,List.nil_append,List.isChain_cons_cons,List.isChain_singleton,and_true] at ar
    exact False.elim (g.three _ _ _ ar.1 ar.2 edge)
  rcases s with _ | ⟨c,s⟩
  · have ar := P.steps
    have nd := P.simple
    simp only [List.cons_append,List.nil_append,List.isChain_cons_cons,List.isChain_singleton,and_true] at ar
    have xb : x≠b := fun eq => (List.nodup_cons.1 nd).1 (by simp [eq])
    have az : a≠z := fun eq => (List.nodup_cons.1 (List.nodup_cons.1 nd).2).1 (by simp [eq])
    exact False.elim (g.four _ _ _ _ xb az ar.1 ar.2.1 ar.2.2 edge.symm)
  · simp

private theorem three_entries {t : List ℕ} (size : t.length=3) : ∃ a b c, t=[a,b,c] := by
  obtain ⟨a,s,rfl⟩ := List.exists_cons_of_length_eq_add_one (n := 2) size
  have two : s.length=2 := by simpa using size
  obtain ⟨b,t,rfl⟩ := List.exists_cons_of_length_eq_add_one (n := 1) two
  have one : t.length=1 := by simpa using two
  obtain ⟨c,rfl⟩ := List.length_eq_one_iff.1 one
  exact ⟨a,b,c,rfl⟩

private theorem compare {s t : List ℕ} (P : Path G x z s) (Q : Path G x z t)
    (share : NoSharedPentagon G) (edge : Nb G x z) (hs : s.length=3) (ht : t.length=3) : s=t := by
  obtain ⟨a,b,c,rfl⟩ := three_entries hs
  obtain ⟨e,f,g,rfl⟩ := three_entries ht
  have data {i j k : ℕ} (h : Path G x z [i,j,k]) : PentPath G x i j k z := by
    refine ⟨h.simple,?_⟩
    simpa only [List.cons_append,List.nil_append,List.isChain_cons_cons,List.isChain_singleton,and_true] using h.steps
  obtain ⟨rfl,rfl,rfl⟩ := share _ _ _ _ _ _ _ _ edge (data P) (data Q)
  rfl

private theorem join (P : Path G x y (z::p)) (Q : Path G x y q) (dis : Apart (z::p) q) :
    Path G x z (q ++ y :: p.reverse) := by
  have ndp := P.simple
  have ndq := Q.simple
  simp only [List.cons_append,List.nodup_cons,List.nodup_append,List.mem_append,List.mem_cons,
    List.not_mem_nil,or_false,List.nodup_nil,not_false_eq_true,and_true] at ndp ndq
  have forward : ((x::q) ++ [y]).IsChain (Nb G) := Q.steps
  have tail := (List.isChain_cons_cons.1 P.steps).2
  have backward := List.isChain_reverse.2 (tail.imp fun _ _ he => he.symm)
  have round := forward.append_overlap (l₃ := p.reverse ++ [z]) (by simpa using backward) (by simp)
  refine ⟨?_,by simpa only [List.cons_append,List.append_assoc,List.singleton_append, List.nil_append] using round⟩
  have dr : Apart q (z::p) := dis.symm
  simp only [List.nodup_cons,List.nodup_append,List.mem_append,List.mem_cons,List.mem_reverse,
    List.not_mem_nil,or_false,List.nodup_nil,List.nodup_reverse,not_false_eq_true,and_true]
  unfold Apart at dis dr
  grind

/-- Exposing the first edge of one limb makes the other limb into a path
around the opposite side of the cycle; its interior has the sum of the
two original interior lengths. -/
private theorem expose (P : Path G x y p) :
    ∃ z suf, Nb G x z ∧ suf.length=p.length ∧ ∀ {q}, Path G x y q → Apart p q → Path G x z (q ++ suf) := by
  cases p with
  | nil =>
    exact ⟨y,[],List.isChain_pair.1 P.steps,rfl,fun h _ => by simpa using h⟩
  | cons z p =>
    exact ⟨z,y::p.reverse,(List.isChain_cons_cons.1 P.steps).1,by simp,fun h apart => join P h apart⟩

theorem pair_length (P : Path G x y p) (Q : Path G x y q) (ap : Apart p q) (girth : Girth5 G)
    (positive : 0<p.length+q.length) : 3≤p.length+q.length := by
  obtain ⟨_,suffix,edge,size,route⟩ := expose P
  have h := small (route Q ap) edge girth (by simp only [List.length_append,size]; omega)
  simp only [List.length_append,size] at h
  omega

theorem unique_five (P : Path G x y p) (Q : Path G x y q) (R : Path G x y r) (pq : Apart p q)
    (pr : Apart p r) (sep : NoSharedPentagon G) (first : p.length+q.length=3) (second : p.length+r.length=3) :
    q=r := by
  obtain ⟨_,suffix,edge,size,route⟩ := expose P
  apply List.append_cancel_right (bs := suffix)
  exact compare (route Q pq) (route R pr) sep edge (by simp only [List.length_append,size]; omega) (by simp only [List.length_append,size]; omega)

end Seven.Theta
