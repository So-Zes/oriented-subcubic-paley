module

public import Draft.Core.TwoSiteCheck

@[expose] public section

/-!
# Obstruction certificates for a smooth arm on a pentagon

The old vertices are numbered zero through seven. The five pentagon
vertices and its smooth outer neighbour use positions eight through
thirteen. The ordered list of ends of the erased arcs is attached to
six distinct exterior ports, with the first two ports sharing site five.
-/

namespace Seven.Through.Frame
open PairTable TwoSites

abbrev Port := Fin 6
def site : Port → Fin 6 := ![5,5,1,2,3,4]
def oldVertex (j : Fin 8) : Vertex := ⟨j.val,by omega⟩
def patchVertex (j : Fin 6) : Vertex := ⟨8+j.val,by omega⟩
def inner : List (Fin 6 × Fin 6) := [(0,1),(1,2),(2,3),(3,4),(4,0),(0,5)]

private def pairs : List Edge := (List.finRange 8).flatMap fun i => (List.finRange 8).map fun j => (i,j)

def canonical (l : List Edge) : List Edge := pairs.filter fun e => decide (e.1 < e.2 ∧ Nb l.toFinset e.1 e.2)

theorem mem_canonical {l : List Edge} {e : Edge} :
    e ∈ canonical l ↔ e.1 < e.2 ∧ Nb l.toFinset e.1 e.2 := by
  have all : e ∈ pairs := (by decide +kernel : ∀ a : Edge, a ∈ pairs) e
  simp [canonical,all]

theorem canonical_nodup (l : List Edge) : (canonical l).Nodup :=
  (by decide +kernel : pairs.Nodup).filter _

def ends (ms : List Edge) := ms.flatMap fun e => [e.1,e.2]

def base (l ms : List Edge) := (MarkTable.old l ms).map (Prod.map oldVertex oldVertex)

def contacts (xs : List (Fin 8)) (ns : List Port) : List Arc :=
  (xs.zip ns).map fun (i,j) => (oldVertex i,patchVertex (site j))

def frame (l ms : List Edge) (names : List Port) : List Arc :=
  base l ms ++ inner.map (Prod.map patchVertex patchVertex) ++ contacts (ends ms) names

private theorem pack_append (a b : List Arc) : pack (a++b) = pack a ||| pack b := by
  induction a with
  | nil => simp [pack]
  | cons x xs ih => simp only [List.cons_append,pack,ih,Nat.or_assoc]

theorem frame_pack (l ms : List Edge) (ns : List Port) : pack (frame l ms ns) =
    (pack (base l ms) ||| pack (inner.map (Prod.map patchVertex patchVertex))) ||| pack (contacts (ends ms) ns) := by
  simp only [frame,pack_append]

theorem base_subset (l ms : List Edge) (names : List Port) : (base l ms).toFinset ⊆ (frame l ms names).toFinset := by
  intro e he
  exact List.mem_toFinset.2 (List.mem_append_left _ (List.mem_append_left _ (List.mem_toFinset.1 he)))

def choices : ℕ → List (List Port)
  | 0 => [[]]
  | n+1 => (choices n).flatMap fun tail => ((List.finRange 6).filter fun i => i ∉ tail).map fun i => i::tail

theorem mem_choices {xs : List Port} (nd : xs.Nodup) : xs ∈ choices xs.length := by
  induction xs with
  | nil => simp [choices]
  | cons h t ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.1 nd
    exact List.mem_flatMap.2 ⟨t,ih tail,List.mem_map.2 ⟨h,by simp [fresh],rfl⟩⟩

def rows (l : List Edge) := (List.range 4).flatMap fun k => l.sublistsLen k

theorem mem_rows {l ms : List Edge} (sub : ms.Sublist l) (size : ms.length ≤ 3) : ms ∈ rows l :=
  List.mem_flatMap.2 ⟨ms.length,List.mem_range.2 (by omega),List.mem_sublistsLen_self sub⟩

def witnessAt (pool : Array Witness) (word i : ℕ) := pool[(word >>> (16*i))%65536]?.getD default

def rowCheck (pool : Array Witness) (word : ℕ) (l ms : List Edge) : Bool :=
  if (ends ms).Nodup then
    (witnessAt pool word 0).fits (pack (base l ms)) ||
    ((choices (ends ms).length).zipIdx).all fun (ns,i) => (witnessAt pool word i).fits (pack (frame l ms ns))
  else true

theorem row_sound {pool : Array Witness} {word : ℕ} {l ms : List Edge} {ns : List Port}
    (distinct : (ends ms).Nodup) (nd : ns.Nodup) (len : ns.length = (ends ms).length)
    (pass : rowCheck pool word l ms = true) :
    ¬ Girth5 (frame l ms ns).toFinset ∨ ¬ NoSharedPentagon (frame l ms ns).toFinset := by
  simp only [rowCheck,ite_eq_left distinct,Bool.or_eq_true] at pass
  rcases pass with intact | full
  · rcases Witness.conflict _ intact with short | overlap
    · exact Or.inl fun g => short (g.mono (base_subset l ms ns))
    · exact Or.inr fun g => overlap (g.mono (base_subset l ms ns))
  · obtain ⟨j,hj,eq⟩ := List.mem_iff_getElem.1 (len ▸ mem_choices nd)
    have member : (ns,j) ∈ (choices (ends ms).length).zipIdx := by
      rw [List.mem_zipIdx_iff_getElem?]
      exact (List.getElem?_eq_getElem hj).trans (congrArg some eq)
    exact Witness.conflict _ (List.all_eq_true.1 full (ns,j) member)

end Seven.Through.Frame
