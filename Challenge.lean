module

public import Mathlib

/-!
# Oriented subcubic graphs and the Paley tournament on seven vertices

This file states the results of the formal proof in this repository. It imports only Mathlib.
The definitions below are copied unchanged from the proof development (`Draft/Spec.lean`,
`Draft/Lemmas/L02_Paley.lean` and `Draft/Parts/Basic.lean`); only their documentation is longer here.
The companion paper, *Oriented subcubic graphs and the Paley tournament on seven vertices*
(`paper/paper.pdf`), explains the mathematics.

## Objects

An *oriented graph* is a graph in which every edge has one of its two directions, with no loops and
no pairs of opposite arcs. Two encodings are used.

* On the vertex set `Fin n`, an oriented graph is an arc relation `D : Fin n → Fin n → Prop` with
  `IsAsymmetric D`. Its edges are the pairs joined by an arc in either direction (`underlying D`),
  and `valency D v` is the degree of `v`.
* As a finite set of arcs `A : Finset (V × V)` on any type of names. Its vertices are the names
  that meet an arc (`Seven.supp A`); there are no isolated vertices.

`Q = Seven.paley` is the Paley tournament on `ℤ/7`: there is an arc `a → b` exactly when `b - a` is
a nonzero square modulo 7, that is, one of `1, 2, 4`. A *homomorphism to `Q`* (a `Q`-map) sends
every arc to an arc of `Q`. An *oriented `k`-colouring* is a homomorphism to some oriented graph on
`k` vertices; equivalently (`IsDirectedLabelling`), a vertex colouring with `k` colours in which the
ends of every arc have different colours and all arcs between two colour classes point the same way.

## Results

Sopena (J. Graph Theory 25, 1997) conjectured that every connected oriented graph of maximum
degree at most three has an oriented 7-colouring. This remains open in general; the results below
settle it for two classes of graphs and determine exactly which subcubic oriented graphs map to `Q`.

1. `OrientedSubcubic.hom_to_paley_iff` (Theorem 2 of the paper): an oriented graph of maximum
   degree at most three has a homomorphism to `Q` if and only if no subset of its arcs forms a
   member of the explicit list `𝒮` of obstructions (`Seven.Obstruction`).
2. `OrientedSubcubic.cubic_c4c_maps_to_paley` (Theorem 1): every orientation of a cyclically
   4-edge-connected cubic graph with more than eight vertices has a homomorphism to `Q`.
3. `OrientedSubcubic.seven_colouring_three_edge_connected_cubic` (Corollary 5): every orientation
   of a 3-edge-connected cubic graph has an oriented 7-colouring. This is Sopena's conjecture for
   this class.
4. `OrientedSubcubic.seven_colouring_no_triangle_no_K23` (Corollary 4): every orientation of a
   connected graph of maximum degree at most three without triangles and without `K₂,₃` has an
   oriented 7-colouring.

Graphs of maximum degree three with bridges or 2-edge cuts may contain members of `𝒮` and then do not
map to `Q`; whether they always have an oriented 7-colouring is not treated here.

## The list of obstructions

`Seven.Obstruction` is an inductive predicate on arc sets. Its members are

* the *chains* (`Seven.Obstruction.chain`): the union of an arc set that forces its two ends `x, y`
  to get different labels in every `Q`-map and one that forces them to get equal labels, meeting only
  in `x` and `y` (`Seven.Forces`, built from single arcs, directed 2-paths, the transitive `K₄` minus
  an edge, and alternating squares). The transitive `K₄` is the smallest chain;
* the four sporadic oriented graphs of `Seven.sporadic` (two orientations of the prism, one of the
  cubic graph `K₄ ⊕ K₄ ⊕ K₄` of order eight, that is, the prism with one vertex replaced by a
  triangle, and one of the cube), together with their isomorphic copies and their reversals.

Section 3.1 of the paper describes `𝒮` in words: all chains, the transitive `K₄`, and the
orientations of the prism, of `K₄ ⊕ K₄ ⊕ K₄` and of the cube that have no homomorphism to `Q`
(36 of 512, 8 of 4,096 and 48 of 4,096 orientations of these labelled graphs). Comparing
`Seven.Obstruction` with that description is the one step that the formal proof cannot do for the
reader.
-/

@[expose] public section

/-- An arc relation without loops and without pairs of opposite arcs: an oriented graph on `Fin n`.
(`D u u` is excluded because it would make `D u u` and `¬ D u u` both hold.) -/
def IsAsymmetric {n : ℕ} (D : Fin n → Fin n → Prop) : Prop :=
  ∀ u v, D u v → ¬ D v u

/-- The simple graph obtained by forgetting the directions of the arcs: `u` and `v` are adjacent
when `u ≠ v` and there is an arc between them in either direction. -/
def underlying {n : ℕ} (D : Fin n → Fin n → Prop) : SimpleGraph (Fin n) :=
  SimpleGraph.fromRel D

open Classical in
/-- The degree of `v`: the number of vertices joined to `v` by an arc in one of the two directions. -/
noncomputable def valency {n : ℕ} (D : Fin n → Fin n → Prop) (v : Fin n) : ℕ :=
  (Finset.univ.filter fun w => D v w ∨ D w v).card

/-- An oriented colouring of `D` with `k` colours (labels in `Fin k`): the two ends of every arc have
different labels, and all arcs between two given label classes have the same direction (if an arc
goes from label `i` to label `j`, then no arc goes from label `j` to label `i`). Such a labelling is
the same as a homomorphism from `D` to an oriented graph on the `k` labels. -/
def IsDirectedLabelling {n k : ℕ} (D : Fin n → Fin n → Prop) (c : Fin n → Fin k) : Prop :=
  (∀ u v, D u v → c u ≠ c v) ∧
    ∀ u v x y, D u v → D x y → c u = c y → c v ≠ c x

namespace Seven

/-- The Paley tournament `Q` on `ℤ/7`, the quadratic-residue tournament on seven elements:
an arc `a → b` exactly when `b - a ∈ {1, 2, 4}` modulo 7. -/
def paley (a b : Fin 7) : Prop :=
  (b - a).val = 1 ∨ (b - a).val = 2 ∨ (b - a).val = 4

section Def
variable {V W : Type*} [DecidableEq V] [DecidableEq W]

/-- The vertices of the oriented graph given by the arc set `A`: the names that meet an arc. -/
def supp (A : Finset (V × V)) : Finset V := A.image Prod.fst ∪ A.image Prod.snd
/-- The arc set `A` has neither loops nor pairs of opposite arcs. -/
def Oriented (A : Finset (V × V)) : Prop := ∀ u v, (u, v) ∈ A → (v, u) ∉ A
/-- The degree of `v` in the arc set `A`: the number of arcs leaving `v` plus the number of arcs
entering `v`. -/
def deg (A : Finset (V × V)) (v : V) : ℕ := (A.filter fun e => e.1 = v).card + (A.filter fun e => e.2 = v).card
/-- The arcs of `A` with exactly one end in `X` (the edge cut of `X`). -/
def cut (A : Finset (V × V)) (X : Finset V) : Finset (V × V) := A.filter fun e => ¬(e.1 ∈ X ↔ e.2 ∈ X)
/-- `f` is a homomorphism from the arc set `A` to `Q`: every arc `e` of `A` goes to an arc
`f e.1 → f e.2` of `Q`. -/
def QMap (A : Finset (V × V)) (f : V → Fin 7) : Prop := ∀ e ∈ A, paley (f e.1) (f e.2)
/-- The arc set `A` has a homomorphism to `Q`. -/
def Maps (A : Finset (V × V)) : Prop := ∃ f : V → Fin 7, QMap A f
/-- The arc set obtained from a list of arcs `l` by renaming the vertices with `g`. -/
def arcsOf (g : W → V) (l : List (W × W)) : Finset (V × V) := (l.map fun e => (g e.1, g e.2)).toFinset

/-- The four arcs between `{a, a'}` and `{b, b'}`: from `{a, a'}` to `{b, b'}` if `s = true`, and
from `{b, b'}` to `{a, a'}` if `s = false`. -/
def square (s : Bool) (a a' b b' : V) : Finset (V × V) :=
  if s then {(a,b),(a,b'),(a',b),(a',b')} else {(b,a),(b',a),(b,a'),(b',a')}

/-- The building blocks of chains. `Forces false A x y` says that the arc set `A` forces its two
distinguished vertices `x, y` to get different labels under every homomorphism to `Q`;
`Forces true A x y` says that it forces equal labels. The blocks are:
* `alpha`: a single arc `x → y` (different labels);
* `beta`: a directed path `x → z → y` (different labels);
* `gamma`: the transitive `K₄` on `s, x, y, t` minus the edge `xy`, with arcs `s → x`, `s → y`,
  `x → t`, `y → t`, `s → t` (equal labels);
* `square`: two new vertices `b, b'` joined to both ends `a, a'` of a block forcing different labels,
  all four arcs in the same direction (equal labels on `b, b'`);
* `join`: two new vertices `y, y'` attached to the ends `x, x'` of a block forcing equal labels by the
  arcs `x → y` and `y' → x'` (different labels on `y, y'`);
* `swap`: exchanging the roles of `x` and `y`. -/
inductive Forces : Bool → Finset (V × V) → V → V → Prop
  | alpha {x y} (h : x ≠ y) : Forces false {(x,y)} x y
  | beta {x y z} (h : [x,y,z].Nodup) : Forces false {(x,z),(z,y)} x y
  | gamma {x y s t} (h : [x,y,s,t].Nodup) : Forces true {(s,x),(s,y),(x,t),(y,t),(s,t)} x y
  | square (s : Bool) {A a a' b b'} (h : Forces false A a a') (hb : b ∉ supp A) (hb' : b' ∉ supp A) (hn : b ≠ b') :
      Forces true (A ∪ square s a a' b b') b b'
  | join {A x x' y y'} (h : Forces true A x x') (hy : y ∉ supp A) (hy' : y' ∉ supp A) (hn : y ≠ y') :
      Forces false (A ∪ {(x,y),(y',x')}) y y'
  | swap {k A x y} (h : Forces k A x y) : Forces k A y x

/-- The four sporadic obstructions, as arc lists on the names `0, …, 7`: an orientation of the prism
(names `0`–`5`), a second orientation of the prism, an orientation of the cubic graph
`K₄ ⊕ K₄ ⊕ K₄` of order eight (the prism with one vertex replaced by a triangle), and an orientation
of the cube. Together with their isomorphic copies and their reversals they give the sporadic members
of `𝒮`. -/
def sporadic : List (List (Fin 8 × Fin 8)) :=
  [[(0,1),(1,2),(0,2),(4,3),(5,4),(5,3),(3,0),(4,1),(5,2)],
   [(1,0),(1,2),(2,0),(3,4),(5,4),(5,3),(0,3),(4,1),(5,2)],
   [(1,0),(2,0),(2,1),(5,6),(5,7),(6,7),(3,0),(1,4),(4,3),(6,3),(7,4),(5,2)],
   [(1,0),(0,2),(0,4),(1,3),(5,1),(2,3),(6,2),(7,3),(4,5),(6,4),(7,5),(7,6)]]

/-- The list `𝒮` of minimal obstructions to a homomorphism to `Q`, as a predicate on arc sets:
* `chain`: the union of an arc set `A` forcing different labels on `x, y` and an arc set `B` forcing
  equal labels on `x, y`, which meet only in `x` and `y`;
* `sporadic`, `sporadicRev`: a member of `Seven.sporadic`, or its reversal, with its vertices renamed
  by a map `g` that is injective on the names that occur (the two prisms use only the names `0`–`5`). -/
inductive Obstruction : Finset (V × V) → Prop
  | chain {A B x y} (h : Forces false A x y) (k : Forces true B x y) (d : supp A ∩ supp B = {x, y}) :
      Obstruction (A ∪ B)
  | sporadic (l) (hl : l ∈ sporadic) (g : Fin 8 → V) (hg : Set.InjOn g ↑(supp l.toFinset)) :
      Obstruction (arcsOf g l)
  | sporadicRev (l) (hl : l ∈ sporadic) (g : Fin 8 → V) (hg : Set.InjOn g ↑(supp l.toFinset)) :
      Obstruction (arcsOf g (l.map Prod.swap))

/-- The arc set `A` is an orientation of a cyclically 4-edge-connected cubic graph: it is oriented,
every vertex has degree three, every edge cut separating a nonempty proper subset of the vertices has
at least three edges, and every edge cut with at least two vertices on each side has at least four
edges. (For cubic graphs the last two conditions say that the graph is 3-edge-connected and that
every edge cut leaving at least two vertices on each side, in particular every cut separating two
cycles, has at least four edges.) -/
structure C4C (A : Finset (V × V)) : Prop where
  oriented : Oriented A
  cubic : ∀ v ∈ supp A, deg A v = 3
  three : ∀ X ⊂ supp A, X.Nonempty → 3 ≤ (cut A X).card
  four : ∀ X ⊆ supp A, 2 ≤ X.card → X.card + 2 ≤ (supp A).card → 4 ≤ (cut A X).card
end Def

/-- The graph `G` contains `K₂,₃` as a subgraph: two distinct vertices `u, v` with three distinct
common neighbours `a, b, c`. -/
def HasK23 {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ u v a b c, u ≠ v ∧ [a, b, c].Nodup ∧ G.Adj u a ∧ G.Adj u b ∧ G.Adj u c ∧ G.Adj v a ∧ G.Adj v b ∧ G.Adj v c

end Seven

namespace OrientedSubcubic
open Seven

/-- **Theorem 2 (main theorem).** An oriented graph `D` on `Fin n` of maximum degree at most three has
a homomorphism to the Paley tournament `Q` if and only if no subset `S` of its arcs is a member of the
list `𝒮` of obstructions. -/
theorem hom_to_paley_iff {n : ℕ} (D : Fin n → Fin n → Prop) (hD : IsAsymmetric D)
    (h3 : ∀ v, valency D v ≤ 3) :
    (∃ f : Fin n → Fin 7, ∀ u v, D u v → paley (f u) (f v)) ↔
      ¬ ∃ S : Finset (Fin n × Fin n), Obstruction S ∧ ∀ e ∈ S, D e.1 e.2 := by
  sorry

/-- **Theorem 1 (the cubic case).** Every orientation `A` of a cyclically 4-edge-connected cubic graph
with more than eight vertices has a homomorphism to `Q`. (The vertices are natural numbers; this is no
restriction, since any finite oriented graph can be renamed.) -/
theorem cubic_c4c_maps_to_paley (A : Finset (ℕ × ℕ)) (hA : C4C A) (h8 : 8 < (supp A).card) :
    Maps A := by
  sorry

/-- **Corollary 5.** Every orientation `D` of a 3-edge-connected cubic graph has an oriented
7-colouring. This is Sopena's conjecture for 3-edge-connected cubic graphs. -/
theorem seven_colouring_three_edge_connected_cubic {n : ℕ} (D : Fin n → Fin n → Prop)
    (hD : IsAsymmetric D) (h3 : ∀ v, valency D v = 3) (hc : (underlying D).IsEdgeConnected 3) :
    ∃ c : Fin n → Fin 7, IsDirectedLabelling D c := by
  sorry

/-- **Corollary 4.** Every orientation `D` of a connected graph of maximum degree at most three that
contains no triangle and no `K₂,₃` has an oriented 7-colouring. -/
theorem seven_colouring_no_triangle_no_K23 {n : ℕ} (D : Fin n → Fin n → Prop)
    (hD : IsAsymmetric D) (hconn : (underlying D).Connected) (h3 : ∀ v, valency D v ≤ 3)
    (htri : (underlying D).CliqueFree 3) (hK : ¬ HasK23 (underlying D)) :
    ∃ c : Fin n → Fin 7, IsDirectedLabelling D c := by
  sorry

end OrientedSubcubic
