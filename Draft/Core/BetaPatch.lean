module

public import Draft.Core.BetaSlots
public import Draft.Core.BetaPlace

@[expose] public section

/-!
# Restoring the named beta patch and the adjacent square

The two tips of the beta patch have unique outward neighbours. A tip at
an unused square port is glued to its square corner. Every other tip
uses the boundary colour of its actual outward neighbour.
-/

namespace Seven.BetaChart
open SquareMasks

variable {G : Finset (ℕ × ℕ)} {X : Finset ℕ} {a b : ℕ}

noncomputable def View.paint (m : View G X a b) (f : ℕ → Fin 7) (col : Fin 6 → Fin 7) (v : ℕ) : Fin 7 := by
  classical
  exact if h : ∃ k, m.names k = v then col h.choose else f v

theorem View.paint_site (m : View G X a b) (f : ℕ → Fin 7) (col : Fin 6 → Fin 7) (k : Fin 6) :
    m.paint f col (m.names k) = col k := by
  have h : ∃ j, m.names j = m.names k := ⟨k,rfl⟩
  simp only [View.paint,dite_eq_left h,m.names.injective h.choose_spec]

theorem View.paint_old (m : View G X a b) (f : ℕ → Fin 7) (col : Fin 6 → Fin 7) {v : ℕ}
    (away : v ∉ range m.names) : m.paint f col v = f v := by
  exact dite_eq_right (fun h => away (mem_range.2 h))

theorem View.patch (m : View G X a b) {f : ℕ → Fin 7} (map : QMap (del G (X ∪ range m.names)) f)
    {col : Fin 6 → Fin 7} (coreMap : QMap (core m.p m.q).toFinset col)
    (guard : ∀ j v, v ∉ range m.names → v ∉ X → ∀ t, SArc G t (m.names j) v →
      incident t (col j) (f v)) : QMap (del G X) (m.paint f col) := by
  have old : QMap (del (del G X) (range m.names)) f := by rwa [del_del]
  have sub : Disjoint (range m.names) X := Finset.disjoint_left.2 fun v hv =>
    (Finset.mem_sdiff.1 (m.outside hv)).2
  have inn : QMap (inside (del G X) (range m.names)) (m.paint f col) := by
    rw [inside_del_of_disjoint sub,m.inner,arcsOf_eq_ren,qmap_ren]
    have eq : m.paint f col ∘ m.names = col := funext (m.paint_site f col)
    rwa [eq]
  have patched := old.patch inn (fun v hv w hw t arc => by
    obtain ⟨j,rfl⟩ := mem_range.1 hv
    rw [m.paint_site]
    obtain ⟨arc,_,away⟩ := sarc_del.1 arc
    exact guard j w hw away t arc)
  convert patched using 1
  funext v
  by_cases inside : v ∈ range m.names
  · simp only [inside,↓reduceIte]
  · simp only [inside,↓reduceIte,m.paint_old f col inside]

def tip (b : Bool) : Fin 6 := if b then 4 else 5

private theorem onCorner (c : Fin 4 ↪ ℕ) (k : Fin 4) : c k ∈ squareVertices c :=
  Finset.mem_map.2 ⟨k,Finset.mem_univ _,rfl⟩

private theorem spoke {c s : Fin 4 ↪ ℕ} {o : Fin 256} (sq : SquareChart G c s o) (j : Fin 4) :
    Nb G (s j) (c j) := ((sq.stars j _).2 (Or.inr (Or.inr rfl))).symm

private theorem View.corner_away {c : Fin 4 ↪ ℕ} (m : View G (squareVertices c) a b) (j : Fin 4) :
    c j ∉ range m.names := by
  intro h
  exact (Finset.mem_sdiff.1 (m.outside h)).2 (onCorner c j)

def View.slot (m : View G X a b) (v : ℕ) : Option Bool :=
  if v = m.names 4 then some true else if v = m.names 5 then some false else none

theorem View.slot_eq (m : View G X a b) (v : ℕ) (d : Bool) :
    m.slot v = some d ↔ v = m.names (tip d) := by
  have ne : m.names 4 ≠ m.names 5 := m.names.injective.ne (by decide +kernel)
  cases d <;> simp [View.slot,tip]
  grind

private theorem View.port_out {c s : Fin 4 ↪ ℕ} {o : Fin 256} {i j : Fin 4}
    (m : View G (squareVertices c) (s i) (s j)) (sq : SquareChart G c s o) (cubic : C4C G)
    (k : Fin 4) (ki : k≠i) (kj : k≠j) (free : m.slot (s k) = none) : s k ∉ range m.names := by
  rintro h
  obtain ⟨u,hu⟩ := mem_range.1 h
  have nb : Nb G (m.names u) (c k) := hu ▸ spoke sq k
  fin_cases u
  · exact ki (s.injective (hu.symm.trans m.left))
  · exact kj (s.injective (hu.symm.trans m.right))
  · exact m.corner_away k (m.no_outer cubic (Or.inl rfl) nb)
  · exact m.corner_away k (m.no_outer cubic (Or.inr rfl) nb)
  · have hit := (m.slot_eq (s k) true).2 hu.symm
    simp [free] at hit
  · have hit := (m.slot_eq (s k) false).2 hu.symm
    simp [free] at hit

private theorem View.port_paint {c s : Fin 4 ↪ ℕ} {o : Fin 256} {i j : Fin 4}
    (m : View G (squareVertices c) (s i) (s j)) (sq : SquareChart G c s o) (cubic : C4C G)
    (k : Fin 4) (ki : k≠i) (kj : k≠j) (f : ℕ → Fin 7) (p q u v z w : Fin 7) :
    m.paint f ![p,q,u,v,z,w] (s k) = portColour (m.slot (s k)) (f (s k)) z w := by
  cases h : m.slot (s k) with
  | none => exact m.paint_old _ _ (m.port_out sq cubic k ki kj h)
  | some d =>
    rw [(m.slot_eq _ _).1 h,m.paint_site]
    cases d <;> rfl

private theorem Key.positions (e : Key) (good : e.facts) :
    e.k ≠ e.i ∧ e.k ≠ e.j ∧ e.l ≠ e.i ∧ e.l ≠ e.j ∧ e.k ≠ e.l ∧ ∀ x, x=e.i ∨ x=e.j ∨ x=e.k ∨ x=e.l := by
  have all : ∀ i j k l : Fin 4, [i,j,k,l].Nodup →
      k ≠ i ∧ k ≠ j ∧ l ≠ i ∧ l ≠ j ∧ k ≠ l ∧ ∀ x, x=i ∨ x=j ∨ x=k ∨ x=l := by decide +kernel
  exact all _ _ _ _ good.1

theorem View.maps (e : Key) (good : e.facts) {c s : Fin 4 ↪ ℕ}
    (m : View G (squareVertices c) (s e.i) (s e.j)) (sq : SquareChart G c s e.o) (h : C4C G) : Maps G := by
  obtain ⟨ki,kj,li,lj,kl,all⟩ := e.positions good
  have ij : e.i ≠ e.j := by
    have names := good.1
    simp only [List.nodup_cons,List.mem_cons,not_or] at names
    exact names.1.1
  have tips (d : Bool) : ∃ v, v ∉ range m.names ∧ Nb G (m.names (tip d)) v :=
    m.one_outer h (tip d) (by cases d <;> decide +kernel)
  choose outer out nb using tips
  let direction := fun d => dir G (m.names (tip d)) (outer d)
  obtain ⟨f,map⟩ := h.maps_del (X:=squareVertices c ∪ range m.names)
    ⟨c 0,Finset.mem_union_left _ (onCorner c 0),sq.subset (onCorner c 0)⟩
  have apart d (left : m.slot (s e.k) = some d) (right : m.slot (s e.l) = some d) : False :=
    kl (s.injective (((m.slot_eq _ _).1 left).trans ((m.slot_eq _ _).1 right).symm))
  obtain ⟨p,q,u,v,z,w,a,core,guards,fit⟩ :=
    e.place good m.p m.q (m.slot (s e.k)) (m.slot (s e.l)) apart (f (s e.k)) (f (s e.l)) direction (f ∘ outer)
  let colours : Fin 6 → Fin 7 := ![p,q,u,v,z,w]
  have tipCol (d : Bool) : colours (tip d) = sel d z w := by cases d <;> rfl
  have border d (old : outer d ∉ squareVertices c) (index : Fin 4) :
      m.slot (s index) ≠ some d := by
    intro atTip
    have adj : Nb G (m.names (tip d)) (c index) := ((m.slot_eq _ d).1 atTip) ▸ spoke sq index
    have eq := m.outer_unique h (out d) (m.corner_away index) (nb d) adj
    exact old (eq ▸ onCorner c index)
  have safe (d : Bool) (w' : ℕ) (ow : w' ∉ range m.names) (oy : w' ∉ squareVertices c) (t : Bool)
      (edge : SArc G t (m.names (tip d)) w') : incident t (colours (tip d)) (f w') := by
    obtain rfl : w' = outer d := m.outer_unique h ow (out d) edge.nb (nb d)
    rw [tipCol,edge.eq_dir h.oriented]
    exact guards d (border d oy e.k) (border d oy e.l)
  have patch := m.patch map (col:=colours) core.map (fun index y oy away t edge => by
    fin_cases index
    · have adj : Nb G (m.names 0) (c e.i) := by rw [m.left]; exact spoke sq e.i
      have eq := m.outer_unique h oy (m.corner_away e.i) edge.nb adj
      exact (away (eq ▸ onCorner c e.i)).elim
    · have adj : Nb G (m.names 1) (c e.j) := by rw [m.right]; exact spoke sq e.j
      have eq := m.outer_unique h oy (m.corner_away e.j) edge.nb adj
      exact (away (eq ▸ onCorner c e.j)).elim
    · exact (oy (m.no_outer h (Or.inl rfl) edge.nb)).elim
    · exact (oy (m.no_outer h (Or.inr rfl) edge.nb)).elim
    · exact safe true y oy away t edge
    · exact safe false y oy away t edge)
  apply sq.maps_fit h.oriented patch (a:=a)
  have boundary : m.paint f colours ∘ s = label e.i e.j e.k p q
      (portColour (m.slot (s e.k)) (f (s e.k)) z w) (portColour (m.slot (s e.l)) (f (s e.l)) z w) := by
    funext index
    rcases all index with rfl | rfl | rfl | rfl
    · simp [Function.comp_apply,← m.left,m.paint_site,label,colours]
    · simp [Function.comp_apply,← m.right,m.paint_site,label,colours,ij.symm]
    · simpa only [Function.comp_apply,label,ite_eq_right ki,ite_eq_right kj,ite_eq_left rfl,ite_true] using
        m.port_paint sq h e.k ki kj f p q u v z w
    · simpa only [Function.comp_apply,label,ite_eq_right li,ite_eq_right lj,ite_eq_right kl.symm] using
        m.port_paint sq h e.l li lj f p q u v z w
  exact boundary ▸ fit

end Seven.BetaChart
