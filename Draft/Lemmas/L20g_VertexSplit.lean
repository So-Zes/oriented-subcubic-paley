module

public import Draft.Lemmas.L20a_RestrictSparse

@[expose] public section

namespace Seven

variable {V : Type*} [DecidableEq V]

def vertexArc (v : V) (p : Bool × V) : V × V :=
  if p.1 then (p.2,v) else (v,p.2)

structure VertexSplit (G : SparseInstance V) (v : V) where
  rest : SparseInstance V
  vertexSet : rest.vertices = G.vertices.erase v
  ports : List (Bool × V)
  permutation : G.arcs.Perm (ports.map (vertexArc v) ++ rest.arcs)
  endpoints : ∀ p ∈ ports, p.2 ∈ rest.vertices
  different : (ports.map Prod.snd).Nodup
  length_eq : ports.length = arcDegree G.arcs v

/-- Split off a vertex while retaining each neighbour and the direction of its arc. -/
theorem sparse_vertex_split (G : SparseInstance V) (v : V) (hv : v ∈ G.vertices) :
    Nonempty (VertexSplit G v) := by
  let touches (e : V × V) := decide (e.1 = v ∨ e.2 = v)
  let inc := G.arcs.filter touches
  let port (e : V × V) : Bool × V := if e.2 = v then (true,e.1) else (false,e.2)
  let ps := inc.map port
  obtain ⟨H, hV, hA⟩ := sparse_restriction G (G.vertices.erase v) (Finset.erase_subset v _)
  have facts {e : V × V} (he : e ∈ inc) :
      e ∈ G.arcs ∧ (e.1 = v ∨ e.2 = v) := by
    obtain ⟨ha,hb⟩ := List.mem_filter.mp he
    exact ⟨ha,of_decide_eq_true hb⟩
  have noLoop {e : V × V} (h : e ∈ G.arcs) : e.1 = v → e.2 ≠ v := by
    obtain ⟨a,b⟩ := e
    change a = v → b ≠ v
    intro ha hb
    exact sparse_no_loop G v (by simpa only [ha,hb] using h)
  have away : H.arcs = G.arcs.filter (fun e => !touches e) := by
    rw [hA]
    apply List.filter_congr
    intro e he
    obtain ⟨ha,hb⟩ := G.ends e he
    simp [touches, ha, hb]
  have decode : ps.map (vertexArc v) = inc := by
    change (inc.map port).map (vertexArc v) = inc
    rw [List.map_map]
    calc
      _ = inc.map id := List.map_congr_left fun e he => by
        obtain ⟨_, incl⟩ := facts he
        obtain ⟨a,b⟩ := e
        dsimp at incl
        by_cases hh : b = v
        · simp [port,vertexArc,hh]
        · have ha := incl.resolve_right hh
          simp [port,vertexArc,hh,ha]
      _ = _ := List.map_id _
  have perm : G.arcs.Perm (ps.map (vertexArc v) ++ H.arcs) := by
    rw [away, decode]
    exact (List.filter_append_perm touches G.arcs).symm
  have endpt {p : Bool × V} (hp : p ∈ ps) : p.2 ∈ H.vertices := by
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hp
    obtain ⟨hm, hs⟩ := facts he
    obtain ⟨ha,hb⟩ := G.ends _ hm
    rw [hV]
    by_cases hh : e.2 = v
    · have ne : e.1 ≠ v := fun hx => noLoop hm hx hh
      simpa [port,hh] using Finset.mem_erase.mpr ⟨ne,ha⟩
    · simpa [port,hh] using Finset.mem_erase.mpr ⟨hh,hb⟩
  have degree : ps.length = arcDegree G.arcs v := by
    change (inc.map port).length = _
    rw [List.length_map, ← List.countP_eq_length_filter]
    unfold arcDegree
    have dis (e : V × V) (he : e ∈ G.arcs) : ¬(e.1 = v ∧ e.2 = v) :=
      fun ⟨ha,hb⟩ => noLoop he ha hb
    have counts (es : List (V × V)) (hes : ∀ e ∈ es, ¬(e.1 = v ∧ e.2 = v)) :
        es.countP touches = es.countP (fun e => decide (e.1 = v)) +
          es.countP (fun e => decide (e.2 = v)) := by
      induction es with
      | nil => rfl
      | cons e es ih =>
        have h := hes e (by simp)
        have tail := ih fun p hp => hes p (by simp [hp])
        by_cases ha : e.1 = v <;> by_cases hb : e.2 = v <;>
          simp_all [touches] <;> omega
    exact counts _ dis
  refine ⟨⟨H,hV,ps,perm, fun _ => endpt, ?_, degree⟩⟩
  apply List.nodup_iff_count.mpr
  intro w
  by_cases hmem : w ∈ ps.map Prod.snd
  · obtain ⟨p,hp,hpw⟩ := List.mem_map.mp hmem
    have hw : w ∈ G.vertices := by
      have z := endpt hp
      rw [hV] at z
      exact hpw ▸ (Finset.mem_erase.mp z).2
    have sm := G.sparse {v,w} (Finset.insert_subset hv (Finset.singleton_subset_iff.mpr hw)) (by simp)
    have card : ({v,w} : Finset V).card ≤ 2 := Finset.card_le_two
    unfold cutDeficit at sm
    have small : insideCount G.arcs {v,w} ≤ 1 := by omega
    refine le_trans ?_ small
    unfold insideCount
    rw [perm.countP_eq _, List.countP_append, List.count_eq_countP, List.countP_map (f := Prod.snd),
      List.countP_map (f := vertexArc v)]
    apply Nat.le_add_right_of_le
    apply List.countP_mono_left
    intro z _ hz
    obtain ⟨b,x⟩ := z
    have eq : x = w := beq_iff_eq.mp hz
    cases b <;> simp [vertexArc,eq]
  · simp [List.count_eq_zero_of_not_mem hmem]

end Seven
