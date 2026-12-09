module

public import Draft.Core.InnerSquare
public import Draft.Core.SquareWords

@[expose] public section

/-!
# An interior square in a chain of directed joins

A full alternating square flanked by two intact opposing joins is
reducible if the two preceding ports still have a common neighbour.
Only the arcs of this configuration are required in the full graph.
-/

namespace Seven.InnerSquare
open SquareChain

private def cycleWord (s : Bool) : Fin 4 → Bool := ![s,!s,s,!s]
private def joinWord (r t : Bool) : Fin 4 → Bool := ![!r,t,r,!t]

private theorem read : ∀ (o : Fin 256) (s r t : Bool),
    (∀ i : Fin 4, o.val.testBit i.val = cycleWord s i) →
    (∀ i : Fin 4, o.val.testBit (4+i.val) = joinWord r t i) → alternating o := by decide +kernel

private theorem square_arcs (s : Bool) (u v x y : ℕ) :
    let S := Seven.square s u v x y
    SArc S s u x ∧ SArc S (!s) x v ∧ SArc S s v y ∧ SArc S (!s) y u := by
  cases s <;> simp [Seven.square]

private theorem join_arcs (r : Bool) (a b u v : ℕ) :
    SArc (links r a b u v) r a u ∧ SArc (links r a b u v) (!r) b v := by
  cases r <;> simp [links]

private def corners {u v x y : ℕ} (h : [u,v,x,y].Nodup) : Fin 4 ↪ ℕ :=
  ⟨![u,x,v,y],by intro i j e; fin_cases i <;> fin_cases j <;> simp_all [List.nodup_cons]⟩

private theorem at_corner {u v x y : ℕ} (h : [u,v,x,y].Nodup) {z : ℕ}
    (mem : z ∈ squareVertices (corners h)) : z ∈ [u,v,x,y] := by
  obtain ⟨i,_,rfl⟩ := Finset.mem_map.1 mem
  change (![u,x,v,y] i : ℕ) ∈ [u,v,x,y]
  fin_cases i <;> simp

theorem joined {n G} (failure : CoreFailure n G) (smaller : Stmt.ObstructionTheorem)
    (sound : Stmt.ObstructionNoMap) {u v x y a b p q z : ℕ} (s r t : Bool) (names : [u,v,x,y].Nodup)
    (away : ∀ w ∈ [a,b,p,q,z], w ∉ [u,v,x,y]) (square : Seven.square s u v x y ⊆ G)
    (left : links r a b u v ⊆ G) (right : links t x y p q ⊆ G) (az : Nb G a z) (bz : Nb G b z) : Maps G := by
  let c := corners names
  let outside : Fin 4 → ℕ := ![a,p,b,q]
  have ⟨ux,xv,vy,yu⟩ := square_arcs s u v x y
  have cycle (i : Fin 4) : SArc G (cycleWord s i) (c i) (c (i+1)) := by
    fin_cases i
    · exact ux.mono square
    · exact xv.mono square
    · exact vy.mono square
    · exact yu.mono square
  obtain ⟨au,bv⟩ := join_arcs r a b u v
  obtain ⟨xp,yq⟩ := join_arcs t x y p q
  have s₂ : SArc G r v b := by simpa only [Bool.not_not] using (bv.mono left).symm
  have spokes (i : Fin 4) : SArc G (joinWord r t i) (c i) (outside i) := by
    fin_cases i
    · exact (au.mono left).symm
    · exact xp.mono right
    · exact s₂
    · exact yq.mono right
  have exterior {w : ℕ} (h : w ∈ [a,b,p,q,z]) : w ∉ squareVertices c :=
    fun mem => away w h (at_corner names mem)
  have places (i : Fin 4) : outside i ∈ [a,b,p,q,z] := by fin_cases i <;> simp [outside]
  have ten := failure.ten
  have order := failure.order
  obtain ⟨d,o,m⟩ := failure.graph.square_chart (by omega) c fun i => (cycle i).nb
  have position (i : Fin 4) : d i = outside i := by
    have h := (m.stars i _).1 (spokes i).nb
    have out := exterior (places i)
    have inC (j : Fin 4) : c j ∈ squareVertices c := Finset.mem_map.2 ⟨j,Finset.mem_univ _,rfl⟩
    rcases h with prev | next | eq
    · exact (out (prev ▸ inC _)).elim
    · exact (out (next ▸ inC _)).elim
    · exact eq.symm
  have orient := read o s r t
    (fun i => (m.cycle i).trans ((cycle i).eq_dir failure.graph.oriented).symm)
    (fun i => by rw [m.spokes,position]; exact ((spokes i).eq_dir failure.graph.oriented).symm)
  apply maps m failure smaller sound orient (w:=z)
  · rw [position]
    exact nb_del.2 ⟨az,exterior (places 0),exterior (by simp)⟩
  · rw [position]
    exact nb_del.2 ⟨bz,exterior (places 2),exterior (by simp)⟩

end Seven.InnerSquare
