module

public import Draft.Core.WordTrace

@[expose] public section

/-! # Half-open intervals and vertex indices of a finite signed path -/

namespace Seven.PathWord

variable {α : Type*}

def segment (xs : List α) (i j : ℕ) : List α := (xs.drop i).take (j-i)

theorem segment_join (xs : List α) {i j k : ℕ} (lo : i≤j) (hi : j≤k) :
    segment xs i j ++ segment xs j k=segment xs i k := by
  unfold segment
  rw [show k-i=(j-i)+(k-j) by omega,List.take_add,List.drop_drop,show i+(j-i)=j by omega]

theorem segment_single (xs : List α) {i : ℕ} (hi : i<xs.length) : segment xs i (i+1)=[xs[i]] := by
  simpa only [segment,Nat.add_sub_cancel_left,List.get_eq_getElem] using List.take_one_drop_eq_of_lt_length hi

theorem segment_head (xs : List α) {i j : ℕ} (lo : i<j) (hi : j≤xs.length) :
    segment xs i j=xs[i]'(by omega)::segment xs (i+1) j := by
  rw [←segment_join xs (Nat.le_succ i) (by omega : i+1≤j),segment_single xs (by omega)]
  rfl

theorem segment_length (xs : List α) {i j : ℕ} (hi : j≤xs.length) : (segment xs i j).length=j-i := by
  simp only [segment,List.length_take,List.length_drop]
  omega

theorem segment_entry (xs : List α) {i j h : ℕ} (bound : j≤xs.length) (live : h<(segment xs i j).length) :
    (segment xs i j)[h]=xs[i+h]'(by rw [segment_length xs bound] at live; omega) := by
  simp only [segment,List.getElem_take,List.getElem_drop]

theorem segment_all (xs : List α) : segment xs 0 xs.length=xs := by simp [segment]

structure WordChart (path : List (ℕ × Bool)) (last D : ℕ) (v : ℕ → ℕ) (sign : ℕ → Bool) : Prop where
  length : path.length=D
  finish : last=v D
  entry : ∀ i (hi : i<path.length), path[i]=(v i,sign i)

theorem WordChart.head {path : List (ℕ × Bool)} {last D : ℕ} {v : ℕ → ℕ} {s : ℕ → Bool}
    (H : WordChart path last D v s) {i j : ℕ} (lo : i<j) (hi : j≤D) :
    segment path i j=(v i,s i)::segment path (i+1) j := by
  rw [segment_head path lo (H.length.symm ▸ hi),H.entry]

theorem WordChart.order {path : List (ℕ × Bool)} {last D : ℕ} {v : ℕ → ℕ} {s : ℕ → Bool}
    (H : WordChart path last D v s) {i j : ℕ} (bound : j≤D) :
    ∀ h (hi : h<(segment path i j).length), (segment path i j)[h]=(v (i+h),s (i+h)) := by
  intro h hi
  rw [segment_entry path (H.length.symm ▸ bound) hi,H.entry]

theorem WordChart.end_entry {path : List (ℕ × Bool)} {last D : ℕ} {v : ℕ → ℕ} {s : ℕ → Bool}
    (H : WordChart path last D v s) {i j : ℕ} (apart : i<j) (bound : j≤D) :
    let qs := segment path i j
    qs.getLast (List.length_pos_iff.1 (by rw [segment_length path (H.length.symm ▸ bound)]; omega))=
      (v (j-1),s (j-1)) := by
  dsimp only
  rw [List.getLast_eq_getElem,H.order bound,segment_length path (H.length.symm ▸ bound),show i+(j-i-1)=j-1 by omega]

end Seven.PathWord
