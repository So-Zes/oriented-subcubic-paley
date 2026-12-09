module

public import Draft.Parts.Kernel.RowSplit
public import Draft.Parts.Tables.GateG1_91

@[expose] public section

/-!
# Gate tables of the single clusters, part 92

For each stencil `P i` the words `W i` (colourings of the core, three bits per vertex) cover every normalized
boundary assignment except the indices `B i` (`T i`); `S i` gives a directed request for every sign pattern of the
ports that allows an exceptional index (`plan i`).  Large tables are checked in slices of their leading digits
(`N i_t…`, see `Parts.Kernel.RowSplit`).
-/
namespace Seven.GateG1
open Seven.GateMirror
local notation "ℕ" => Nat
set_option Elab.async false

def W1670_1_46 : List ℕ := [10513, 47962, 5260, 35923, 138062, 211353, 22036, 132877, 103660, 42709, 68262, 211225, 124292, 15393, 60314, 211161, 137806, 11409, 42645, 5708, 80606, 219521, 132621, 124100, 72350, 176770, 35859, 68134, 207257, 176962, 219201, 11665, 5196, 5644, 137998, 166214, 146729, 11281, 60250, 99077, 34517, 207001, 42581, 133966, 42837, 80670, 210969, 103596, 69027, 138126, 59994, 80742, 5836, 197699, 189250, 23569, 103532, 10577, 133646, 120068, 34325, 45146, 219457, 65691, 22929, 68835, 98885, 10385, 206937, 146126, 13449, 189058, 144681]

set_option maxRecDepth 100000 in
theorem N1670_1_46 : Full (radices P1670.kinds) [1, 46] P1670.rules W1670_1_46
    (sliceBad (Slice.size [49, 49, 49]) 46 (sliceBad (Slice.size [49, 49, 49, 49]) 1 B1670)) := by
  decide +kernel


def W1670_1_47 : List ℕ := [47962, 16994, 5260, 35923, 138062, 211353, 132877, 103660, 85411, 68262, 211225, 27146, 15393, 60314, 211161, 137806, 17186, 5708, 85283, 80606, 132621, 72350, 176770, 35859, 68134, 207257, 176962, 19234, 5196, 18978, 5644, 137998, 166214, 146729, 60250, 99077, 85155, 34517, 207001, 133966, 80670, 210969, 103596, 69027, 138126, 85219, 59994, 80742, 5836, 197699, 103532, 27274, 133646, 214411, 107237, 34325, 45146, 65691, 68835, 98885, 17250, 206937, 146126, 13449, 144681]

set_option maxRecDepth 100000 in
theorem N1670_1_47 : Full (radices P1670.kinds) [1, 47] P1670.rules W1670_1_47
    (sliceBad (Slice.size [49, 49, 49]) 47 (sliceBad (Slice.size [49, 49, 49, 49]) 1 B1670)) := by
  decide +kernel


def W1670_1_48 : List ℕ := [10513, 155049, 47962, 16994, 5260, 138062, 119980, 211353, 22036, 132877, 85411, 42709, 211225, 56683, 211161, 137806, 11409, 17186, 42645, 5708, 85283, 80606, 219521, 132621, 72350, 176770, 52331, 207257, 176962, 19234, 120172, 219201, 11665, 5196, 18978, 5644, 137998, 166214, 11281, 99077, 85155, 207001, 118828, 42581, 52651, 120044, 133966, 42837, 80670, 210969, 56491, 138126, 85219, 5836, 197699, 23569, 10577, 133646, 214411, 107237, 120068, 52267, 45146, 219457, 22929, 98885, 17250, 10385, 206937, 151657]

set_option maxRecDepth 100000 in
theorem N1670_1_48 : Full (radices P1670.kinds) [1, 48] P1670.rules W1670_1_48
    (sliceBad (Slice.size [49, 49, 49]) 48 (sliceBad (Slice.size [49, 49, 49, 49]) 1 B1670)) := by
  decide +kernel


set_option maxHeartbeats 4000000 in
theorem N1670_0 : Full (radices P1670.kinds) [0] P1670.rules W1670
    (sliceBad (Slice.size [49, 49, 49, 49]) 0 B1670) :=
  full_of_slices_sub (b := 49) (r := [49, 49, 49]) (fun t => match t with
    | 0 => W1670_0_0
    | 1 => W1670_0_1
    | 2 => W1670_0_2
    | 3 => W1670_0_3
    | 4 => W1670_0_4
    | 5 => W1670_0_5
    | 6 => W1670_0_6
    | 7 => W1670_0_7
    | 8 => W1670_0_8
    | 9 => W1670_0_9
    | 10 => W1670_0_10
    | 11 => W1670_0_11
    | 12 => W1670_0_12
    | 13 => W1670_0_13
    | 14 => W1670_0_14
    | 15 => W1670_0_15
    | 16 => W1670_0_16
    | 17 => W1670_0_17
    | 18 => W1670_0_18
    | 19 => W1670_0_19
    | 20 => W1670_0_20
    | 21 => W1670_0_21
    | 22 => W1670_0_22
    | 23 => W1670_0_23
    | 24 => W1670_0_24
    | 25 => W1670_0_25
    | 26 => W1670_0_26
    | 27 => W1670_0_27
    | 28 => W1670_0_28
    | 29 => W1670_0_29
    | 30 => W1670_0_30
    | 31 => W1670_0_31
    | 32 => W1670_0_32
    | 33 => W1670_0_33
    | 34 => W1670_0_34
    | 35 => W1670_0_35
    | 36 => W1670_0_36
    | 37 => W1670_0_37
    | 38 => W1670_0_38
    | 39 => W1670_0_39
    | 40 => W1670_0_40
    | 41 => W1670_0_41
    | 42 => W1670_0_42
    | 43 => W1670_0_43
    | 44 => W1670_0_44
    | 45 => W1670_0_45
    | 46 => W1670_0_46
    | 47 => W1670_0_47
    | 48 => W1670_0_48
    | _ => [])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) fun t ht =>
    match t, ht with
    | 0, _ => ⟨by decide +kernel, N1670_0_0⟩
    | 1, _ => ⟨by decide +kernel, N1670_0_1⟩
    | 2, _ => ⟨by decide +kernel, N1670_0_2⟩
    | 3, _ => ⟨by decide +kernel, N1670_0_3⟩
    | 4, _ => ⟨by decide +kernel, N1670_0_4⟩
    | 5, _ => ⟨by decide +kernel, N1670_0_5⟩
    | 6, _ => ⟨by decide +kernel, N1670_0_6⟩
    | 7, _ => ⟨by decide +kernel, N1670_0_7⟩
    | 8, _ => ⟨by decide +kernel, N1670_0_8⟩
    | 9, _ => ⟨by decide +kernel, N1670_0_9⟩
    | 10, _ => ⟨by decide +kernel, N1670_0_10⟩
    | 11, _ => ⟨by decide +kernel, N1670_0_11⟩
    | 12, _ => ⟨by decide +kernel, N1670_0_12⟩
    | 13, _ => ⟨by decide +kernel, N1670_0_13⟩
    | 14, _ => ⟨by decide +kernel, N1670_0_14⟩
    | 15, _ => ⟨by decide +kernel, N1670_0_15⟩
    | 16, _ => ⟨by decide +kernel, N1670_0_16⟩
    | 17, _ => ⟨by decide +kernel, N1670_0_17⟩
    | 18, _ => ⟨by decide +kernel, N1670_0_18⟩
    | 19, _ => ⟨by decide +kernel, N1670_0_19⟩
    | 20, _ => ⟨by decide +kernel, N1670_0_20⟩
    | 21, _ => ⟨by decide +kernel, N1670_0_21⟩
    | 22, _ => ⟨by decide +kernel, N1670_0_22⟩
    | 23, _ => ⟨by decide +kernel, N1670_0_23⟩
    | 24, _ => ⟨by decide +kernel, N1670_0_24⟩
    | 25, _ => ⟨by decide +kernel, N1670_0_25⟩
    | 26, _ => ⟨by decide +kernel, N1670_0_26⟩
    | 27, _ => ⟨by decide +kernel, N1670_0_27⟩
    | 28, _ => ⟨by decide +kernel, N1670_0_28⟩
    | 29, _ => ⟨by decide +kernel, N1670_0_29⟩
    | 30, _ => ⟨by decide +kernel, N1670_0_30⟩
    | 31, _ => ⟨by decide +kernel, N1670_0_31⟩
    | 32, _ => ⟨by decide +kernel, N1670_0_32⟩
    | 33, _ => ⟨by decide +kernel, N1670_0_33⟩
    | 34, _ => ⟨by decide +kernel, N1670_0_34⟩
    | 35, _ => ⟨by decide +kernel, N1670_0_35⟩
    | 36, _ => ⟨by decide +kernel, N1670_0_36⟩
    | 37, _ => ⟨by decide +kernel, N1670_0_37⟩
    | 38, _ => ⟨by decide +kernel, N1670_0_38⟩
    | 39, _ => ⟨by decide +kernel, N1670_0_39⟩
    | 40, _ => ⟨by decide +kernel, N1670_0_40⟩
    | 41, _ => ⟨by decide +kernel, N1670_0_41⟩
    | 42, _ => ⟨by decide +kernel, N1670_0_42⟩
    | 43, _ => ⟨by decide +kernel, N1670_0_43⟩
    | 44, _ => ⟨by decide +kernel, N1670_0_44⟩
    | 45, _ => ⟨by decide +kernel, N1670_0_45⟩
    | 46, _ => ⟨by decide +kernel, N1670_0_46⟩
    | 47, _ => ⟨by decide +kernel, N1670_0_47⟩
    | 48, _ => ⟨by decide +kernel, N1670_0_48⟩
    | _ + 49, h => absurd h (by omega)

set_option maxHeartbeats 4000000 in
theorem N1670_1 : Full (radices P1670.kinds) [1] P1670.rules W1670
    (sliceBad (Slice.size [49, 49, 49, 49]) 1 B1670) :=
  full_of_slices_sub (b := 49) (r := [49, 49, 49]) (fun t => match t with
    | 0 => W1670_1_0
    | 1 => W1670_1_1
    | 2 => W1670_1_2
    | 3 => W1670_1_3
    | 4 => W1670_1_4
    | 5 => W1670_1_5
    | 6 => W1670_1_6
    | 7 => W1670_1_7
    | 8 => W1670_1_8
    | 9 => W1670_1_9
    | 10 => W1670_1_10
    | 11 => W1670_1_11
    | 12 => W1670_1_12
    | 13 => W1670_1_13
    | 14 => W1670_1_14
    | 15 => W1670_1_15
    | 16 => W1670_1_16
    | 17 => W1670_1_17
    | 18 => W1670_1_18
    | 19 => W1670_1_19
    | 20 => W1670_1_20
    | 21 => W1670_1_21
    | 22 => W1670_1_22
    | 23 => W1670_1_23
    | 24 => W1670_1_24
    | 25 => W1670_1_25
    | 26 => W1670_1_26
    | 27 => W1670_1_27
    | 28 => W1670_1_28
    | 29 => W1670_1_29
    | 30 => W1670_1_30
    | 31 => W1670_1_31
    | 32 => W1670_1_32
    | 33 => W1670_1_33
    | 34 => W1670_1_34
    | 35 => W1670_1_35
    | 36 => W1670_1_36
    | 37 => W1670_1_37
    | 38 => W1670_1_38
    | 39 => W1670_1_39
    | 40 => W1670_1_40
    | 41 => W1670_1_41
    | 42 => W1670_1_42
    | 43 => W1670_1_43
    | 44 => W1670_1_44
    | 45 => W1670_1_45
    | 46 => W1670_1_46
    | 47 => W1670_1_47
    | 48 => W1670_1_48
    | _ => [])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) fun t ht =>
    match t, ht with
    | 0, _ => ⟨by decide +kernel, N1670_1_0⟩
    | 1, _ => ⟨by decide +kernel, N1670_1_1⟩
    | 2, _ => ⟨by decide +kernel, N1670_1_2⟩
    | 3, _ => ⟨by decide +kernel, N1670_1_3⟩
    | 4, _ => ⟨by decide +kernel, N1670_1_4⟩
    | 5, _ => ⟨by decide +kernel, N1670_1_5⟩
    | 6, _ => ⟨by decide +kernel, N1670_1_6⟩
    | 7, _ => ⟨by decide +kernel, N1670_1_7⟩
    | 8, _ => ⟨by decide +kernel, N1670_1_8⟩
    | 9, _ => ⟨by decide +kernel, N1670_1_9⟩
    | 10, _ => ⟨by decide +kernel, N1670_1_10⟩
    | 11, _ => ⟨by decide +kernel, N1670_1_11⟩
    | 12, _ => ⟨by decide +kernel, N1670_1_12⟩
    | 13, _ => ⟨by decide +kernel, N1670_1_13⟩
    | 14, _ => ⟨by decide +kernel, N1670_1_14⟩
    | 15, _ => ⟨by decide +kernel, N1670_1_15⟩
    | 16, _ => ⟨by decide +kernel, N1670_1_16⟩
    | 17, _ => ⟨by decide +kernel, N1670_1_17⟩
    | 18, _ => ⟨by decide +kernel, N1670_1_18⟩
    | 19, _ => ⟨by decide +kernel, N1670_1_19⟩
    | 20, _ => ⟨by decide +kernel, N1670_1_20⟩
    | 21, _ => ⟨by decide +kernel, N1670_1_21⟩
    | 22, _ => ⟨by decide +kernel, N1670_1_22⟩
    | 23, _ => ⟨by decide +kernel, N1670_1_23⟩
    | 24, _ => ⟨by decide +kernel, N1670_1_24⟩
    | 25, _ => ⟨by decide +kernel, N1670_1_25⟩
    | 26, _ => ⟨by decide +kernel, N1670_1_26⟩
    | 27, _ => ⟨by decide +kernel, N1670_1_27⟩
    | 28, _ => ⟨by decide +kernel, N1670_1_28⟩
    | 29, _ => ⟨by decide +kernel, N1670_1_29⟩
    | 30, _ => ⟨by decide +kernel, N1670_1_30⟩
    | 31, _ => ⟨by decide +kernel, N1670_1_31⟩
    | 32, _ => ⟨by decide +kernel, N1670_1_32⟩
    | 33, _ => ⟨by decide +kernel, N1670_1_33⟩
    | 34, _ => ⟨by decide +kernel, N1670_1_34⟩
    | 35, _ => ⟨by decide +kernel, N1670_1_35⟩
    | 36, _ => ⟨by decide +kernel, N1670_1_36⟩
    | 37, _ => ⟨by decide +kernel, N1670_1_37⟩
    | 38, _ => ⟨by decide +kernel, N1670_1_38⟩
    | 39, _ => ⟨by decide +kernel, N1670_1_39⟩
    | 40, _ => ⟨by decide +kernel, N1670_1_40⟩
    | 41, _ => ⟨by decide +kernel, N1670_1_41⟩
    | 42, _ => ⟨by decide +kernel, N1670_1_42⟩
    | 43, _ => ⟨by decide +kernel, N1670_1_43⟩
    | 44, _ => ⟨by decide +kernel, N1670_1_44⟩
    | 45, _ => ⟨by decide +kernel, N1670_1_45⟩
    | 46, _ => ⟨by decide +kernel, N1670_1_46⟩
    | 47, _ => ⟨by decide +kernel, N1670_1_47⟩
    | 48, _ => ⟨by decide +kernel, N1670_1_48⟩
    | _ + 49, h => absurd h (by omega)

set_option maxHeartbeats 4000000 in
theorem N1670 : Full (radices P1670.kinds) [] P1670.rules W1670
    B1670 :=
  full_of_slices (b := 2) (r := [49, 49, 49, 49])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) fun t ht =>
    match t, ht with
    | 0, _ => N1670_0
    | 1, _ => N1670_1
    | _ + 2, h => absurd h (by omega)

theorem T1670 : coverage (radices P1670.kinds) P1670.rules W1670 ||| exceptions B1670 = Slice.ones (radices P1670.kinds) :=
  (full_iff _ _ _ _).2 N1670

/-- K33_1: 5 marks, 0 runs, 76832 normalized boundary assignments -/
def P1671 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(0, 3), (0, 4), (1, 3), (4, 1), (5, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([] : List (ℕ × ℕ)) then .run else .direct⟩

def W1671 : List ℕ := [177670, 676, 215131, 40149, 153009, 134221, 222401, 74470, 168598, 89011, 99629, 185910, 158829, 39258, 223771, 70388, 186770, 215115, 55955, 125989, 206017, 113709, 219675, 79654, 111428, 137070, 198747, 1289, 92699, 18514, 185878, 223755]

def B1671 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1671 : coverage (radices P1671.kinds) P1671.rules W1671 ||| exceptions B1671 = Slice.ones (radices P1671.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 5 marks, 0 runs, 76832 normalized boundary assignments -/
def P1672 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(0, 3), (0, 4), (1, 3), (5, 1), (4, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([] : List (ℕ × ℕ)) then .run else .direct⟩

def W1672 : List ℕ := [125957, 36053, 164502, 70366, 153009, 40149, 111877, 47466, 178562, 206041, 182706, 676, 158797, 222401, 145262, 76707, 223771, 185910, 74486, 136046, 13609, 150637, 21140, 74468, 134229, 67366, 76187, 38125, 84915, 113709, 35155]

def B1672 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1672 : coverage (radices P1672.kinds) P1672.rules W1672 ||| exceptions B1672 = Slice.ones (radices P1672.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 5 marks, 0 runs, 76832 normalized boundary assignments -/
def P1673 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(0, 3), (0, 4), (1, 3), (5, 1), (5, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([] : List (ℕ × ℕ)) then .run else .direct⟩

def W1673 : List ℕ := [177670, 152961, 67342, 111460, 51562, 158797, 39579, 140721, 74484, 223771, 113709, 76707, 149326, 186770, 18506, 55955, 103276, 185910, 223299, 40149, 70366, 101477, 76187, 222409, 107813, 42205, 79662, 203992, 205081, 185014, 210465, 137046, 219651, 153094, 179200]

def B1673 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1673 : coverage (radices P1673.kinds) P1673.rules W1673 ||| exceptions B1673 = Slice.ones (radices P1673.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 5 marks, 0 runs, 76832 normalized boundary assignments -/
def P1674 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(0, 3), (0, 4), (1, 3), (4, 2), (5, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([] : List (ℕ × ℕ)) then .run else .direct⟩

def W1674 : List ℕ := [111428, 156877, 79654, 206041, 676, 51563, 177670, 101477, 90844, 185910, 153009, 40149, 223771, 39250, 107813, 4756, 89011, 149326, 186754, 67366, 125957, 148905, 18506, 2130, 44253, 1289, 218305, 39579, 84915, 199307, 222409, 219651, 134221, 35155, 113709, 214217]

def B1674 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1674 : coverage (radices P1674.kinds) P1674.rules W1674 ||| exceptions B1674 = Slice.ones (radices P1674.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 5 marks, 0 runs, 76832 normalized boundary assignments -/
def P1675 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(0, 3), (0, 4), (4, 1), (5, 1), (3, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([] : List (ℕ × ℕ)) then .run else .direct⟩

def W1675 : List ℕ := [119300, 58605, 177686, 76707, 136054, 51538, 198747, 222401, 40173, 111877, 78630, 111460, 125997, 88987, 140681, 164534, 215131, 39250, 2130, 209921, 206017, 222409, 103236, 186770, 219659, 101669, 178178, 176646, 156749, 111108, 177718]

def B1675 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1675 : coverage (radices P1675.kinds) P1675.rules W1675 ||| exceptions B1675 = Slice.ones (radices P1675.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 5 marks, 0 runs, 76832 normalized boundary assignments -/
def P1676 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(0, 3), (0, 4), (4, 1), (5, 1), (5, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([] : List (ℕ × ℕ)) then .run else .direct⟩

def W1676 : List ℕ := [177686, 111428, 55699, 150637, 67342, 103268, 18514, 55963, 140685, 144246, 222401, 76187, 223323, 107821, 185910, 90820, 182658, 134253, 177718, 140717, 13609, 21156, 35491, 219659, 215107, 136054, 90852, 51539, 148873, 107781]

def B1676 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1676 : coverage (radices P1676.kinds) P1676.rules W1676 ||| exceptions B1676 = Slice.ones (radices P1676.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 5 marks, 0 runs, 76832 normalized boundary assignments -/
def P1677 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(0, 3), (0, 4), (4, 1), (3, 2), (5, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([] : List (ℕ × ℕ)) then .run else .direct⟩

def W1677 : List ℕ := [119300, 58605, 1289, 47442, 84891, 169622, 182674, 74468, 111428, 219139, 68387, 113709, 35483, 79670, 190530, 219659, 140713, 40173, 190466, 55963, 76707, 107821, 132173, 35989, 17481, 144745, 4772, 74532, 119428, 165462, 206017, 218113]

def B1677 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1677 : coverage (radices P1677.kinds) P1677.rules W1677 ||| exceptions B1677 = Slice.ones (radices P1677.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 5 marks, 0 runs, 76832 normalized boundary assignments -/
def P1678 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(0, 3), (0, 4), (5, 1), (3, 2), (4, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([] : List (ℕ × ℕ)) then .run else .direct⟩

def W1678 : List ℕ := [111428, 219139, 44261, 223771, 88451, 148342, 1289, 2130, 186770, 148905, 39579, 78630, 123396, 38125, 156749, 26714, 676, 111917, 39250, 109605, 218113, 84875, 144198, 219203, 190466, 72411, 222409, 178178, 36053, 66470, 74484, 209921]

def B1678 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1678 : coverage (radices P1678.kinds) P1678.rules W1678 ||| exceptions B1678 = Slice.ones (radices P1678.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 5 marks, 0 runs, 76832 normalized boundary assignments -/
def P1679 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(0, 3), (0, 4), (5, 1), (3, 2), (5, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([] : List (ℕ × ℕ)) then .run else .direct⟩

def W1679 : List ℕ := [176646, 111428, 185878, 38125, 223299, 148873, 676, 1289, 148342, 84875, 190530, 101669, 74484, 113709, 199307, 156749, 39250, 76187, 78630, 186770, 13609, 39579, 123909, 170130, 8996, 101477, 214089, 148877, 169622, 67150, 76515, 209921, 219267]

def B1679 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1679 : coverage (radices P1679.kinds) P1679.rules W1679 ||| exceptions B1679 = Slice.ones (radices P1679.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 5 marks, 0 runs, 76832 normalized boundary assignments -/
def P1680 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(0, 3), (0, 4), (5, 1), (4, 2), (5, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([] : List (ℕ × ℕ)) then .run else .direct⟩

def W1680 : List ℕ := [176774, 119428, 76187, 2130, 40149, 113709, 186770, 148342, 67342, 39579, 148873, 74484, 223755, 39250, 75574, 111460, 185910, 219203, 124165, 178562, 59738, 46381, 152246, 218305, 223323, 123716, 84875, 137046, 58565, 111877, 218369, 37037, 25804, 109472, 48173, 34581]

def B1680 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1680 : coverage (radices P1680.kinds) P1680.rules W1680 ||| exceptions B1680 = Slice.ones (radices P1680.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 5 marks, 0 runs, 76832 normalized boundary assignments -/
def P1681 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(0, 3), (5, 0), (1, 3), (4, 1), (4, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([] : List (ℕ × ℕ)) then .run else .direct⟩

def W1681 : List ℕ := [125957, 9481, 79654, 182674, 112962, 70364, 134253, 140725, 51563, 185729, 134221, 168598, 67382, 2723, 223298, 35483, 3157, 107813, 145262, 177670, 60637, 70374, 219659, 222413, 44269, 37724, 145230, 21140, 26698, 125989]

def B1681 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1681 : coverage (radices P1681.kinds) P1681.rules W1681 ||| exceptions B1681 = Slice.ones (radices P1681.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 5 marks, 0 runs, 76832 normalized boundary assignments -/
def P1682 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(0, 3), (5, 0), (1, 3), (4, 1), (5, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([] : List (ℕ × ℕ)) then .run else .direct⟩

def W1682 : List ℕ := [177670, 223322, 4772, 134221, 70366, 140721, 44253, 221892, 18506, 107813, 177686, 145230, 84891, 51539, 219651, 134253, 103236, 79670, 2723, 187059, 222413, 18514, 51562, 678, 88995, 3173, 219659, 37532, 158829, 55955, 74977, 157770, 112134]

def B1682 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1682 : coverage (radices P1682.kinds) P1682.rules W1682 ||| exceptions B1682 = Slice.ones (radices P1682.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 5 marks, 0 runs, 76832 normalized boundary assignments -/
def P1683 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(0, 3), (5, 0), (1, 3), (5, 1), (4, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([] : List (ℕ × ℕ)) then .run else .direct⟩

def W1683 : List ℕ := [169494, 89011, 223322, 44261, 111873, 137070, 123716, 2699, 60637, 35491, 70364, 182706, 222413, 185729, 219651, 140725, 77029, 51562, 2131, 164502, 103276, 26698, 186931, 79654, 59738, 149610, 107813, 47426, 164518, 224461, 678, 219203, 185012, 112174]

def B1683 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1683 : coverage (radices P1683.kinds) P1683.rules W1683 ||| exceptions B1683 = Slice.ones (radices P1683.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 5 marks, 0 runs, 76832 normalized boundary assignments -/
def P1684 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(0, 3), (5, 0), (1, 3), (4, 2), (5, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([] : List (ℕ × ℕ)) then .run else .direct⟩

def W1684 : List ℕ := [111873, 145262, 185012, 3173, 51563, 2723, 219651, 1814, 221892, 123716, 140721, 84915, 79654, 26698, 101477, 186771, 222413, 44253, 77029, 13601, 70364, 165654, 224285, 185729, 21140, 112174, 223298, 150411, 37532, 137070, 156877, 177670, 55955, 176774]

def B1684 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1684 : coverage (radices P1684.kinds) P1684.rules W1684 ||| exceptions B1684 = Slice.ones (radices P1684.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 5 marks, 0 runs, 76832 normalized boundary assignments -/
def P1685 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(0, 3), (5, 0), (4, 1), (5, 1), (3, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([] : List (ℕ × ℕ)) then .run else .direct⟩

def W1685 : List ℕ := [209921, 26714, 103268, 186771, 44269, 145230, 109861, 86964, 134253, 119300, 215131, 140681, 18514, 2723, 38742, 13577, 165526, 140717, 219675, 125997, 35483, 88475, 34963, 79670, 99597, 134229, 125989, 223298, 166563, 3173, 168630, 176646]

def B1685 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1685 : coverage (radices P1685.kinds) P1685.rules W1685 ||| exceptions B1685 = Slice.ones (radices P1685.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 5 marks, 0 runs, 76832 normalized boundary assignments -/
def P1686 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(0, 3), (5, 0), (4, 1), (5, 1), (4, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([] : List (ℕ × ℕ)) then .run else .direct⟩

def W1686 : List ℕ := [169494, 42221, 223322, 111873, 18514, 2723, 77029, 215107, 103236, 86772, 177686, 140713, 109605, 144246, 58565, 215131, 134253, 125989, 88475, 1814, 67342, 184964, 183179, 158829, 107821, 215563, 26706, 103268, 53940, 90820, 9481, 207909]

def B1686 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1686 : coverage (radices P1686.kinds) P1686.rules W1686 ||| exceptions B1686 = Slice.ones (radices P1686.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 5 marks, 0 runs, 76832 normalized boundary assignments -/
def P1687 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(0, 3), (5, 0), (4, 1), (3, 2), (4, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([] : List (ℕ × ℕ)) then .run else .direct⟩

def W1687 : List ℕ := [119300, 158829, 182674, 68515, 111462, 51546, 132942, 218305, 144809, 223322, 36053, 125997, 206025, 88995, 168630, 13577, 169494, 70374, 103236, 215563, 84379, 177718, 111913, 21156, 9481, 178562, 26706, 58605, 38550, 35989, 136054, 219139, 123652]

def B1687 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1687 : coverage (radices P1687.kinds) P1687.rules W1687 ||| exceptions B1687 = Slice.ones (radices P1687.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 5 marks, 0 runs, 76832 normalized boundary assignments -/
def P1688 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(0, 3), (5, 0), (4, 1), (3, 2), (5, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([] : List (ℕ × ℕ)) then .run else .direct⟩

def W1688 : List ℕ := [103236, 178178, 2723, 67382, 140713, 156749, 70374, 88995, 1293, 176646, 223322, 177686, 222405, 55699, 21156, 137078, 190530, 219659, 125989, 111430, 68387, 215627, 60629, 18834, 59610, 184964, 35989, 678, 185729, 107781, 55443]

def B1688 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1688 : coverage (radices P1688.kinds) P1688.rules W1688 ||| exceptions B1688 = Slice.ones (radices P1688.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 5 marks, 0 runs, 76832 normalized boundary assignments -/
def P1689 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(0, 3), (5, 0), (4, 1), (4, 2), (5, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([] : List (ℕ × ℕ)) then .run else .direct⟩

def W1689 : List ℕ := [119428, 2131, 132942, 125997, 140713, 223322, 177686, 150411, 185012, 109605, 206025, 13577, 60629, 4772, 84379, 51539, 168582, 134253, 67382, 215563, 186755, 111873, 168630, 144246, 35483, 124165, 66278, 201412, 136054, 59738, 21220, 107781]

def B1689 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1689 : coverage (radices P1689.kinds) P1689.rules W1689 ||| exceptions B1689 = Slice.ones (radices P1689.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 5 marks, 0 runs, 76832 normalized boundary assignments -/
def P1690 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(0, 3), (5, 0), (5, 1), (3, 2), (4, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([] : List (ℕ × ℕ)) then .run else .direct⟩

def W1690 : List ℕ := [209921, 132942, 186755, 185012, 26714, 218305, 44261, 2699, 144745, 109605, 68387, 223298, 134229, 144809, 55443, 176774, 119300, 109861, 215563, 1814, 219203, 91341, 109925, 86772, 38742, 1293, 154003, 185268, 78630, 123909, 169494, 3173, 165526, 199371, 178178, 178306]

def B1690 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1690 : coverage (radices P1690.kinds) P1690.rules W1690 ||| exceptions B1690 = Slice.ones (radices P1690.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 5 marks, 0 runs, 76832 normalized boundary assignments -/
def P1691 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(0, 3), (1, 3), (4, 1), (4, 2), (5, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([] : List (ℕ × ℕ)) then .run else .direct⟩

def W1691 : List ℕ := [9481, 125957, 164534, 88995, 51546, 168598, 103268, 60629, 206017, 182658, 145262, 134221, 84403, 144809, 47466, 168630, 107813, 215115, 215131, 67382, 177686, 35483, 21156, 36053, 190530, 84915, 177670, 109613, 125989, 134253, 79670, 26698]

def B1691 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1691 : coverage (radices P1691.kinds) P1691.rules W1691 ||| exceptions B1691 = Slice.ones (radices P1691.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 5 marks, 0 runs, 76832 normalized boundary assignments -/
def P1692 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(0, 3), (1, 3), (5, 1), (4, 2), (5, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([] : List (ℕ × ℕ)) then .run else .direct⟩

def W1692 : List ℕ := [206041, 144809, 47466, 101477, 169494, 84915, 123716, 67342, 132493, 13609, 219651, 44253, 182706, 190530, 132942, 70364, 107813, 198739, 215115, 119428, 199307, 99597, 89011, 44261, 134229, 140721, 109605, 144238, 215403, 18506, 117096, 86772, 22289, 56339, 9441, 171024]

def B1692 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1692 : coverage (radices P1692.kinds) P1692.rules W1692 ||| exceptions B1692 = Slice.ones (radices P1692.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 5 marks, 0 runs, 76832 normalized boundary assignments -/
def P1693 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(0, 3), (4, 1), (5, 1), (3, 2), (4, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([] : List (ℕ × ℕ)) then .run else .direct⟩

def W1693 : List ℕ := [9481, 35155, 123716, 21156, 70388, 137046, 55443, 144809, 36053, 177718, 35483, 84875, 168630, 168582, 58605, 134253, 99597, 21172, 136054, 88475, 125989, 182658, 51546, 103268, 13609, 178562, 107821, 182674, 209921, 26714, 152961]

def B1693 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1693 : coverage (radices P1693.kinds) P1693.rules W1693 ||| exceptions B1693 = Slice.ones (radices P1693.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 5 marks, 0 runs, 76832 normalized boundary assignments -/
def P1694 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(0, 3), (4, 1), (5, 1), (3, 2), (5, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([] : List (ℕ × ℕ)) then .run else .direct⟩

def W1694 : List ℕ := [206017, 123396, 84891, 103268, 9481, 190530, 55699, 132686, 78630, 209921, 58605, 177686, 21156, 182674, 103236, 35491, 70388, 84875, 210177, 137046, 109861, 199307, 67382, 198747, 140713, 144246, 21172, 215131, 55963, 169622, 26714, 144745, 9449]

def B1694 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1694 : coverage (radices P1694.kinds) P1694.rules W1694 ||| exceptions B1694 = Slice.ones (radices P1694.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 5 marks, 0 runs, 76832 normalized boundary assignments -/
def P1695 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(0, 3), (4, 1), (5, 1), (4, 2), (5, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([] : List (ℕ × ℕ)) then .run else .direct⟩

def W1695 : List ℕ := [206017, 55699, 4772, 123716, 84379, 9481, 67382, 182658, 134229, 218305, 109605, 78694, 35491, 58605, 168630, 134253, 137046, 219659, 26714, 47426, 119428, 177686, 140681, 215131, 210185, 88603, 125989, 26706, 21156, 21705]

def B1695 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1695 : coverage (radices P1695.kinds) P1695.rules W1695 ||| exceptions B1695 = Slice.ones (radices P1695.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 4 marks, 1 runs, 268912 normalized boundary assignments -/
def P1696 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(0, 4), (1, 3), (4, 1), (5, 1)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(0, 3)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1696 : List ℕ := [2132, 185730, 144198, 205529, 88475, 38125, 148877, 84403, 27722, 144246, 42205, 13610, 164518, 26716, 221889, 206017, 181682, 40146, 218635, 51563, 76708, 70366, 3170, 220177, 88452, 21169, 215128, 111917, 141721, 198739, 79110, 23188, 112964, 201408, 67363, 21153, 223296, 198747, 38122, 3153, 58074, 125453, 182658, 72926, 77030, 104300, 178722, 164534, 51051, 173494]

def B1696 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1696 : coverage (radices P1696.kinds) P1696.rules W1696 ||| exceptions B1696 = Slice.ones (radices P1696.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 4 marks, 1 runs, 268912 normalized boundary assignments -/
def P1697 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(0, 4), (1, 3), (4, 1), (4, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(0, 3)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1697 : List ℕ := [26700, 184966, 51539, 111917, 136054, 21153, 88475, 3170, 38125, 221889, 164534, 40146, 1290, 215107, 104812, 10017, 177538, 205529, 181680, 26708, 144246, 1812, 144238, 58589, 140721, 125476, 35477, 51562, 218635, 174512, 15458, 171030, 210441, 107813, 86772, 103236, 179222, 84379, 87476, 13578, 115520, 38122, 223320, 23633, 198731, 66275, 58202, 111877, 183216, 19529]

def B1697 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1697 : coverage (radices P1697.kinds) P1697.rules W1697 ||| exceptions B1697 = Slice.ones (radices P1697.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 4 marks, 1 runs, 268912 normalized boundary assignments -/
def P1698 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(0, 4), (1, 3), (4, 1), (5, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(0, 3)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1698 : List ℕ := [2132, 215115, 217729, 107821, 74470, 148342, 46378, 58589, 27722, 51563, 209729, 26708, 177410, 6804, 205529, 99629, 198747, 218635, 17802, 88499, 88988, 58605, 21153, 68710, 104812, 21137, 206041, 40146, 166998, 1290, 13602, 124996, 168624, 39259, 75571, 35477, 136046, 76708, 121380, 2722, 221891, 145769, 181632, 673, 185014, 109477, 26700, 153137, 39579, 150409]

def B1698 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1698 : coverage (radices P1698.kinds) P1698.rules W1698 ||| exceptions B1698 = Slice.ones (radices P1698.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 4 marks, 1 runs, 268912 normalized boundary assignments -/
def P1699 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(0, 4), (1, 3), (5, 1), (4, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(0, 3)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1699 : List ℕ := [26700, 148909, 39251, 217793, 74486, 177538, 140725, 19530, 70366, 51563, 144198, 88451, 12961, 22612, 58565, 149321, 198731, 26380, 6804, 111456, 141745, 35477, 120372, 191002, 38125, 76187, 212009, 47466, 11361, 124428, 133205, 164518, 223296, 27276, 99597, 205528, 51051, 72926, 39250, 45930, 145257, 9505, 223321, 183218, 149621, 2698, 164502, 121348, 203288, 9521, 67363, 58074]

def B1699 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1699 : coverage (radices P1699.kinds) P1699.rules W1699 ||| exceptions B1699 = Slice.ones (radices P1699.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 4 marks, 1 runs, 268912 normalized boundary assignments -/
def P1700 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(0, 4), (1, 3), (5, 1), (5, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(0, 3)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1700 : List ℕ := [198731, 217729, 140725, 74486, 177410, 104812, 21169, 148909, 184966, 13610, 76187, 205529, 124996, 19530, 109477, 198739, 111877, 58589, 26716, 70366, 181682, 10017, 91332, 144198, 172784, 120340, 13153, 187410, 185728, 2132, 47466, 153137, 5972, 19562, 111912, 79150, 148873, 134222, 88452, 45890, 146473, 222731, 76700, 66830, 51563, 142261, 177670, 2124, 220161, 25801]

def B1700 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1700 : coverage (radices P1700.kinds) P1700.rules W1700 ||| exceptions B1700 = Slice.ones (radices P1700.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 4 marks, 1 runs, 268912 normalized boundary assignments -/
def P1701 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(0, 4), (1, 3), (4, 2), (5, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(0, 3)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1701 : List ℕ := [112964, 50410, 55699, 124165, 673, 217793, 104812, 177538, 223299, 185014, 181680, 10017, 78694, 39581, 113188, 140145, 67363, 75572, 60634, 150638, 70876, 35477, 51051, 190978, 209729, 205528, 88500, 39578, 140725, 117096, 19530, 76187, 68710, 676, 134222, 25802, 174512, 51562, 211969, 152241, 70366, 145262, 72220, 153137, 158221, 145769, 4756, 191490, 153009, 75166, 119424]

def B1701 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1701 : coverage (radices P1701.kinds) P1701.rules W1701 ||| exceptions B1701 = Slice.ones (radices P1701.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 4 marks, 1 runs, 268912 normalized boundary assignments -/
def P1702 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(0, 4), (4, 1), (5, 1), (3, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(0, 3)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1702 : List ℕ := [120836, 148337, 176646, 34963, 156749, 46442, 673, 123909, 144241, 198747, 164534, 58562, 76188, 88451, 13610, 217601, 144198, 17482, 142237, 70374, 88988, 51539, 26188, 168630, 206016, 107821, 22673, 107296, 181170, 179222, 104788, 125452, 141233, 1804, 51059, 101157, 215128, 214088, 6292, 53891, 52586, 39261, 190986, 79668, 124932, 206025, 211464]

def B1702 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1702 : coverage (radices P1702.kinds) P1702.rules W1702 ||| exceptions B1702 = Slice.ones (radices P1702.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 4 marks, 1 runs, 268912 normalized boundary assignments -/
def P1703 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(0, 4), (4, 1), (5, 1), (4, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(0, 3)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1703 : List ℕ := [2132, 176774, 217793, 26716, 51547, 132493, 13610, 88451, 148342, 223299, 38125, 205537, 13578, 140685, 70374, 26708, 107821, 218633, 144241, 674, 187414, 181634, 51539, 205504, 27276, 164534, 210441, 39578, 99629, 88475, 1290, 150633, 113188, 198739, 86772, 9993, 168576, 58605, 103724, 115568, 75572, 23633, 181640, 177718, 185014, 104772, 107789, 33445, 79148, 120372, 212001]

def B1703 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1703 : coverage (radices P1703.kinds) P1703.rules W1703 ||| exceptions B1703 = Slice.ones (radices P1703.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 4 marks, 1 runs, 268912 normalized boundary assignments -/
def P1704 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(0, 4), (4, 1), (5, 1), (5, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(0, 3)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1704 : List ℕ := [215107, 38122, 164534, 121220, 13153, 140685, 168582, 76187, 1290, 75572, 13578, 152241, 198739, 58605, 92252, 107821, 205505, 104772, 70374, 58562, 115568, 104784, 673, 218633, 80934, 136054, 120340, 172784, 50034, 99597, 76708, 53939, 133205, 39251, 144198, 185728, 198747, 148337, 17802, 221889, 104788, 84059, 179234, 70372, 209729, 150637, 92700, 112960, 189960]

def B1704 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1704 : coverage (radices P1704.kinds) P1704.rules W1704 ||| exceptions B1704 = Slice.ones (radices P1704.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 4 marks, 1 runs, 268912 normalized boundary assignments -/
def P1705 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(0, 4), (4, 1), (3, 2), (4, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(0, 3)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1705 : List ℕ := [17482, 66278, 13089, 76187, 123909, 120836, 132493, 148342, 205505, 76188, 25866, 219203, 188930, 35155, 111917, 223296, 185014, 177538, 125476, 42221, 22673, 168582, 149361, 144246, 215131, 170384, 6292, 152969, 209409, 72934, 1804, 46442, 11553, 51539, 103720, 22164, 107296, 210945, 3169, 60653, 133709, 70390, 3156, 86963, 2698, 38125, 60650, 132174, 142221]

def B1705 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1705 : coverage (radices P1705.kinds) P1705.rules W1705 ||| exceptions B1705 = Slice.ones (radices P1705.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 4 marks, 1 runs, 268912 normalized boundary assignments -/
def P1706 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(0, 4), (4, 1), (3, 2), (5, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(0, 3)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1706 : List ℕ := [120836, 76187, 17482, 13153, 123909, 164534, 140685, 217729, 34963, 70390, 144246, 92252, 145225, 46378, 42221, 674, 88475, 22929, 176646, 113188, 6484, 66339, 132173, 8929, 51547, 182674, 6292, 149361, 125476, 181632, 138606, 144745, 39578, 107776, 124932, 87988, 168582, 75572, 68902, 222731, 120964, 676, 1801, 209729, 223299, 205504, 46122, 215107]

def B1706 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1706 : coverage (radices P1706.kinds) P1706.rules W1706 ||| exceptions B1706 = Slice.ones (radices P1706.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 4 marks, 1 runs, 268912 normalized boundary assignments -/
def P1707 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(0, 4), (4, 1), (4, 2), (5, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(0, 3)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1707 : List ℕ := [168582, 76188, 25866, 132493, 209729, 70374, 51539, 121220, 205505, 13578, 99629, 215131, 185014, 26708, 50410, 218633, 107781, 176774, 2724, 222408, 88475, 148342, 3169, 76187, 189058, 18514, 107360, 217793, 158221, 107821, 35155, 103268, 15458, 115520, 113189, 150633, 109477, 206936, 14097, 210177, 39578, 38125, 140713, 191506, 222409, 132301, 177410, 214216, 70502, 103044, 22610, 35485]

def B1707 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1707 : coverage (radices P1707.kinds) P1707.rules W1707 ||| exceptions B1707 = Slice.ones (radices P1707.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 4 marks, 1 runs, 268912 normalized boundary assignments -/
def P1708 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(0, 4), (5, 1), (3, 2), (4, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(0, 3)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1708 : List ℕ := [144193, 38122, 198739, 164518, 76187, 124165, 21169, 104788, 189442, 26716, 111917, 58565, 22676, 177538, 8993, 112960, 72412, 25674, 74486, 158285, 214603, 148342, 38125, 217601, 214088, 181642, 12962, 76708, 120836, 148905, 174488, 67339, 176642, 88451, 33443, 170128, 152497, 100108, 190466, 167062, 199761, 59741, 75572, 141169, 55507, 72942, 178182, 132174, 40082, 205536]

def B1708 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1708 : coverage (radices P1708.kinds) P1708.rules W1708 ||| exceptions B1708 = Slice.ones (radices P1708.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 4 marks, 1 runs, 268912 normalized boundary assignments -/
def P1709 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(0, 4), (5, 1), (3, 2), (5, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(0, 3)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1709 : List ℕ := [209409, 17482, 88451, 92252, 13153, 148877, 219139, 148342, 189442, 38125, 66342, 22676, 111912, 186768, 124932, 8929, 132174, 176646, 223323, 152241, 103788, 46378, 144193, 189634, 72412, 123909, 39259, 149321, 170128, 113188, 51059, 54803, 17802, 210177, 39578, 214088, 113189, 107296, 190530, 112965, 187414, 74468, 18250, 104276, 202968, 109348, 13090, 150633, 121220, 222400, 218112, 186294]

def B1709 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1709 : coverage (radices P1709.kinds) P1709.rules W1709 ||| exceptions B1709 = Slice.ones (radices P1709.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 4 marks, 1 runs, 268912 normalized boundary assignments -/
def P1710 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(0, 4), (5, 1), (4, 2), (5, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(0, 3)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1710 : List ℕ := [176774, 21169, 72092, 223299, 177538, 66278, 217729, 111917, 125252, 2132, 38122, 35155, 88451, 222408, 148337, 148909, 15458, 219203, 1290, 2129, 187414, 212001, 144198, 107360, 92700, 189058, 46378, 133205, 206937, 109477, 120068, 184966, 75572, 203288, 191002, 1812, 76187, 141725, 33443, 26716, 209729, 132493, 214859, 91332, 111912, 47429, 115568, 172784, 49843, 19562, 214216, 124165, 2697, 152961, 181642]

def B1710 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1710 : coverage (radices P1710.kinds) P1710.rules W1710 ||| exceptions B1710 = Slice.ones (radices P1710.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 4 marks, 1 runs, 268912 normalized boundary assignments -/
def P1711 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(0, 4), (3, 2), (4, 2), (5, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(0, 3)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1711 : List ℕ := [112964, 78630, 140017, 55443, 156749, 17802, 177154, 120836, 76188, 217601, 1290, 184966, 111877, 92252, 22161, 55699, 116072, 221888, 34963, 214088, 123909, 8993, 38122, 209729, 6484, 25674, 133773, 83827, 210177, 189122, 66342, 176646, 172976, 198219, 22676, 176770, 221889, 150633, 43933, 170384, 124164, 38125, 39578, 132169, 221891, 148813, 5908, 149321, 146798]

def B1711 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1711 : coverage (radices P1711.kinds) P1711.rules W1711 ||| exceptions B1711 = Slice.ones (radices P1711.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 4 marks, 1 runs, 268912 normalized boundary assignments -/
def P1712 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(5, 0), (1, 3), (4, 1), (5, 1)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(0, 3)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1712 : List ℕ := [2131, 58586, 148906, 70374, 111425, 104788, 215131, 134222, 70366, 26716, 185009, 140725, 218641, 181632, 99597, 88451, 179218, 51563, 107813, 186772, 14113, 58602, 678, 125452, 58074, 113702, 149363, 74481, 18506, 186771, 113697, 74465, 27722, 215107, 223773, 23180, 184961, 72942, 99629, 168630, 125988, 120332, 40150, 187409, 70892, 67379, 185780, 18546, 211969]

def B1712 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1712 : coverage (radices P1712.kinds) P1712.rules W1712 ||| exceptions B1712 = Slice.ones (radices P1712.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 4 marks, 1 runs, 268912 normalized boundary assignments -/
def P1713 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(5, 0), (1, 3), (4, 1), (4, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(0, 3)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1713 : List ℕ := [26700, 184961, 35155, 70366, 107821, 88476, 111914, 2131, 140685, 111430, 148874, 23188, 14113, 51563, 66278, 223770, 113697, 1293, 177538, 72934, 27722, 74481, 134029, 215104, 217793, 678, 140725, 26708, 86772, 51027, 104812, 187409, 222410, 104768, 76185, 205504, 125476, 67363, 148338, 222405, 180912, 58605, 198731, 113705, 113186, 185908, 144246, 125477, 168628]

def B1713 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1713 : coverage (radices P1713.kinds) P1713.rules W1713 ||| exceptions B1713 = Slice.ones (radices P1713.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 4 marks, 1 runs, 268912 normalized boundary assignments -/
def P1714 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(5, 0), (1, 3), (4, 1), (5, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(0, 3)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1714 : List ℕ := [198731, 58605, 111457, 186772, 136054, 179218, 6484, 184961, 140685, 181634, 113698, 2131, 78694, 10017, 107821, 54803, 111430, 223301, 60634, 181682, 23188, 205529, 121220, 134254, 13578, 51547, 217729, 90844, 1293, 67363, 124996, 113705, 206016, 51539, 75569, 76184, 144246, 27746, 187409, 50602, 142261, 179222, 154505, 72926, 55963, 4772, 125477, 108321, 190532]

def B1714 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1714 : coverage (radices P1714.kinds) P1714.rules W1714 ||| exceptions B1714 = Slice.ones (radices P1714.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 4 marks, 1 runs, 268912 normalized boundary assignments -/
def P1715 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(5, 0), (1, 3), (5, 1), (4, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(0, 3)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1715 : List ℕ := [198731, 176774, 140725, 21169, 107813, 104812, 70366, 125252, 58562, 84403, 10017, 222413, 51563, 148906, 223324, 5908, 186771, 19530, 111457, 113710, 42205, 144198, 120372, 74465, 177538, 38124, 181680, 148336, 217793, 67363, 12961, 134029, 25866, 59738, 111913, 187409, 40150, 113186, 76184, 168592, 142261, 22612, 184964, 60634, 132942, 223325, 107360, 35157, 76705, 141400]

def B1715 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1715 : coverage (radices P1715.kinds) P1715.rules W1715 ||| exceptions B1715 = Slice.ones (radices P1715.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 4 marks, 1 runs, 268912 normalized boundary assignments -/
def P1716 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(5, 0), (1, 3), (5, 1), (5, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(0, 3)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1716 : List ℕ := [198731, 140725, 184961, 111914, 70366, 88500, 104812, 177410, 21169, 222405, 67363, 39260, 209729, 172784, 51563, 205537, 148874, 10017, 124996, 198739, 116136, 59933, 111457, 6804, 76184, 40150, 222410, 164518, 2133, 148336, 136046, 186755, 19530, 13609, 26700, 220177, 133205, 58074, 68710, 87603, 89012, 153985, 222402, 33443, 101029, 72028, 1293, 170648, 3158, 111430, 109477]

def B1716 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1716 : coverage (radices P1716.kinds) P1716.rules W1716 ||| exceptions B1716 = Slice.ones (radices P1716.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 4 marks, 1 runs, 268912 normalized boundary assignments -/
def P1717 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(5, 0), (1, 3), (4, 2), (5, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(0, 3)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1717 : List ℕ := [111425, 42205, 186771, 70366, 148906, 223324, 111914, 168598, 222402, 187409, 140725, 23188, 111462, 84403, 203096, 80934, 205529, 51563, 22612, 124996, 18506, 67363, 92700, 220161, 146478, 72028, 1293, 22289, 38120, 27722, 219203, 142261, 116136, 60634, 34579, 25866, 68710, 113705, 214539, 184964, 201368, 140017, 87603, 6484, 177542, 133773, 171220, 219201, 179206, 222405, 211009]

def B1717 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1717 : coverage (radices P1717.kinds) P1717.rules W1717 ||| exceptions B1717 = Slice.ones (radices P1717.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 4 marks, 1 runs, 268912 normalized boundary assignments -/
def P1718 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(5, 0), (4, 1), (5, 1), (3, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(0, 3)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1718 : List ℕ := [209409, 42221, 189442, 26716, 111462, 186771, 144198, 99629, 88451, 17482, 140685, 124932, 678, 2131, 145265, 141721, 58565, 222410, 164534, 125476, 215128, 88475, 72942, 218633, 5780, 107781, 34963, 168576, 15138, 26188, 136054, 205537, 132173, 119300, 223756, 179218, 51059, 185876, 223773, 219139, 209921, 27746, 22676, 187409, 185907, 113953, 38124, 107776, 177158]

def B1718 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1718 : coverage (radices P1718.kinds) P1718.rules W1718 ||| exceptions B1718 = Slice.ones (radices P1718.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 4 marks, 1 runs, 268912 normalized boundary assignments -/
def P1719 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(5, 0), (4, 1), (5, 1), (4, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(0, 3)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1719 : List ℕ := [215107, 66278, 140145, 164534, 88475, 217793, 13610, 140685, 186755, 42221, 27276, 51539, 107781, 125252, 223324, 222410, 144246, 70374, 186772, 148906, 99629, 50034, 111425, 2131, 58565, 12961, 9993, 121380, 79150, 103232, 182674, 15458, 168624, 144809, 2701, 201408, 26706, 74481, 176770, 60061, 205536, 91341, 223770, 113702, 53940, 185873, 177714, 210441]

def B1719 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1719 : coverage (radices P1719.kinds) P1719.rules W1719 ||| exceptions B1719 = Slice.ones (radices P1719.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 4 marks, 1 runs, 268912 normalized boundary assignments -/
def P1720 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(5, 0), (4, 1), (5, 1), (5, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(0, 3)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1720 : List ℕ := [2131, 104772, 177410, 156877, 205537, 136054, 13610, 152241, 198739, 107821, 164518, 88475, 222410, 209729, 186772, 1293, 13153, 201408, 78694, 53939, 117056, 125476, 179218, 70388, 58605, 133773, 184961, 111874, 223770, 134254, 51539, 92252, 215128, 6484, 76184, 172784, 113697, 144198, 35485, 13578, 75569, 223773, 18514, 33443, 23180, 201440, 26708, 26706, 218633]

def B1720 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1720 : coverage (radices P1720.kinds) P1720.rules W1720 ||| exceptions B1720 = Slice.ones (radices P1720.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 4 marks, 1 runs, 268912 normalized boundary assignments -/
def P1721 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(5, 0), (4, 1), (3, 2), (4, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(0, 3)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1721 : List ℕ := [123909, 186756, 222410, 12961, 51539, 84379, 209409, 25866, 6292, 140685, 184961, 22612, 78630, 50410, 66278, 17482, 219139, 111430, 218633, 34963, 168630, 39252, 222405, 177154, 8993, 179218, 132174, 72604, 59741, 27274, 205504, 223772, 215107, 136054, 134029, 22292, 58605, 70374, 54931, 186753, 156749, 206936, 111458, 103232, 19018, 103424, 120068, 223949]

def B1721 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1721 : coverage (radices P1721.kinds) P1721.rules W1721 ||| exceptions B1721 = Slice.ones (radices P1721.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 4 marks, 1 runs, 268912 normalized boundary assignments -/
def P1722 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(5, 0), (4, 1), (3, 2), (5, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(0, 3)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1722 : List ℕ := [168582, 34963, 156877, 111874, 8929, 111457, 124932, 136054, 22932, 177154, 675, 132173, 179218, 125476, 51539, 88476, 27210, 78630, 209409, 219139, 99629, 181632, 70390, 8993, 103268, 223301, 19538, 35485, 222410, 15649, 141233, 84379, 223770, 115520, 174464, 218633, 140685, 172784, 186769, 25674, 55699, 2131, 184963, 219137, 71540, 111878, 43741, 201408, 123908, 185347]

def B1722 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1722 : coverage (radices P1722.kinds) P1722.rules W1722 ||| exceptions B1722 = Slice.ones (radices P1722.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 4 marks, 1 runs, 268912 normalized boundary assignments -/
def P1723 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(5, 0), (4, 1), (4, 2), (5, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(0, 3)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1723 : List ℕ := [184961, 46378, 140717, 223324, 58605, 121220, 51539, 164534, 111425, 70374, 222410, 215131, 104772, 87603, 27746, 12961, 217729, 181634, 1293, 179218, 132493, 140145, 215107, 107816, 113698, 92700, 107360, 88475, 144246, 38124, 66278, 218633, 146542, 168582, 2131, 99629, 210177, 153137, 23180, 51547, 177538, 201408, 124164, 223757, 120900, 187409, 103268, 178242, 18514, 27276, 201536]

def B1723 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1723 : coverage (radices P1723.kinds) P1723.rules W1723 ||| exceptions B1723 = Slice.ones (radices P1723.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 4 marks, 1 runs, 268912 normalized boundary assignments -/
def P1724 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(5, 0), (5, 1), (3, 2), (4, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(0, 3)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1724 : List ℕ := [209409, 222410, 111462, 1293, 148906, 22676, 8993, 35155, 132173, 120836, 142237, 205537, 198739, 17482, 181642, 144198, 88451, 188930, 148336, 171158, 13610, 76184, 58565, 123909, 15457, 78630, 39260, 10033, 214216, 66278, 48490, 53939, 218641, 34963, 198219, 119300, 79105, 185905, 6812, 104276, 186772, 179238, 144193, 218305, 41696, 181811, 222405, 38126, 66957, 39070]

def B1724 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1724 : coverage (radices P1724.kinds) P1724.rules W1724 ||| exceptions B1724 = Slice.ones (radices P1724.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 4 marks, 1 runs, 268912 normalized boundary assignments -/
def P1725 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(5, 0), (5, 1), (3, 2), (5, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(0, 3)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1725 : List ℕ := [132173, 8929, 39260, 66342, 177154, 6292, 219139, 55699, 185009, 222413, 111462, 209409, 72028, 111914, 157789, 181642, 17482, 8993, 121220, 48170, 83891, 203096, 223324, 72942, 34963, 176646, 144198, 141233, 104788, 2131, 58565, 119812, 141721, 221890, 66830, 91332, 150634, 119428, 38126, 186772, 107296, 76701, 100965, 111425, 133773, 111458, 678, 10649, 92700, 210178, 1101, 2637, 2198]

def B1725 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1725 : coverage (radices P1725.kinds) P1725.rules W1725 ||| exceptions B1725 = Slice.ones (radices P1725.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 4 marks, 1 runs, 268912 normalized boundary assignments -/
def P1726 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(5, 0), (5, 1), (4, 2), (5, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(0, 3)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1726 : List ℕ := [111425, 58565, 72092, 13610, 186771, 164518, 25866, 2131, 144198, 38120, 121220, 152241, 223324, 76709, 217793, 148336, 12961, 125252, 53891, 104788, 27276, 214216, 79150, 178722, 156877, 113706, 148906, 185876, 205537, 59741, 87603, 134230, 46378, 223298, 66278, 223773, 219203, 176770, 185905, 113702, 39580, 185011, 132493, 116136, 22291, 70888, 15458, 111873, 154641, 189124, 17802, 148339]

def B1726 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1726 : coverage (radices P1726.kinds) P1726.rules W1726 ||| exceptions B1726 = Slice.ones (radices P1726.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 4 marks, 1 runs, 268912 normalized boundary assignments -/
def P1727 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(5, 0), (3, 2), (4, 2), (5, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(0, 3)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1727 : List ℕ := [111425, 120836, 148874, 2131, 176646, 222402, 78694, 34963, 132173, 1293, 217601, 78630, 72092, 125252, 177410, 22932, 8993, 123909, 66278, 210945, 35155, 17482, 189058, 132493, 6292, 107360, 121220, 214539, 185873, 12961, 60061, 52458, 86963, 217729, 210177, 184961, 87988, 149323, 92380, 150410, 6484, 206936, 25676, 111878, 18251, 87859, 38124, 223298, 123397, 222732]

def B1727 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1727 : coverage (radices P1727.kinds) P1727.rules W1727 ||| exceptions B1727 = Slice.ones (radices P1727.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 4 marks, 1 runs, 268912 normalized boundary assignments -/
def P1728 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(1, 3), (4, 1), (5, 1), (4, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(0, 3)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1728 : List ℕ := [12961, 125252, 198747, 50410, 21169, 58565, 88499, 107821, 88476, 70374, 99597, 51563, 6804, 177538, 168598, 218633, 205529, 134222, 181682, 205505, 58605, 59741, 168630, 179218, 23204, 104812, 60058, 214539, 140725, 176774, 215107, 51538, 134254, 104772, 89012, 27746, 42205, 67363, 107781, 140681, 182704, 60626, 72940, 220177, 14089, 50034, 19538, 219227, 146537, 115536]

def B1728 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1728 : coverage (radices P1728.kinds) P1728.rules W1728 ||| exceptions B1728 = Slice.ones (radices P1728.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 4 marks, 1 runs, 268912 normalized boundary assignments -/
def P1729 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(1, 3), (4, 1), (5, 1), (5, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(0, 3)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1729 : List ℕ := [8929, 84403, 181642, 58565, 104812, 164518, 107781, 46378, 168598, 72028, 218633, 67363, 107821, 124996, 144241, 174488, 27730, 140685, 152241, 58602, 121380, 136046, 215115, 220177, 26716, 45890, 101029, 201432, 125452, 42205, 21137, 178722, 99629, 14089, 164534, 88475, 198739, 140721, 144198, 14097, 9481, 125477, 201944, 142261, 190978, 210441, 79110, 103272, 211969, 210185, 145769, 70892, 100437, 205528]

def B1729 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1729 : coverage (radices P1729.kinds) P1729.rules W1729 ||| exceptions B1729 = Slice.ones (radices P1729.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 4 marks, 1 runs, 268912 normalized boundary assignments -/
def P1730 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(1, 3), (4, 1), (4, 2), (5, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(0, 3)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1730 : List ℕ := [21137, 177410, 66278, 140725, 104812, 215115, 217729, 70366, 27722, 99629, 164534, 88476, 209729, 140685, 189634, 109477, 14113, 51547, 26708, 125476, 181682, 13602, 21153, 198747, 58605, 179222, 23188, 174512, 144246, 48170, 136054, 51539, 42221, 25866, 166998, 59933, 14089, 27274, 125444, 101029, 218633, 12961, 213696, 23633, 116584, 219651, 59738, 172784, 11361]

def B1730 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1730 : coverage (radices P1730.kinds) P1730.rules W1730 ||| exceptions B1730 = Slice.ones (radices P1730.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 4 marks, 1 runs, 268912 normalized boundary assignments -/
def P1731 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(1, 3), (5, 1), (4, 2), (5, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(0, 3)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1731 : List ℕ := [205529, 144198, 177538, 51563, 181682, 58589, 21137, 35477, 92252, 70366, 12961, 88500, 217729, 134230, 125252, 140725, 91332, 203096, 92700, 10017, 48170, 198739, 99621, 99597, 19530, 168598, 164518, 72092, 109093, 198731, 145257, 6804, 212009, 86772, 171030, 45922, 174488, 120068, 53939, 190986, 10033, 66278, 13610, 17802, 178722, 119428, 198411, 158221, 166998, 47466, 66830, 104848]

def B1731 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1731 : coverage (radices P1731.kinds) P1731.rules W1731 ||| exceptions B1731 = Slice.ones (radices P1731.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 4 marks, 1 runs, 268912 normalized boundary assignments -/
def P1732 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(4, 1), (5, 1), (3, 2), (4, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(0, 3)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1732 : List ℕ := [12961, 22676, 51547, 140685, 17482, 66278, 107781, 181634, 198739, 168630, 152497, 104772, 8993, 13610, 72942, 170128, 144198, 26716, 180914, 58565, 218633, 125476, 84379, 209409, 5780, 15457, 107360, 156749, 219139, 67379, 88451, 107821, 27274, 141233, 214216, 48490, 168582, 72934, 87860, 51539, 42221, 183194, 88476, 21169, 146313, 15650, 6820, 145809, 207968]

def B1732 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1732 : coverage (radices P1732.kinds) P1732.rules W1732 ||| exceptions B1732 = Slice.ones (radices P1732.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 4 marks, 1 runs, 268912 normalized boundary assignments -/
def P1733 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(4, 1), (5, 1), (3, 2), (5, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(0, 3)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1733 : List ℕ := [8929, 132173, 189442, 84379, 6292, 219139, 78630, 58605, 51539, 168630, 60122, 99629, 115520, 70892, 198747, 181642, 88452, 13153, 124932, 142237, 218633, 215107, 144246, 26716, 10033, 176646, 103784, 17482, 22161, 152961, 72942, 58565, 92700, 34963, 52586, 140685, 103268, 11553, 59610, 203984, 183194, 43941, 170128, 179222, 33443, 207576, 198411, 145230, 81190, 201960]

def B1733 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1733 : coverage (radices P1733.kinds) P1733.rules W1733 ||| exceptions B1733 = Slice.ones (radices P1733.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 4 marks, 1 runs, 268912 normalized boundary assignments -/
def P1734 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(4, 1), (5, 1), (4, 2), (5, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(0, 3)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1734 : List ℕ := [205505, 46378, 124996, 55699, 168630, 26716, 181642, 51547, 60061, 70374, 177410, 153137, 99597, 22612, 48170, 198747, 144246, 168582, 107821, 140685, 181632, 72092, 14097, 21153, 67379, 58562, 214539, 125476, 120068, 215131, 134254, 218633, 25802, 42221, 59738, 12961, 201920, 33443, 132493, 70892, 176774, 66278, 103232, 218643, 207905, 51866, 176802, 54003, 136054]

def B1734 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1734 : coverage (radices P1734.kinds) P1734.rules W1734 ||| exceptions B1734 = Slice.ones (radices P1734.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 4 marks, 1 runs, 268912 normalized boundary assignments -/
def P1735 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(4, 1), (3, 2), (4, 2), (5, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(0, 3)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1735 : List ℕ := [8929, 107821, 6292, 164534, 58602, 219139, 140145, 125252, 66342, 132493, 177410, 70374, 55443, 156749, 13089, 51539, 209409, 60626, 121220, 15458, 218633, 215131, 140685, 15650, 181632, 125476, 78694, 27212, 23633, 67379, 99629, 52458, 34963, 22164, 146793, 22289, 132173, 168630, 206025, 140209, 87859, 68710, 27276, 26706, 170384, 26188, 23761]

def B1735 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1735 : coverage (radices P1735.kinds) P1735.rules W1735 ||| exceptions B1735 = Slice.ones (radices P1735.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 4 marks, 1 runs, 268912 normalized boundary assignments -/
def P1736 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(5, 1), (3, 2), (4, 2), (5, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(0, 3)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1736 : List ℕ := [8929, 88451, 219139, 156749, 189442, 152241, 72092, 13089, 6292, 144198, 176646, 25802, 48490, 132493, 107360, 58565, 124165, 212001, 79150, 34963, 176774, 190986, 125252, 109093, 206936, 214088, 153521, 50410, 119300, 35155, 107296, 170384, 86771, 19018, 172784, 120196, 104788, 136622, 170128, 220241, 19562, 26380, 218641, 198411, 167014, 138454, 60058, 78630, 158045, 175008, 15457]

def B1736 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1736 : coverage (radices P1736.kinds) P1736.rules W1736 ||| exceptions B1736 = Slice.ones (radices P1736.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 4 marks, 1 runs, 268912 normalized boundary assignments -/
def P1737 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(0, 3), (1, 3), (4, 1), (5, 1)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(0, 4)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1737 : List ℕ := [113701, 150637, 1289, 39250, 149326, 38125, 223771, 148873, 74484, 185878, 222409, 39259, 76707, 2130, 111428, 121877, 211491, 222401, 74486, 148905, 174490, 67366, 189966, 121861, 35491, 21172, 60637, 76699, 223755, 74470, 186754, 39251, 149366, 113709, 18522, 153013, 168630, 201961, 44261, 13601, 40173, 219651]

def B1737 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1737 : coverage (radices P1737.kinds) P1737.rules W1737 ||| exceptions B1737 = Slice.ones (radices P1737.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 4 marks, 1 runs, 268912 normalized boundary assignments -/
def P1738 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(0, 3), (1, 3), (4, 1), (3, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(0, 4)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1738 : List ℕ := [2130, 222401, 223755, 39579, 76707, 38125, 148873, 184966, 39250, 150637, 149326, 74470, 186754, 1289, 676, 75574, 82868, 113701, 111460, 56469, 157262, 80675, 55443, 40149, 76187, 21140, 222409, 189974, 111877, 74484, 67366, 148905, 148877, 210947, 39066, 35475, 148342, 9505, 101669, 74548, 18506, 59610, 88475]

def B1738 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1738 : coverage (radices P1738.kinds) P1738.rules W1738 ||| exceptions B1738 = Slice.ones (radices P1738.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 4 marks, 1 runs, 268912 normalized boundary assignments -/
def P1739 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(0, 3), (1, 3), (4, 1), (5, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(0, 4)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1739 : List ℕ := [185878, 150637, 39250, 149326, 1289, 113701, 148905, 222409, 40173, 223771, 174466, 39579, 2130, 76707, 74484, 676, 111428, 186770, 148877, 67366, 39258, 168582, 211467, 74470, 222401, 137070, 55955, 47467, 111917, 148342, 157198, 120197, 76187, 39571, 40149, 149361, 149873, 26698, 13601, 80419, 219675, 113709, 158797, 184966, 113704, 65846, 121856]

def B1739 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1739 : coverage (radices P1739.kinds) P1739.rules W1739 ||| exceptions B1739 = Slice.ones (radices P1739.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 4 marks, 1 runs, 268912 normalized boundary assignments -/
def P1740 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(0, 3), (1, 3), (5, 1), (3, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(0, 4)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1740 : List ℕ := [113701, 148342, 74468, 1289, 150637, 40149, 111428, 223299, 148873, 75574, 211491, 39579, 2130, 222401, 38125, 39250, 76187, 67366, 189966, 186770, 676, 13609, 185014, 89011, 215627, 148909, 39258, 107300, 39251, 60637, 76707, 223771, 186370, 55955, 148905, 148589, 18506, 74534, 4756, 111140, 185910, 134221, 123396, 177670]

def B1740 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1740 : coverage (radices P1740.kinds) P1740.rules W1740 ||| exceptions B1740 = Slice.ones (radices P1740.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 4 marks, 1 runs, 268912 normalized boundary assignments -/
def P1741 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(0, 3), (1, 3), (5, 1), (4, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(0, 4)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1741 : List ℕ := [113701, 39579, 74468, 40149, 2130, 223755, 39258, 186770, 76699, 185910, 148909, 111428, 1289, 676, 75574, 149326, 222401, 55955, 47467, 211491, 74484, 120069, 148873, 189062, 137046, 111460, 67366, 4756, 148905, 18506, 150637, 36053, 153013, 47779, 76707, 9505, 89011, 148342, 42205, 109088, 125444, 175030, 103952]

def B1741 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1741 : coverage (radices P1741.kinds) P1741.rules W1741 ||| exceptions B1741 = Slice.ones (radices P1741.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 4 marks, 1 runs, 268912 normalized boundary assignments -/
def P1742 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(0, 3), (1, 3), (5, 1), (5, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(0, 4)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1742 : List ℕ := [113701, 39579, 74468, 40149, 174514, 223755, 39258, 148909, 1289, 2130, 676, 189966, 76707, 184966, 222409, 211267, 148905, 120197, 111460, 39251, 150637, 74486, 67342, 148873, 149366, 35491, 121877, 134229, 9505, 186754, 4820, 76187, 149326, 75574, 211491, 222401, 119428, 26714, 6482, 38125, 90846, 48133, 150605, 38109, 80387, 47651]

def B1742 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1742 : coverage (radices P1742.kinds) P1742.rules W1742 ||| exceptions B1742 = Slice.ones (radices P1742.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 4 marks, 1 runs, 268912 normalized boundary assignments -/
def P1743 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(0, 3), (1, 3), (3, 2), (4, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(0, 4)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1743 : List ℕ := [1289, 111428, 113701, 148877, 40173, 149326, 90846, 80803, 39258, 2130, 186754, 150637, 148905, 39579, 223755, 222409, 676, 185878, 75574, 76707, 74484, 134221, 55443, 165526, 56469, 9505, 211011, 123909, 76187, 156749, 223323, 39251, 78630, 68515, 211459, 219139, 74662, 40149, 52461, 66278, 111917, 148342, 22610]

def B1743 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1743 : coverage (radices P1743.kinds) P1743.rules W1743 ||| exceptions B1743 = Slice.ones (radices P1743.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 4 marks, 1 runs, 268912 normalized boundary assignments -/
def P1744 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(0, 3), (1, 3), (3, 2), (5, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(0, 4)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1744 : List ℕ := [111428, 1289, 113701, 148877, 40173, 149326, 186770, 80675, 222401, 39579, 2130, 39258, 74484, 676, 56341, 76707, 75574, 148905, 223299, 158797, 185878, 150637, 188934, 165526, 123909, 76187, 157198, 35475, 78694, 219139, 40149, 17481, 113965, 56469, 207579, 189958, 186038, 134221, 66342, 39066, 178178, 121861, 211459, 210177, 190530]

def B1744 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1744 : coverage (radices P1744.kinds) P1744.rules W1744 ||| exceptions B1744 = Slice.ones (radices P1744.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 4 marks, 1 runs, 268912 normalized boundary assignments -/
def P1745 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(0, 3), (1, 3), (4, 2), (5, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(0, 4)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1745 : List ℕ := [111428, 148877, 113701, 1289, 40173, 148342, 186770, 222401, 80803, 39258, 39579, 2130, 55955, 676, 74484, 157198, 75574, 148905, 150637, 67366, 76699, 56341, 189958, 18506, 184966, 134221, 223299, 47467, 111877, 149326, 4756, 121861, 70364, 68515, 37018, 113700, 109605, 172786, 211011, 189126, 18762, 79654, 207384, 149365, 80422, 121925, 180918]

def B1745 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1745 : coverage (radices P1745.kinds) P1745.rules W1745 ||| exceptions B1745 = Slice.ones (radices P1745.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 4 marks, 1 runs, 268912 normalized boundary assignments -/
def P1746 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(0, 3), (4, 1), (5, 1), (3, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(0, 4)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1746 : List ℕ := [113701, 150637, 1289, 111428, 40149, 148342, 74468, 223299, 148873, 75574, 39251, 76187, 222401, 676, 2130, 39579, 38125, 223771, 26714, 76707, 185910, 174490, 13609, 21172, 39258, 211467, 66342, 6290, 201961, 121877, 115572, 218113, 148877, 17481, 188934, 166536, 2700, 189966, 74012, 211491, 210947, 25673, 185878, 76190]

def B1746 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1746 : coverage (radices P1746.kinds) P1746.rules W1746 ||| exceptions B1746 = Slice.ones (radices P1746.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 4 marks, 1 runs, 268912 normalized boundary assignments -/
def P1747 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(0, 3), (4, 1), (5, 1), (5, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(0, 4)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1747 : List ℕ := [185878, 74486, 676, 148873, 186754, 148342, 222409, 211267, 2130, 1289, 150637, 39250, 211491, 40149, 76187, 115572, 189966, 201961, 74468, 121877, 39258, 39579, 164518, 152973, 79670, 223323, 13609, 134229, 182658, 120197, 206017, 136425, 39251, 111428, 58565, 147569, 185014, 157790, 144198, 107816, 219659, 155742, 174490, 177682]

def B1747 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1747 : coverage (radices P1747.kinds) P1747.rules W1747 ||| exceptions B1747 = Slice.ones (radices P1747.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 4 marks, 1 runs, 268912 normalized boundary assignments -/
def P1748 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(0, 3), (4, 1), (3, 2), (5, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(0, 4)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1748 : List ℕ := [111428, 40149, 2130, 1289, 148909, 186770, 80419, 157262, 39250, 39579, 148342, 74468, 676, 222401, 76699, 75574, 148873, 56341, 121893, 156749, 223299, 136425, 223771, 113709, 206017, 119813, 176646, 169622, 215131, 107300, 101669, 34963, 214089, 67382, 184966, 43418, 209921, 101477, 148813, 165526, 39066, 182658, 148557, 111877, 219139, 190466]

def B1748 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1748 : coverage (radices P1748.kinds) P1748.rules W1748 ||| exceptions B1748 = Slice.ones (radices P1748.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 4 marks, 1 runs, 268912 normalized boundary assignments -/
def P1749 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(0, 3), (5, 1), (3, 2), (4, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(0, 4)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1749 : List ℕ := [111428, 40149, 2130, 1289, 148909, 186770, 39250, 39579, 113701, 222409, 149366, 80803, 676, 74484, 189966, 75574, 148873, 150637, 223771, 76187, 185910, 55443, 66342, 21172, 111917, 218113, 101669, 211491, 189062, 26714, 148585, 140214, 137046, 119813, 52461, 198739, 75702, 197833, 148557, 215627, 186006, 119300, 59610]

def B1749 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1749 : coverage (radices P1749.kinds) P1749.rules W1749 ||| exceptions B1749 = Slice.ones (radices P1749.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 4 marks, 1 runs, 268912 normalized boundary assignments -/
def P1750 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(0, 3), (5, 1), (3, 2), (5, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(0, 4)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1750 : List ℕ := [111877, 148342, 74468, 56341, 676, 75574, 186770, 1289, 157262, 111428, 76699, 39251, 38125, 2130, 222401, 223771, 148905, 39579, 150637, 39258, 107300, 215627, 113709, 185910, 169622, 148877, 214089, 6290, 176646, 92251, 165654, 17481, 78694, 21172, 5353, 13609, 137046, 88451, 119813, 138605, 123396, 13156, 209921]

def B1750 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1750 : coverage (radices P1750.kinds) P1750.rules W1750 ||| exceptions B1750 = Slice.ones (radices P1750.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 4 marks, 1 runs, 268912 normalized boundary assignments -/
def P1751 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(0, 3), (5, 1), (4, 2), (5, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(0, 4)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1751 : List ℕ := [184966, 76187, 39250, 223299, 75574, 148873, 189966, 676, 39579, 74468, 121877, 150637, 1289, 111877, 149326, 38125, 186754, 2130, 222409, 111460, 211491, 58565, 39259, 82804, 201961, 174490, 67342, 152965, 211267, 39258, 186770, 13609, 86772, 154645, 189126, 157198, 35491, 223755, 17268, 206939, 147574, 55699, 178242, 219201, 189062, 222408, 185878]

def B1751 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1751 : coverage (radices P1751.kinds) P1751.rules W1751 ||| exceptions B1751 = Slice.ones (radices P1751.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 4 marks, 1 runs, 268912 normalized boundary assignments -/
def P1752 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(0, 3), (3, 2), (4, 2), (5, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(0, 4)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1752 : List ℕ := [111428, 2130, 40149, 1289, 186754, 148877, 210947, 148342, 39579, 75574, 74468, 111877, 676, 39250, 222401, 76699, 150637, 157198, 148873, 80419, 56341, 223299, 184966, 55699, 66342, 6290, 119813, 113701, 17481, 188934, 34963, 156749, 169494, 8996, 43354, 197705, 170386, 181814, 119300, 186498, 148813, 804, 78692, 141174, 120069]

def B1752 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1752 : coverage (radices P1752.kinds) P1752.rules W1752 ||| exceptions B1752 = Slice.ones (radices P1752.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 4 marks, 1 runs, 268912 normalized boundary assignments -/
def P1753 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(0, 3), (1, 3), (4, 1), (5, 1)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(5, 0)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1753 : List ℕ := [2131, 77029, 222405, 1293, 678, 121379, 84378, 221892, 186771, 38742, 185012, 42217, 222413, 2699, 3157, 185729, 117059, 145262, 223322, 136044, 70388, 60637, 1806, 111913, 2723, 111462, 150411, 79670, 3173, 70364, 144198, 140721, 89011, 121347, 47466, 1814, 199757, 55963, 158829, 100118]

def B1753 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1753 : coverage (radices P1753.kinds) P1753.rules W1753 ||| exceptions B1753 = Slice.ones (radices P1753.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 4 marks, 1 runs, 268912 normalized boundary assignments -/
def P1754 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(0, 3), (1, 3), (4, 1), (3, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(5, 0)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1754 : List ℕ := [2131, 77029, 185729, 222413, 1806, 3157, 221892, 186755, 136052, 38742, 150411, 117099, 111462, 112962, 111913, 2723, 167061, 1293, 678, 223322, 191493, 89011, 42217, 60637, 210438, 145262, 2827, 84402, 201438, 121347, 132686, 68387, 46441, 149610, 2699, 21156, 191509, 177686, 134253, 165558, 84378, 74993, 222221, 199259, 662]

def B1754 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1754 : coverage (radices P1754.kinds) P1754.rules W1754 ||| exceptions B1754 = Slice.ones (radices P1754.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 4 marks, 1 runs, 268912 normalized boundary assignments -/
def P1755 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(0, 3), (1, 3), (4, 1), (4, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(5, 0)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1755 : List ℕ := [2131, 77029, 185729, 111913, 201438, 112962, 1806, 117099, 222413, 3157, 186771, 2699, 70374, 223298, 140713, 221892, 111462, 191509, 185012, 42201, 79654, 1293, 210446, 37548, 121347, 149618, 89011, 125989, 38742, 224349, 37588, 678, 121379, 75061, 59738, 84915, 177718, 186899, 149610, 215563, 37550, 44253, 147563, 148907, 182835]

def B1755 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1755 : coverage (radices P1755.kinds) P1755.rules W1755 ||| exceptions B1755 = Slice.ones (radices P1755.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 4 marks, 1 runs, 268912 normalized boundary assignments -/
def P1756 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(0, 3), (1, 3), (4, 1), (5, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(5, 0)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1756 : List ℕ := [2131, 77029, 185729, 210446, 1293, 136052, 186771, 111913, 1806, 111462, 42201, 185012, 38742, 2699, 189637, 173493, 60637, 215107, 84402, 678, 121379, 3157, 221892, 51563, 145262, 35483, 121347, 89011, 42217, 92250, 158829, 112422, 112962, 136044, 198747, 224461, 3173, 75185, 21156, 222413, 186899, 26706]

def B1756 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1756 : coverage (radices P1756.kinds) P1756.rules W1756 ||| exceptions B1756 = Slice.ones (radices P1756.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 4 marks, 1 runs, 268912 normalized boundary assignments -/
def P1757 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(0, 3), (1, 3), (5, 1), (3, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(5, 0)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1757 : List ℕ := [2131, 77029, 185729, 222413, 1806, 3157, 221892, 186755, 111462, 38742, 121347, 2723, 111913, 44253, 112962, 79145, 223322, 185012, 186771, 150411, 137070, 70364, 3173, 210438, 84915, 92378, 678, 140725, 224261, 112166, 117099, 1293, 2699, 44261, 84875, 149610, 37524, 37598, 2851, 191493, 165526, 74997, 74976, 106785, 74993, 1814, 34963, 209921, 132171]

def B1757 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1757 : coverage (radices P1757.kinds) P1757.rules W1757 ||| exceptions B1757 = Slice.ones (radices P1757.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 4 marks, 1 runs, 268912 normalized boundary assignments -/
def P1758 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(0, 3), (1, 3), (5, 1), (4, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(5, 0)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1758 : List ℕ := [2131, 77029, 185729, 111913, 1806, 112962, 201438, 150411, 186771, 111462, 3173, 51562, 222413, 223298, 86772, 140721, 2699, 136044, 1293, 185012, 221892, 38742, 112166, 117099, 678, 42201, 125957, 75189, 149611, 186899, 149610, 2723, 37614, 84402, 224461, 121347, 173489, 168596, 221916, 37548, 3157, 112430, 182795]

def B1758 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1758 : coverage (radices P1758.kinds) P1758.rules W1758 ||| exceptions B1758 = Slice.ones (radices P1758.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 4 marks, 1 runs, 268912 normalized boundary assignments -/
def P1759 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(0, 3), (1, 3), (3, 2), (4, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(5, 0)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1759 : List ℕ := [111873, 186771, 1806, 112962, 2131, 77029, 201438, 3157, 185729, 111430, 222413, 38742, 150411, 173493, 185012, 223322, 2723, 221892, 191493, 75057, 121347, 137070, 149610, 84915, 210438, 37532, 44253, 178562, 46441, 218305, 215563, 117099, 157770, 75041, 109605, 37524, 1293, 111462, 111913, 169494, 678, 2123, 1686, 112454]

def B1759 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1759 : coverage (radices P1759.kinds) P1759.rules W1759 ||| exceptions B1759 = Slice.ones (radices P1759.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 4 marks, 1 runs, 268912 normalized boundary assignments -/
def P1760 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(0, 3), (1, 3), (3, 2), (5, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(5, 0)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1760 : List ℕ := [2699, 111462, 3157, 1814, 191493, 222413, 84402, 101155, 223322, 152244, 42201, 137070, 221892, 46377, 44253, 112962, 136044, 186771, 167061, 210438, 678, 84915, 123909, 201438, 2131, 134221, 145770, 150411, 46441, 121347, 112166, 1293, 198286, 38742, 11488, 98595, 15650, 173489, 37532, 184964, 92250, 76184, 1622, 37524, 165974, 2133, 99619, 206041]

def B1760 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1760 : coverage (radices P1760.kinds) P1760.rules W1760 ||| exceptions B1760 = Slice.ones (radices P1760.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 4 marks, 1 runs, 268912 normalized boundary assignments -/
def P1761 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(0, 3), (1, 3), (4, 2), (5, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(5, 0)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1761 : List ℕ := [111873, 185012, 223322, 38742, 222413, 111430, 3173, 2723, 173493, 221892, 42201, 136044, 70364, 186771, 1806, 84402, 59738, 185729, 117099, 55955, 153009, 1293, 191493, 121347, 210438, 112174, 89011, 2131, 149610, 112962, 678, 149875, 201438, 169494, 75165, 215563, 44253, 176774, 46505, 186931, 18506, 93213, 125957, 67366, 117162]

def B1761 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1761 : coverage (radices P1761.kinds) P1761.rules W1761 ||| exceptions B1761 = Slice.ones (radices P1761.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 4 marks, 1 runs, 268912 normalized boundary assignments -/
def P1762 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(0, 3), (4, 1), (5, 1), (3, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(5, 0)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1762 : List ℕ := [2131, 77029, 185729, 222413, 221892, 3157, 186771, 678, 136052, 120835, 150411, 111462, 2699, 38742, 112962, 1806, 44269, 111913, 84875, 157786, 185012, 223322, 167061, 101155, 198222, 60629, 79145, 100110, 42217, 121379, 47442, 145230, 132173, 3237, 107821, 210446, 199765, 88995, 53940, 191509, 59602, 166563, 177686]

def B1762 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1762 : coverage (radices P1762.kinds) P1762.rules W1762 ||| exceptions B1762 = Slice.ones (radices P1762.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 4 marks, 1 runs, 268912 normalized boundary assignments -/
def P1763 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(0, 3), (4, 1), (5, 1), (4, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(5, 0)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1763 : List ℕ := [223298, 185012, 222413, 136052, 186755, 111913, 1293, 111462, 678, 2131, 77029, 112962, 201414, 140713, 86772, 186771, 59738, 3173, 185729, 150411, 1806, 38742, 42217, 210446, 2699, 191509, 177686, 121379, 70390, 44261, 218313, 79145, 107821, 140681, 182658, 103268, 221892, 173449, 109605, 215131, 13577, 117059, 224293, 51546, 182795, 134253, 215563]

def B1763 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1763 : coverage (radices P1763.kinds) P1763.rules W1763 ||| exceptions B1763 = Slice.ones (radices P1763.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 4 marks, 1 runs, 268912 normalized boundary assignments -/
def P1764 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(0, 3), (4, 1), (3, 2), (4, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(5, 0)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1764 : List ℕ := [111873, 38742, 92378, 185012, 84378, 189445, 2131, 111430, 678, 222413, 186771, 1293, 185729, 112962, 223322, 70372, 42217, 150411, 119300, 210446, 215131, 77029, 103268, 191509, 1806, 215563, 3173, 149360, 147570, 178562, 120835, 218305, 140681, 2699, 111398, 76704, 185011, 107821, 51538, 27212, 38736, 185905, 56532, 75569, 111138, 178306, 26709, 148872, 35157]

def B1764 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1764 : coverage (radices P1764.kinds) P1764.rules W1764 ||| exceptions B1764 = Slice.ones (radices P1764.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 4 marks, 1 runs, 268912 normalized boundary assignments -/
def P1765 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(0, 3), (4, 1), (3, 2), (5, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(5, 0)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1765 : List ℕ := [111430, 2131, 185729, 77029, 111913, 136052, 186771, 678, 189637, 198222, 1293, 38742, 221892, 121379, 150411, 84378, 35483, 92378, 185012, 134253, 223298, 112962, 68387, 44269, 46441, 198286, 145230, 191509, 206025, 1814, 103268, 2699, 177409, 120835, 19339, 60629, 101155, 92250, 209921, 209414, 9609, 14158, 152116, 111366, 111937, 222277]

def B1765 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1765 : coverage (radices P1765.kinds) P1765.rules W1765 ||| exceptions B1765 = Slice.ones (radices P1765.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 4 marks, 1 runs, 268912 normalized boundary assignments -/
def P1766 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(0, 3), (4, 1), (4, 2), (5, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(5, 0)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1766 : List ℕ := [184964, 111913, 223298, 77029, 136052, 186771, 222413, 2699, 3157, 111462, 1814, 185729, 221892, 140681, 112962, 84378, 38742, 121379, 191509, 210446, 70372, 219659, 165654, 51546, 125989, 88995, 206025, 152308, 1293, 177686, 74009, 60629, 149322, 150411, 147570, 43545, 173445, 92506, 4772, 83506, 182674, 22611, 155756, 70388, 13577, 103808, 120193, 215387, 4768]

def B1766 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1766 : coverage (radices P1766.kinds) P1766.rules W1766 ||| exceptions B1766 = Slice.ones (radices P1766.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 4 marks, 1 runs, 268912 normalized boundary assignments -/
def P1767 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(0, 3), (5, 1), (3, 2), (4, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(5, 0)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1767 : List ℕ := [111873, 38742, 92378, 185012, 223298, 111462, 185729, 2699, 150411, 3173, 1806, 222405, 77029, 186771, 112962, 53940, 209414, 13609, 157786, 2131, 215563, 169494, 109605, 84875, 221892, 46441, 137046, 198222, 40168, 101155, 147562, 150632, 86324, 184497, 40148, 76704, 110890, 190469, 136620, 56531, 167061, 1293, 221276, 152500, 5776, 58180, 215627, 73945, 186769, 678, 1805, 211494, 79105]

def B1767 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1767 : coverage (radices P1767.kinds) P1767.rules W1767 ||| exceptions B1767 = Slice.ones (radices P1767.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 4 marks, 1 runs, 268912 normalized boundary assignments -/
def P1768 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(0, 3), (3, 2), (4, 2), (5, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(5, 0)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1768 : List ℕ := [111873, 184964, 223298, 92378, 38742, 111430, 185729, 2131, 77029, 222405, 112962, 150411, 209414, 121219, 189445, 1806, 3157, 120835, 76184, 123396, 156749, 678, 34963, 152500, 218113, 190466, 217732, 46441, 74009, 178562, 59546, 215563, 38120, 110894, 186499, 132942, 11552, 52459, 76189, 99110, 158284, 223234, 75568, 147562, 40148, 1293, 148338, 165525, 2699, 210182, 119428, 83506, 188932, 72606, 112642, 177409]

def B1768 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1768 : coverage (radices P1768.kinds) P1768.rules W1768 ||| exceptions B1768 = Slice.ones (radices P1768.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 4 marks, 1 runs, 268912 normalized boundary assignments -/
def P1769 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(0, 3), (0, 4), (5, 0), (4, 1)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(1, 3)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1769 : List ℕ := [125957, 67366, 9505, 137070, 90844, 42205, 153009, 215115, 182706, 47466, 60637, 140725, 70366, 134221, 103276, 168598, 89011, 13585, 112994, 55955, 206041, 186754, 144206, 222413, 21140, 177670, 2147, 51563, 185745, 3157, 134253, 1293, 79654, 26722, 219651, 74993, 654, 201949, 111428, 35499, 18515, 222425, 190995]

def B1769 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1769 : coverage (radices P1769.kinds) P1769.rules W1769 ||| exceptions B1769 = Slice.ones (radices P1769.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 4 marks, 1 runs, 268912 normalized boundary assignments -/
def P1770 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(0, 3), (0, 4), (5, 0), (5, 1)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(1, 3)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1770 : List ℕ := [177670, 35475, 4756, 144238, 90844, 47466, 152977, 84915, 206041, 125957, 67366, 219651, 44253, 134221, 2146, 137070, 103276, 186754, 222409, 182706, 140725, 111460, 9505, 198731, 164494, 222413, 3157, 51563, 2147, 112174, 112994, 208093, 168598, 70366, 221900, 186931, 1293, 37526, 74484, 90820, 678, 133195, 1297, 185910]

def B1770 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1770 : coverage (radices P1770.kinds) P1770.rules W1770 ||| exceptions B1770 = Slice.ones (radices P1770.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 4 marks, 1 runs, 268912 normalized boundary assignments -/
def P1771 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(0, 3), (0, 4), (5, 0), (4, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(1, 3)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1771 : List ℕ := [125957, 67366, 9505, 137070, 90844, 42205, 153009, 215115, 182706, 47466, 60637, 140725, 70366, 134221, 103276, 14434, 21140, 89011, 99621, 55955, 177670, 144809, 206041, 168598, 51563, 2723, 144238, 109605, 123716, 223322, 3157, 222429, 112430, 652, 183219, 185910, 21777, 1806, 186754, 133195, 4756, 86772]

def B1771 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1771 : coverage (radices P1771.kinds) P1771.rules W1771 ||| exceptions B1771 = Slice.ones (radices P1771.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 4 marks, 1 runs, 268912 normalized boundary assignments -/
def P1772 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(0, 3), (0, 4), (5, 0), (5, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(1, 3)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1772 : List ℕ := [177670, 35475, 4756, 144238, 90844, 47466, 134221, 185745, 67366, 125957, 206041, 219651, 60637, 137070, 103276, 26698, 222401, 84915, 182706, 140721, 14690, 25292, 142581, 112430, 223298, 9505, 184964, 113709, 2147, 222413, 34069, 186771, 39259, 52139, 58589, 20628, 3149, 222746, 208093, 185012, 184450, 652, 111873, 199307, 21908]

def B1772 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1772 : coverage (radices P1772.kinds) P1772.rules W1772 ||| exceptions B1772 = Slice.ones (radices P1772.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 4 marks, 1 runs, 268912 normalized boundary assignments -/
def P1773 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(0, 3), (0, 4), (4, 1), (4, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(1, 3)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1773 : List ℕ := [18506, 44253, 153009, 219651, 84403, 158797, 47466, 4756, 137070, 90844, 13601, 89011, 206041, 140725, 125957, 55955, 26698, 144238, 134221, 51562, 84915, 21777, 21156, 38101, 168630, 67366, 88499, 26706, 70366, 35475, 86772, 79654, 222401, 103276, 148873, 178562, 2146, 25228, 1297, 132942, 21140]

def B1773 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1773 : coverage (radices P1773.kinds) P1773.rules W1773 ||| exceptions B1773 = Slice.ones (radices P1773.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 4 marks, 1 runs, 268912 normalized boundary assignments -/
def P1774 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(0, 3), (0, 4), (4, 1), (5, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(1, 3)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1774 : List ℕ := [177670, 103276, 60637, 21140, 47466, 215115, 137070, 67366, 90844, 99621, 134261, 206041, 88483, 125957, 153009, 219651, 158797, 84915, 35475, 222401, 148302, 14690, 74486, 26698, 51563, 55955, 182706, 13577, 58589, 79670, 168630, 21905, 13601, 119428, 52139, 198747, 42205, 4772, 75550, 149366, 113709, 70366, 185862, 211465, 178710, 185878, 46637]

def B1774 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1774 : coverage (radices P1774.kinds) P1774.rules W1774 ||| exceptions B1774 = Slice.ones (radices P1774.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 4 marks, 1 runs, 268912 normalized boundary assignments -/
def P1775 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(0, 3), (0, 4), (5, 1), (4, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(1, 3)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1775 : List ℕ := [125957, 206041, 89011, 13601, 90844, 168598, 44253, 134221, 14434, 21777, 103276, 137070, 182706, 177670, 55955, 223771, 219651, 26698, 153009, 67366, 144238, 51563, 186754, 140725, 21140, 58589, 39595, 215115, 84915, 113709, 198755, 90820, 1297, 59738, 148302, 105517, 36053, 144809, 39274, 164502, 124416, 113156, 185878, 113152, 124421]

def B1775 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1775 : coverage (radices P1775.kinds) P1775.rules W1775 ||| exceptions B1775 = Slice.ones (radices P1775.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 4 marks, 1 runs, 268912 normalized boundary assignments -/
def P1776 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(0, 3), (0, 4), (5, 1), (5, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(1, 3)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1776 : List ℕ := [177670, 103276, 152977, 137070, 67366, 51563, 44253, 215115, 21140, 125957, 35475, 90844, 206041, 134221, 219651, 182706, 13601, 84915, 186754, 140725, 18506, 47458, 168598, 652, 113709, 223771, 90820, 222409, 136046, 183216, 99605, 14690, 40173, 16458, 88499, 185910, 4756, 208088, 208091, 42205, 215147, 79662, 149366, 48133, 222401, 113188, 112168, 187318, 113669]

def B1776 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1776 : coverage (radices P1776.kinds) P1776.rules W1776 ||| exceptions B1776 = Slice.ones (radices P1776.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 4 marks, 1 runs, 268912 normalized boundary assignments -/
def P1777 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(0, 3), (0, 4), (4, 2), (5, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(1, 3)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1777 : List ℕ := [125957, 206041, 89011, 13601, 90844, 168598, 44253, 134221, 14434, 103276, 177670, 35475, 153009, 219651, 182706, 137070, 25228, 51563, 215115, 67366, 144238, 186770, 84915, 140725, 158797, 119428, 67683, 58589, 21713, 178562, 59738, 34069, 116584, 9633, 164502, 16458, 169494, 70364, 60637, 199307, 123716, 79654, 148873, 118916, 184962, 139377, 124416]

def B1777 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1777 : coverage (radices P1777.kinds) P1777.rules W1777 ||| exceptions B1777 = Slice.ones (radices P1777.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 4 marks, 1 runs, 268912 normalized boundary assignments -/
def P1778 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(0, 3), (5, 0), (4, 1), (4, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(1, 3)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1778 : List ℕ := [125957, 79654, 206041, 9505, 145262, 70364, 103276, 153009, 60637, 215115, 51563, 134221, 182706, 26698, 13585, 219651, 88499, 84915, 177670, 67366, 47466, 140725, 55955, 25228, 224349, 654, 1301, 21156, 222405, 123716, 109605, 185012, 38750, 142453, 21777, 112430, 70372, 140681, 18506, 215579, 185729, 144206, 109573, 169494, 3149]

def B1778 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1778 : coverage (radices P1778.kinds) P1778.rules W1778 ||| exceptions B1778 = Slice.ones (radices P1778.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 4 marks, 1 runs, 268912 normalized boundary assignments -/
def P1779 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(0, 3), (5, 0), (4, 1), (5, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(1, 3)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1779 : List ℕ := [177670, 55955, 136046, 4756, 90844, 51562, 134221, 79654, 206041, 125957, 60637, 13601, 153009, 182706, 145262, 219651, 26698, 84915, 103276, 88499, 21905, 70366, 35499, 1301, 215115, 67358, 158829, 224349, 654, 111905, 184980, 21156, 74993, 149610, 156877, 37532, 186803, 1293, 71542, 67683, 111913, 2131, 222405, 149618]

def B1779 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1779 : coverage (radices P1779.kinds) P1779.rules W1779 ||| exceptions B1779 = Slice.ones (radices P1779.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 4 marks, 1 runs, 268912 normalized boundary assignments -/
def P1780 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(0, 3), (5, 0), (5, 1), (4, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(1, 3)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1780 : List ℕ := [177670, 55955, 136046, 4756, 90844, 51562, 152977, 89011, 206041, 125957, 67366, 219651, 44253, 158797, 182706, 145262, 103276, 13601, 140725, 18506, 169494, 222413, 2147, 111462, 88499, 223322, 3157, 215563, 164494, 144809, 14434, 55987, 58565, 178562, 183219, 1814, 70366, 72924, 110854, 25228, 224349, 1806, 68006, 9497, 196683, 219201]

def B1780 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1780 : coverage (radices P1780.kinds) P1780.rules W1780 ||| exceptions B1780 = Slice.ones (radices P1780.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 4 marks, 1 runs, 268912 normalized boundary assignments -/
def P1781 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(0, 3), (5, 0), (5, 1), (5, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(1, 3)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1781 : List ℕ := [198731, 44253, 140721, 182706, 206041, 103276, 84915, 4756, 51563, 67366, 177670, 219651, 125957, 70366, 134221, 137070, 9505, 35475, 18506, 1301, 47426, 2147, 654, 99621, 90820, 112174, 224285, 186931, 149619, 222413, 149618, 37550, 75033, 47458, 185745, 78694, 1293, 166547, 152977, 37612, 33427, 37520, 113002, 2699, 44277]

def B1781 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1781 : coverage (radices P1781.kinds) P1781.rules W1781 ||| exceptions B1781 = Slice.ones (radices P1781.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 4 marks, 1 runs, 268912 normalized boundary assignments -/
def P1782 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(0, 3), (5, 0), (4, 2), (5, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(1, 3)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1782 : List ℕ := [177670, 55955, 136046, 4756, 90844, 51562, 134221, 79654, 206041, 125957, 21905, 44253, 145262, 219651, 14690, 84915, 140721, 182706, 25292, 103276, 18506, 88499, 224349, 112430, 9505, 185012, 215563, 75061, 156877, 109605, 210177, 52139, 190530, 119428, 187059, 149619, 168598, 113193, 110849, 70364, 222749, 18762, 79718, 121729, 75]

def B1782 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1782 : coverage (radices P1782.kinds) P1782.rules W1782 ||| exceptions B1782 = Slice.ones (radices P1782.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 4 marks, 1 runs, 268912 normalized boundary assignments -/
def P1783 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(0, 3), (4, 1), (4, 2), (5, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(1, 3)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1783 : List ℕ := [9505, 182706, 145262, 140721, 58589, 18506, 67366, 89011, 51562, 103276, 70364, 4756, 35475, 177670, 134221, 60637, 125957, 206041, 219651, 14434, 51883, 25292, 44253, 88499, 137070, 144238, 67382, 21777, 107941, 158797, 18762, 79654, 190530, 84915, 14690, 131726, 34005, 71518, 215371, 25420, 169494, 14754, 99621]

def B1783 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1783 : coverage (radices P1783.kinds) P1783.rules W1783 ||| exceptions B1783 = Slice.ones (radices P1783.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 4 marks, 1 runs, 268912 normalized boundary assignments -/
def P1784 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(0, 3), (5, 1), (4, 2), (5, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(1, 3)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1784 : List ℕ := [206041, 89011, 4756, 70364, 134221, 219651, 47466, 182706, 145262, 9505, 177670, 67366, 44253, 103276, 18506, 140721, 55955, 125957, 58589, 21777, 190530, 215563, 52139, 164502, 119428, 109605, 71454, 142453, 169494, 131918, 14690, 86772, 35491, 198731, 210177, 84875, 14434, 71198, 8481, 174488, 116584, 84915, 6804, 51883, 181808, 217217, 9625, 84083]

def B1784 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1784 : coverage (radices P1784.kinds) P1784.rules W1784 ||| exceptions B1784 = Slice.ones (radices P1784.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 4 marks, 1 runs, 268912 normalized boundary assignments -/
def P1785 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(0, 3), (0, 4), (5, 0), (1, 3)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(4, 1)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1785 : List ℕ := [198723, 153001, 44245, 90868, 137038, 99589, 47450, 84899, 140717, 164486, 168630, 51547, 51538, 88987, 111462, 222413, 60653, 9481, 145270, 186771, 35483, 21156, 26706, 222401, 13577, 219659, 18506, 125989, 46934, 113701, 185878, 26698, 4756, 164018, 187412, 222730, 191506]

def B1785 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1785 : coverage (radices P1785.kinds) P1785.rules W1785 ||| exceptions B1785 = Slice.ones (radices P1785.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 4 marks, 1 runs, 268912 normalized boundary assignments -/
def P1786 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(0, 3), (0, 4), (5, 0), (5, 1)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(4, 1)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1786 : List ℕ := [198723, 44245, 153001, 84899, 47450, 137038, 90868, 164486, 125997, 134229, 219675, 67342, 35491, 177718, 206025, 215131, 140717, 26706, 99589, 168630, 13577, 125989, 215107, 182674, 47442, 111430, 21172, 35483, 70390, 152969, 103268, 148905, 182658, 37556, 70342]

def B1786 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1786 : coverage (radices P1786.kinds) P1786.rules W1786 ||| exceptions B1786 = Slice.ones (radices P1786.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 4 marks, 1 runs, 268912 normalized boundary assignments -/
def P1787 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(0, 3), (0, 4), (5, 0), (3, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(4, 1)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1787 : List ℕ := [99589, 90868, 137038, 44245, 153001, 84899, 47450, 164486, 198723, 222413, 186771, 144246, 103268, 168630, 9481, 60653, 177686, 21156, 140685, 13577, 206017, 26706, 182658, 78630, 107821, 51538, 184964, 186754, 35483, 222401, 23179, 51539, 39066, 142219, 189441, 148553, 123909]

def B1787 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1787 : coverage (radices P1787.kinds) P1787.rules W1787 ||| exceptions B1787 = Slice.ones (radices P1787.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 4 marks, 1 runs, 268912 normalized boundary assignments -/
def P1788 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(0, 3), (0, 4), (5, 0), (5, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(4, 1)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1788 : List ℕ := [164486, 47450, 84899, 137038, 90868, 99589, 44245, 153001, 198723, 55963, 222413, 103268, 79670, 182674, 215131, 21156, 219659, 13577, 177686, 158829, 26706, 182658, 206025, 125989, 165654, 134253, 222401, 203403, 103236, 107817, 174483, 223755, 206021, 219675, 117861, 189633]

def B1788 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1788 : coverage (radices P1788.kinds) P1788.rules W1788 ||| exceptions B1788 = Slice.ones (radices P1788.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 4 marks, 1 runs, 268912 normalized boundary assignments -/
def P1789 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(0, 3), (0, 4), (1, 3), (3, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(4, 1)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1789 : List ℕ := [44245, 198723, 153001, 137038, 90868, 99589, 84899, 47450, 42221, 164486, 168630, 84379, 55443, 140681, 158829, 78630, 70372, 182658, 51538, 219675, 13577, 125989, 177686, 67366, 26706, 152969, 35475, 88475, 111428, 223747, 156749, 44253, 88995, 34963]

def B1789 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1789 : coverage (radices P1789.kinds) P1789.rules W1789 ||| exceptions B1789 = Slice.ones (radices P1789.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 4 marks, 1 runs, 268912 normalized boundary assignments -/
def P1790 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(0, 3), (0, 4), (1, 3), (5, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(4, 1)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1790 : List ℕ := [198723, 44245, 153001, 47450, 84899, 164486, 90868, 137038, 107821, 99589, 215131, 168630, 158829, 206025, 79670, 103268, 185878, 186770, 79654, 55963, 18514, 222409, 158797, 21156, 177686, 156877, 206017, 165654, 190000, 155725, 9505, 103236, 113184, 6796, 78118, 46634, 187312]

def B1790 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1790 : coverage (radices P1790.kinds) P1790.rules W1790 ||| exceptions B1790 = Slice.ones (radices P1790.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 4 marks, 1 runs, 268912 normalized boundary assignments -/
def P1791 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(0, 3), (0, 4), (5, 1), (3, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(4, 1)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1791 : List ℕ := [198723, 153001, 44245, 84899, 137038, 90868, 99589, 47450, 58605, 21156, 88475, 103268, 9481, 144246, 26706, 164486, 107821, 125989, 182674, 145230, 177686, 185910, 70374, 152969, 223771, 178178, 136054, 199243, 206017, 165526, 42221, 18522, 168630, 156749, 9513, 113701, 103236]

def B1791 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1791 : coverage (radices P1791.kinds) P1791.rules W1791 ||| exceptions B1791 = Slice.ones (radices P1791.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 4 marks, 1 runs, 268912 normalized boundary assignments -/
def P1792 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(0, 3), (0, 4), (5, 1), (5, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(4, 1)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1792 : List ℕ := [198723, 44245, 153001, 84899, 47450, 164486, 137038, 90868, 177718, 9481, 21156, 125997, 99589, 103268, 26706, 219675, 182674, 79630, 107821, 168630, 177686, 215131, 199307, 125989, 210177, 134229, 190530, 76187, 219659, 78108, 46642, 119428, 4836, 101477, 14674, 34053, 25332, 48173, 186754]

def B1792 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1792 : coverage (radices P1792.kinds) P1792.rules W1792 ||| exceptions B1792 = Slice.ones (radices P1792.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 4 marks, 1 runs, 268912 normalized boundary assignments -/
def P1793 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(0, 3), (0, 4), (3, 2), (5, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(4, 1)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1793 : List ℕ := [99589, 90868, 137038, 44245, 153001, 198723, 84899, 47450, 164486, 206025, 79670, 158829, 103268, 55443, 168630, 113701, 186770, 223755, 185878, 182658, 206017, 51539, 13577, 125989, 165654, 177686, 119300, 140685, 107821, 219675, 18514, 123909, 215131, 199307, 111364, 107949, 99397]

def B1793 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1793 : coverage (radices P1793.kinds) P1793.rules W1793 ||| exceptions B1793 = Slice.ones (radices P1793.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 4 marks, 1 runs, 268912 normalized boundary assignments -/
def P1794 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(0, 3), (5, 0), (1, 3), (3, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(4, 1)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1794 : List ℕ := [198723, 153001, 44245, 47450, 84899, 90868, 137038, 164486, 99589, 156749, 55443, 70374, 79670, 168630, 125997, 140681, 21156, 177686, 58605, 125989, 134253, 219659, 35483, 111462, 107821, 88987, 165526, 35475, 182658, 190482, 208093, 183219, 134221, 59626, 177718, 3213, 219651]

def B1794 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1794 : coverage (radices P1794.kinds) P1794.rules W1794 ||| exceptions B1794 = Slice.ones (radices P1794.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 4 marks, 1 runs, 268912 normalized boundary assignments -/
def P1795 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(0, 3), (5, 0), (1, 3), (4, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(4, 1)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1795 : List ℕ := [198723, 153001, 44245, 47450, 90868, 137038, 99589, 84899, 140685, 177686, 51539, 79670, 125997, 70374, 219659, 164486, 107821, 13577, 55963, 90852, 21156, 4756, 144246, 60629, 18506, 2723, 70390, 134253, 223298, 184964, 140717, 215579, 168630, 109613, 218313, 13601, 67382]

def B1795 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1795 : coverage (radices P1795.kinds) P1795.rules W1795 ||| exceptions B1795 = Slice.ones (radices P1795.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 4 marks, 1 runs, 268912 normalized boundary assignments -/
def P1796 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(0, 3), (5, 0), (1, 3), (5, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(4, 1)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1796 : List ℕ := [198723, 153001, 44245, 47450, 84899, 164486, 90868, 137038, 99589, 158829, 103268, 206025, 79670, 186771, 168630, 13601, 55955, 26698, 21140, 35483, 134253, 107821, 119428, 206017, 13577, 18514, 125989, 219675, 58605, 165654, 215131, 70366, 198747, 199307, 149579, 55963, 224285]

def B1796 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1796 : coverage (radices P1796.kinds) P1796.rules W1796 ||| exceptions B1796 = Slice.ones (radices P1796.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 4 marks, 1 runs, 268912 normalized boundary assignments -/
def P1797 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(0, 3), (5, 0), (5, 1), (3, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(4, 1)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1797 : List ℕ := [198723, 153001, 44245, 84899, 90868, 137038, 47450, 164486, 107821, 206025, 58605, 186771, 26706, 144246, 70374, 13577, 125989, 168630, 99589, 51539, 219675, 134229, 111430, 21156, 215131, 35483, 186755, 209921, 67342, 44269, 125997, 103268, 177718, 222405, 178178]

def B1797 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1797 : coverage (radices P1797.kinds) P1797.rules W1797 ||| exceptions B1797 = Slice.ones (radices P1797.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 4 marks, 1 runs, 268912 normalized boundary assignments -/
def P1798 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(0, 3), (5, 0), (5, 1), (4, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(4, 1)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1798 : List ℕ := [198723, 84899, 47450, 153001, 44245, 168630, 90868, 137038, 99589, 177718, 4772, 51539, 88475, 125989, 164486, 219659, 134229, 51547, 223322, 70374, 218305, 111913, 177686, 18514, 144198, 67342, 21156, 58605, 140717, 3173, 186755, 182674, 185012, 90852, 112142]

def B1798 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1798 : coverage (radices P1798.kinds) P1798.rules W1798 ||| exceptions B1798 = Slice.ones (radices P1798.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 4 marks, 1 runs, 268912 normalized boundary assignments -/
def P1799 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(0, 3), (5, 0), (5, 1), (5, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(4, 1)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1799 : List ℕ := [198723, 44245, 153001, 84899, 90868, 47450, 137038, 164486, 107821, 67342, 134229, 219675, 35491, 177718, 125997, 168630, 99589, 215131, 158829, 26706, 111462, 199307, 79670, 101477, 177686, 152969, 186771, 9481, 18522, 67382, 55963, 182658, 224293]

def B1799 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1799 : coverage (radices P1799.kinds) P1799.rules W1799 ||| exceptions B1799 = Slice.ones (radices P1799.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 4 marks, 1 runs, 268912 normalized boundary assignments -/
def P1800 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(0, 3), (5, 0), (3, 2), (4, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(4, 1)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1800 : List ℕ := [99589, 90868, 137038, 153001, 84899, 47450, 44245, 164486, 215131, 55963, 51539, 78630, 177686, 140685, 58605, 219659, 26706, 107821, 198723, 144246, 4772, 178562, 132173, 125989, 168630, 103236, 66342, 2699, 218305, 51546, 18514, 158829, 9481, 34963, 102916]

def B1800 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1800 : coverage (radices P1800.kinds) P1800.rules W1800 ||| exceptions B1800 = Slice.ones (radices P1800.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 4 marks, 1 runs, 268912 normalized boundary assignments -/
def P1801 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(0, 3), (5, 0), (3, 2), (5, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(4, 1)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1801 : List ℕ := [164486, 47450, 84899, 137038, 90868, 99589, 44245, 153001, 198723, 156749, 79670, 182674, 103268, 55963, 206025, 177686, 125997, 21156, 13577, 26706, 219659, 206017, 125989, 182658, 103236, 168630, 215131, 4772, 134253, 199307, 67382, 107821, 145270, 197701]

def B1801 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1801 : coverage (radices P1801.kinds) P1801.rules W1801 ||| exceptions B1801 = Slice.ones (radices P1801.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 4 marks, 1 runs, 268912 normalized boundary assignments -/
def P1802 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(0, 3), (5, 0), (4, 2), (5, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(4, 1)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1802 : List ℕ := [164486, 47450, 84899, 90868, 137038, 107821, 158829, 198723, 44245, 153001, 125989, 55963, 51539, 177686, 219659, 70374, 79670, 206025, 13577, 21156, 26706, 35483, 165654, 215563, 134253, 60629, 210177, 190530, 168630, 107781, 103268, 60461, 144910, 119428, 140713, 223298]

def B1802 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1802 : coverage (radices P1802.kinds) P1802.rules W1802 ||| exceptions B1802 = Slice.ones (radices P1802.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 4 marks, 1 runs, 268912 normalized boundary assignments -/
def P1803 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(0, 3), (1, 3), (3, 2), (4, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(4, 1)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1803 : List ℕ := [47450, 84899, 164486, 90868, 137038, 153001, 44245, 99589, 18514, 178562, 4772, 218305, 123716, 9481, 55963, 168630, 84379, 177686, 198723, 107821, 219659, 26706, 145230, 182674, 79670, 132173, 109605, 144246, 137102, 206025, 44397, 88995, 190466, 21156, 25236, 51859]

def B1803 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1803 : coverage (radices P1803.kinds) P1803.rules W1803 ||| exceptions B1803 = Slice.ones (radices P1803.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 4 marks, 1 runs, 268912 normalized boundary assignments -/
def P1804 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(0, 3), (1, 3), (3, 2), (5, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(4, 1)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1804 : List ℕ := [153001, 198723, 44245, 47450, 84899, 164486, 90868, 137038, 99589, 206025, 78630, 55963, 182674, 158829, 107821, 219659, 13577, 177686, 26706, 103268, 125989, 21140, 21156, 79670, 206017, 182658, 26698, 103236, 13601, 84891, 156789, 55467, 136846, 190482, 70388]

def B1804 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1804 : coverage (radices P1804.kinds) P1804.rules W1804 ||| exceptions B1804 = Slice.ones (radices P1804.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 4 marks, 1 runs, 268912 normalized boundary assignments -/
def P1805 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(0, 3), (1, 3), (4, 2), (5, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(4, 1)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1805 : List ℕ := [153001, 198723, 44245, 47450, 84899, 164486, 90868, 137038, 4772, 125997, 177686, 9481, 99589, 79670, 219659, 18514, 55963, 123748, 107821, 168630, 21156, 215131, 190530, 13577, 101477, 174480, 199307, 210177, 51546, 218313, 35475, 155765, 144942, 152969, 151721, 182706, 11169, 168086, 44269, 203776, 9993]

def B1805 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1805 : coverage (radices P1805.kinds) P1805.rules W1805 ||| exceptions B1805 = Slice.ones (radices P1805.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 4 marks, 1 runs, 268912 normalized boundary assignments -/
def P1806 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(0, 3), (5, 1), (3, 2), (4, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(4, 1)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1806 : List ℕ := [153001, 44245, 137038, 90868, 84899, 47450, 198723, 4772, 177718, 99589, 88475, 18514, 21156, 13577, 123716, 136054, 9481, 125997, 178562, 169494, 125989, 42221, 165526, 58605, 109861, 215131, 26706, 119300, 35155, 158829, 132493, 176694, 169622, 26714, 144769]

def B1806 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1806 : coverage (radices P1806.kinds) P1806.rules W1806 ||| exceptions B1806 = Slice.ones (radices P1806.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 4 marks, 1 runs, 268912 normalized boundary assignments -/
def P1807 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(0, 3), (5, 1), (3, 2), (5, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(4, 1)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1807 : List ℕ := [153001, 198723, 44245, 84899, 47450, 168630, 103268, 99589, 90868, 137038, 21156, 206025, 58605, 26706, 13577, 88475, 182674, 79670, 177686, 219659, 125989, 206017, 190530, 13609, 103236, 215131, 101477, 165526, 55963, 90852, 67382, 24690, 107821, 203464, 88451, 36117, 141713, 172784]

def B1807 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1807 : coverage (radices P1807.kinds) P1807.rules W1807 ||| exceptions B1807 = Slice.ones (radices P1807.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 4 marks, 1 runs, 268912 normalized boundary assignments -/
def P1808 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(0, 3), (5, 1), (4, 2), (5, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(4, 1)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1808 : List ℕ := [153001, 44245, 99589, 90868, 137038, 215131, 21156, 177686, 164486, 168630, 198723, 4772, 177718, 47450, 84899, 9481, 125997, 26706, 219659, 103268, 55963, 125989, 13577, 182674, 158829, 210177, 88995, 18514, 60629, 21897, 206025, 219675, 107821, 182658, 174480, 155765, 25252, 211465, 143513]

def B1808 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1808 : coverage (radices P1808.kinds) P1808.rules W1808 ||| exceptions B1808 = Slice.ones (radices P1808.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 4 marks, 1 runs, 268912 normalized boundary assignments -/
def P1809 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(0, 3), (3, 2), (4, 2), (5, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(4, 1)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1809 : List ℕ := [153001, 198723, 44245, 47450, 137038, 84899, 90868, 99589, 168630, 178562, 123716, 9481, 218305, 18514, 4772, 215131, 164486, 107821, 206025, 219659, 78630, 190530, 103268, 210177, 21156, 60629, 55443, 125997, 215579, 55963, 101477, 26706, 206017, 51538]

def B1809 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1809 : coverage (radices P1809.kinds) P1809.rules W1809 ||| exceptions B1809 = Slice.ones (radices P1809.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 4 marks, 1 runs, 268912 normalized boundary assignments -/
def P1810 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(0, 3), (0, 4), (5, 0), (1, 3)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(5, 1)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1810 : List ℕ := [134245, 88467, 26690, 35467, 144230, 58573, 67350, 21124, 219699, 177710, 125981, 186770, 107805, 148905, 74484, 47466, 111460, 13569, 206065, 111430, 70366, 215155, 185729, 158797, 223322, 74468, 2723, 38125, 149366, 185012, 113709, 70382, 219667, 148873, 90844, 218673, 216168, 112166, 199765]

def B1810 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1810 : coverage (radices P1810.kinds) P1810.rules W1810 ||| exceptions B1810 = Slice.ones (radices P1810.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 4 marks, 1 runs, 268912 normalized boundary assignments -/
def P1811 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(0, 3), (0, 4), (5, 0), (4, 1)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(5, 1)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1811 : List ℕ := [26690, 35467, 144230, 88467, 134245, 67350, 58573, 21124, 74484, 148905, 39258, 222409, 164534, 223322, 111462, 182658, 99629, 13569, 111460, 186771, 125989, 218673, 104792, 168110, 218672, 215131, 18514, 111430, 186754, 40149, 222413, 90852, 9481, 107821, 181672, 103236, 79638, 55963, 158829]

def B1811 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1811 : coverage (radices P1811.kinds) P1811.rules W1811 ||| exceptions B1811 = Slice.ones (radices P1811.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 4 marks, 1 runs, 268912 normalized boundary assignments -/
def P1812 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(0, 3), (0, 4), (5, 0), (3, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(5, 1)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1812 : List ℕ := [13569, 88467, 134245, 35467, 67350, 58573, 144230, 21124, 148905, 39258, 74484, 218673, 223322, 176646, 111460, 185910, 104792, 215627, 169622, 113709, 109861, 218672, 179242, 26714, 223771, 123396, 181672, 186770, 148553, 204013, 76699, 79150, 51018, 219155, 150411, 49514, 72940, 186755, 222401, 6290, 34965, 107296, 69852, 1614]

def B1812 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1812 : coverage (radices P1812.kinds) P1812.rules W1812 ||| exceptions B1812 = Slice.ones (radices P1812.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 4 marks, 1 runs, 268912 normalized boundary assignments -/
def P1813 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(0, 3), (0, 4), (5, 0), (4, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(5, 1)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1813 : List ℕ := [21124, 67350, 144230, 35467, 58573, 134245, 88467, 13569, 148905, 59738, 74484, 39258, 169494, 109605, 26690, 215563, 111913, 185012, 179242, 205552, 218673, 179240, 125468, 174488, 221892, 185729, 104984, 176774, 39259, 76707, 198739, 123716, 99597, 183179, 150637, 111878, 223753, 108405, 185872, 106777, 221891]

def B1813 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1813 : coverage (radices P1813.kinds) P1813.rules W1813 ||| exceptions B1813 = Slice.ones (radices P1813.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 4 marks, 1 runs, 268912 normalized boundary assignments -/
def P1814 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(0, 3), (0, 4), (1, 3), (3, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(5, 1)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1814 : List ℕ := [134245, 88467, 35467, 21124, 144230, 58573, 67350, 26690, 219699, 177710, 125981, 107805, 111460, 40173, 149366, 222401, 84915, 185910, 215155, 148905, 113709, 79654, 186770, 58565, 158797, 47466, 215627, 90844, 140725, 169646, 144198, 88979, 222409, 40149, 68387, 178178, 150637, 9505, 44253, 125468, 121876, 132173, 113701]

def B1814 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1814 : coverage (radices P1814.kinds) P1814.rules W1814 ||| exceptions B1814 = Slice.ones (radices P1814.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 4 marks, 1 runs, 268912 normalized boundary assignments -/
def P1815 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(0, 3), (0, 4), (1, 3), (4, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(5, 1)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1815 : List ℕ := [26690, 144230, 88467, 35467, 134245, 58573, 67350, 21124, 182698, 219699, 177710, 125981, 148905, 13569, 74484, 111460, 149366, 76699, 222409, 38125, 215155, 39258, 169494, 51563, 109605, 36053, 206065, 153009, 70366, 168622, 84875, 137046, 55955, 198731, 223771, 47466, 2130]

def B1815 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1815 : coverage (radices P1815.kinds) P1815.rules W1815 ||| exceptions B1815 = Slice.ones (radices P1815.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 4 marks, 1 runs, 268912 normalized boundary assignments -/
def P1816 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(0, 3), (0, 4), (1, 3), (5, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(5, 1)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1816 : List ℕ := [134245, 88467, 13569, 58573, 67350, 144230, 21124, 182698, 206065, 35467, 103260, 215155, 107805, 168622, 26690, 90844, 137070, 44253, 84915, 158797, 47466, 219651, 177670, 153009, 9505, 222409, 55955, 21172, 104792, 52107, 13609, 47426, 125021, 106781, 205552, 103252, 181678, 205555, 181672, 215147, 190530, 112128]

def B1816 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1816 : coverage (radices P1816.kinds) P1816.rules W1816 ||| exceptions B1816 = Slice.ones (radices P1816.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 4 marks, 1 runs, 268912 normalized boundary assignments -/
def P1817 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(0, 3), (0, 4), (4, 1), (3, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(5, 1)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1817 : List ℕ := [26690, 144230, 35467, 67350, 58573, 134245, 88467, 21124, 107821, 218673, 205552, 179242, 181672, 125468, 125464, 177686, 222409, 185910, 215131, 149326, 186770, 113709, 76707, 223771, 13569, 111460, 168630, 58565, 109861, 165518, 178178, 55963, 44261, 223755, 218113, 198739, 70388, 39251, 70340, 185014, 79638, 132686]

def B1817 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1817 : coverage (radices P1817.kinds) P1817.rules W1817 ||| exceptions B1817 = Slice.ones (radices P1817.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 4 marks, 1 runs, 268912 normalized boundary assignments -/
def P1818 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(0, 3), (0, 4), (4, 1), (4, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(5, 1)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1818 : List ℕ := [26690, 35467, 144230, 88467, 58573, 21124, 67350, 134245, 140717, 218673, 181672, 74484, 179242, 13569, 169494, 215563, 39258, 218672, 125989, 111460, 109605, 206025, 198739, 148905, 38125, 115568, 124165, 4772, 177718, 149326, 164534, 76187, 90820, 223768, 168630, 134253, 213107, 189960, 21172]

def B1818 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1818 : coverage (radices P1818.kinds) P1818.rules W1818 ||| exceptions B1818 = Slice.ones (radices P1818.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 4 marks, 1 runs, 268912 normalized boundary assignments -/
def P1819 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(0, 3), (0, 4), (4, 1), (5, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(5, 1)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1819 : List ℕ := [26690, 144230, 35467, 88467, 13569, 58573, 134245, 67350, 39258, 74484, 148905, 111460, 21124, 206025, 182674, 179242, 103236, 181672, 164534, 223771, 47442, 107821, 152969, 125997, 4772, 79670, 164518, 215131, 113709, 90852, 55963, 206017, 198747, 18514, 205105, 185910, 218673, 205552, 9481, 152230, 115568, 177674]

def B1819 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1819 : coverage (radices P1819.kinds) P1819.rules W1819 ||| exceptions B1819 = Slice.ones (radices P1819.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 4 marks, 1 runs, 268912 normalized boundary assignments -/
def P1820 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(0, 3), (0, 4), (3, 2), (4, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(5, 1)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1820 : List ℕ := [21124, 58573, 67350, 144230, 35467, 134245, 88467, 13569, 178178, 148905, 74484, 169494, 26690, 109605, 215563, 39258, 40173, 76699, 186770, 149366, 111460, 99597, 165526, 43739, 199243, 190490, 83894, 138605, 119300, 213107, 144809, 206939, 86772, 176774, 142241, 84875, 123917, 132694, 125468, 218673, 78598, 116040, 12930]

def B1820 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1820 : coverage (radices P1820.kinds) P1820.rules W1820 ||| exceptions B1820 = Slice.ones (radices P1820.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 4 marks, 1 runs, 268912 normalized boundary assignments -/
def P1821 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(0, 3), (0, 4), (3, 2), (5, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(5, 1)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1821 : List ℕ := [13569, 88467, 134245, 35467, 144230, 21124, 58573, 67350, 148905, 74484, 39258, 218673, 26690, 186770, 176646, 104792, 106781, 208096, 185910, 169622, 215627, 123909, 84875, 113709, 137046, 44261, 214089, 168110, 51058, 203099, 142241, 77027, 111460, 223771, 40301, 108336, 90820, 34061, 11172, 39259, 67667, 182158, 187408, 104277, 78598]

def B1821 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1821 : coverage (radices P1821.kinds) P1821.rules W1821 ||| exceptions B1821 = Slice.ones (radices P1821.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 4 marks, 1 runs, 268912 normalized boundary assignments -/
def P1822 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(0, 3), (0, 4), (4, 2), (5, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(5, 1)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1822 : List ℕ := [21124, 144230, 67350, 58573, 35467, 88467, 134245, 13569, 148905, 74484, 26690, 39258, 222409, 123716, 178562, 223771, 109605, 169494, 213107, 181672, 144809, 125468, 205552, 86772, 179242, 51018, 218305, 104792, 168110, 215563, 39259, 148342, 142241, 40149, 124165, 88147, 113709, 11172, 70894, 173872, 25220, 91340, 176774, 21697]

def B1822 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1822 : coverage (radices P1822.kinds) P1822.rules W1822 ||| exceptions B1822 = Slice.ones (radices P1822.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 4 marks, 1 runs, 268912 normalized boundary assignments -/
def P1823 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(0, 3), (5, 0), (1, 3), (3, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(5, 1)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1823 : List ℕ := [134245, 88467, 26690, 35467, 219699, 58573, 67350, 21124, 177710, 144230, 125981, 13569, 111430, 107805, 70364, 186771, 137070, 111913, 165526, 47466, 199243, 206065, 44253, 222405, 84915, 168622, 186755, 142241, 218673, 100110, 134229, 139697, 181672, 101669, 199763, 67342, 104792, 166566, 45418, 216168, 1814, 199779, 131149]

def B1823 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1823 : coverage (radices P1823.kinds) P1823.rules W1823 ||| exceptions B1823 = Slice.ones (radices P1823.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 4 marks, 1 runs, 268912 normalized boundary assignments -/
def P1824 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(0, 3), (5, 0), (1, 3), (4, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(5, 1)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1824 : List ℕ := [26690, 35467, 88467, 134245, 144230, 58573, 219699, 67350, 125981, 13569, 177710, 21124, 223322, 185012, 111913, 215155, 168622, 107805, 70364, 51562, 140721, 44261, 1814, 84915, 206065, 182698, 145262, 111430, 60621, 99597, 215603, 178562, 109605, 67342, 51571, 186899]

def B1824 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1824 : coverage (radices P1824.kinds) P1824.rules W1824 ||| exceptions B1824 = Slice.ones (radices P1824.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 4 marks, 1 runs, 268912 normalized boundary assignments -/
def P1825 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(0, 3), (5, 0), (4, 1), (3, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(5, 1)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1825 : List ℕ := [134245, 88467, 13569, 35467, 67350, 21124, 58573, 144230, 125997, 51546, 223322, 177718, 164518, 99597, 26690, 222413, 168582, 70388, 219659, 186771, 111462, 209961, 198739, 145230, 72916, 125468, 140713, 88995, 168110, 116592, 179242, 181672, 53940, 88987, 134229, 1806, 2723, 119348, 120337, 211489, 155757, 178178, 111110]

def B1825 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1825 : coverage (radices P1825.kinds) P1825.rules W1825 ||| exceptions B1825 = Slice.ones (radices P1825.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 4 marks, 1 runs, 268912 normalized boundary assignments -/
def P1826 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(0, 3), (5, 0), (4, 1), (4, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(5, 1)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1826 : List ℕ := [26690, 35467, 134245, 13569, 67350, 88467, 58573, 144230, 51546, 86772, 219675, 111913, 177718, 21124, 164518, 215563, 140713, 198739, 107781, 181672, 125468, 142241, 179242, 206025, 169494, 164534, 136054, 103268, 222405, 158805, 125997, 218673, 72604, 72916, 111430, 3157, 223298, 217203, 67382, 13609, 112142]

def B1826 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1826 : coverage (radices P1826.kinds) P1826.rules W1826 ||| exceptions B1826 = Slice.ones (radices P1826.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 4 marks, 1 runs, 268912 normalized boundary assignments -/
def P1827 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(0, 3), (5, 0), (3, 2), (4, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(5, 1)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1827 : List ℕ := [13569, 134245, 67350, 35467, 21124, 144230, 58573, 88467, 59738, 169494, 109605, 26690, 185012, 111913, 199243, 205552, 213747, 165526, 101669, 144809, 215563, 84875, 104792, 125468, 90820, 72606, 55443, 175000, 144745, 137046, 219139, 156749, 108341, 83371, 49322, 100181, 76704, 35555, 183179, 43229, 70894, 111366, 178178]

def B1827 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1827 : coverage (radices P1827.kinds) P1827.rules W1827 ||| exceptions B1827 = Slice.ones (radices P1827.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 4 marks, 1 runs, 268912 normalized boundary assignments -/
def P1828 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(0, 3), (1, 3), (3, 2), (4, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(5, 1)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1828 : List ℕ := [13569, 88467, 134245, 58573, 67350, 35467, 144230, 26690, 125981, 219699, 177710, 21124, 84915, 44253, 137070, 215563, 109605, 182706, 168622, 218305, 206041, 51562, 164502, 70364, 199243, 109861, 99597, 144745, 164518, 215667, 108336, 108341, 35155, 132686, 68387, 35989, 47426, 140705]

def B1828 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1828 : coverage (radices P1828.kinds) P1828.rules W1828 ||| exceptions B1828 = Slice.ones (radices P1828.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 4 marks, 1 runs, 268912 normalized boundary assignments -/
def P1829 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(0, 3), (1, 3), (3, 2), (5, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(5, 1)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1829 : List ℕ := [35467, 144230, 26690, 88467, 134245, 13569, 177710, 67350, 219699, 182698, 58573, 21124, 125981, 103260, 206065, 71510, 215155, 168622, 107805, 47466, 142565, 70364, 140721, 58565, 199435, 199243, 101541, 44253, 132173, 177702, 67342, 165654, 165462, 168662, 199307, 68387, 79718, 137070, 35491, 101645, 144425]

def B1829 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1829 : coverage (radices P1829.kinds) P1829.rules W1829 ||| exceptions B1829 = Slice.ones (radices P1829.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 4 marks, 1 runs, 268912 normalized boundary assignments -/
def P1830 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(0, 3), (1, 3), (4, 2), (5, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(5, 1)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1830 : List ℕ := [13569, 88467, 134245, 58573, 67350, 144230, 26690, 35467, 182698, 103260, 21124, 206065, 144809, 59738, 86772, 215563, 107805, 168622, 215155, 52107, 177710, 219699, 137070, 125981, 47466, 70364, 205552, 179242, 72916, 99621, 218673, 180338, 169494, 67342, 218305, 109597, 47426, 18794, 180912]

def B1830 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1830 : coverage (radices P1830.kinds) P1830.rules W1830 ||| exceptions B1830 = Slice.ones (radices P1830.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 4 marks, 1 runs, 268912 normalized boundary assignments -/
def P1831 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(0, 3), (4, 1), (3, 2), (4, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(5, 1)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1831 : List ℕ := [13569, 88467, 134245, 67350, 35467, 21124, 58573, 144230, 26690, 140713, 169494, 215563, 109605, 44269, 198739, 125989, 219675, 70388, 177718, 101669, 84875, 164534, 198747, 60653, 206017, 137046, 103268, 107821, 51538, 144745, 79670, 21172, 137078, 59738, 152969, 88987, 44261, 103236, 109344, 8281, 206449]

def B1831 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1831 : coverage (radices P1831.kinds) P1831.rules W1831 ||| exceptions B1831 = Slice.ones (radices P1831.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 4 marks, 1 runs, 268912 normalized boundary assignments -/
def P1832 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(0, 3), (4, 1), (3, 2), (5, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(5, 1)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1832 : List ℕ := [13569, 88467, 134245, 35467, 67350, 21124, 58573, 144230, 26690, 140713, 125997, 177718, 198747, 99629, 169622, 104792, 213107, 164534, 109861, 26714, 205552, 179242, 209929, 125989, 190546, 47442, 206025, 137078, 168110, 13609, 119476, 59610, 84875, 199331, 206017, 90820, 174488, 144198, 68387, 72412, 21172, 58050, 205041]

def B1832 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1832 : coverage (radices P1832.kinds) P1832.rules W1832 ||| exceptions B1832 = Slice.ones (radices P1832.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 4 marks, 1 runs, 268912 normalized boundary assignments -/
def P1833 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(0, 3), (4, 1), (4, 2), (5, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(5, 1)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1833 : List ℕ := [13569, 134245, 88467, 58573, 67350, 21124, 144230, 35467, 26690, 140713, 59738, 86772, 104792, 177686, 218673, 206025, 158829, 218305, 215131, 103268, 177718, 182658, 152969, 125468, 44261, 210185, 182674, 107821, 71510, 125989, 51546, 4836, 119460, 79638, 215563, 79670, 198747, 172768, 182362, 108085, 205632]

def B1833 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1833 : coverage (radices P1833.kinds) P1833.rules W1833 ||| exceptions B1833 = Slice.ones (radices P1833.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 4 marks, 1 runs, 268912 normalized boundary assignments -/
def P1834 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(0, 3), (3, 2), (4, 2), (5, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(5, 1)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1834 : List ℕ := [13569, 88467, 134245, 67350, 58573, 26690, 35467, 144230, 21124, 144809, 169494, 59738, 119348, 198739, 99597, 164518, 215563, 104792, 168110, 204008, 106781, 52107, 213747, 72916, 70894, 205552, 84875, 215627, 178178, 123716, 41781, 216171, 219139, 21252, 209921, 136622, 142241, 183400, 139377, 35155, 105116, 205041, 116104, 170384, 205081]

def B1834 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1834 : coverage (radices P1834.kinds) P1834.rules W1834 ||| exceptions B1834 = Slice.ones (radices P1834.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 4 marks, 1 runs, 268912 normalized boundary assignments -/
def P1835 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(0, 3), (0, 4), (5, 0), (4, 1)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(3, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1835 : List ℕ := [119300, 156749, 215627, 144745, 218113, 132686, 68387, 78630, 178178, 55443, 35989, 71414, 59610, 176646, 86964, 123909, 142765, 14610, 9481, 215131, 40149, 21641, 612, 112898, 1161, 148873, 74468, 190466, 39250, 150347, 34962, 185473, 109861, 75510, 221764, 116077, 123396, 13577, 219659, 66342, 145270, 219139, 201412, 25188, 181126]

def B1835 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1835 : coverage (radices P1835.kinds) P1835.rules W1835 ||| exceptions B1835 = Slice.ones (radices P1835.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 4 marks, 1 runs, 268912 normalized boundary assignments -/
def P1836 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(0, 3), (0, 4), (5, 0), (5, 1)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(3, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1836 : List ℕ := [176646, 59610, 68387, 156749, 219139, 66342, 218113, 109861, 148086, 86964, 144745, 35989, 55443, 215627, 119300, 2322, 38061, 1806, 76699, 178178, 1161, 169622, 105837, 74484, 612, 134229, 123909, 38614, 148873, 223963, 39258, 13609, 26714, 114029, 69854, 208096, 182198, 2323, 214600, 153526, 21172, 80678, 17481, 35491, 112646, 40082]

def B1836 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1836 : coverage (radices P1836.kinds) P1836.rules W1836 ||| exceptions B1836 = Slice.ones (radices P1836.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 4 marks, 1 runs, 268912 normalized boundary assignments -/
def P1837 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(0, 3), (0, 4), (5, 0), (4, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(3, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1837 : List ℕ := [119300, 156749, 215627, 144745, 218113, 132686, 68387, 78630, 178178, 55443, 35989, 59610, 74468, 176646, 86964, 123909, 39250, 148873, 109861, 38614, 2322, 219139, 1161, 169622, 150347, 221764, 59738, 86772, 77221, 144809, 612, 105837, 22674, 207579, 39122, 190466, 76059, 165782, 66342, 176774, 221700, 177153, 2130, 112642, 156745]

def B1837 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1837 : coverage (radices P1837.kinds) P1837.rules W1837 ||| exceptions B1837 = Slice.ones (radices P1837.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 4 marks, 1 runs, 268912 normalized boundary assignments -/
def P1838 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(0, 3), (0, 4), (5, 0), (5, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(3, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1838 : List ℕ := [176646, 59610, 68387, 156749, 219139, 66342, 218113, 1161, 39771, 215627, 109861, 123396, 2322, 39250, 185473, 150411, 86964, 75510, 221892, 148086, 178178, 612, 123909, 107300, 35989, 144745, 148873, 77221, 169622, 105837, 214089, 186499, 69854, 75504, 113701, 59418, 116077, 186754, 76507, 156877, 112962, 185729, 199307, 76059, 149390, 177153, 111428]

def B1838 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1838 : coverage (radices P1838.kinds) P1838.rules W1838 ||| exceptions B1838 = Slice.ones (radices P1838.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 4 marks, 1 runs, 268912 normalized boundary assignments -/
def P1839 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(0, 3), (0, 4), (4, 1), (5, 1)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(3, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1839 : List ℕ := [119300, 156749, 178178, 35989, 144745, 76059, 123909, 148086, 55443, 132686, 38061, 75510, 169622, 84875, 209921, 59610, 68387, 101669, 40277, 86964, 145270, 52059, 26714, 168630, 14610, 74468, 114029, 215627, 43747, 1161, 35483, 17994, 612, 219139, 69854, 22674, 37021, 214089, 40173, 186262, 177718, 6812, 60123, 123396]

def B1839 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1839 : coverage (radices P1839.kinds) P1839.rules W1839 ||| exceptions B1839 = Slice.ones (radices P1839.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 4 marks, 1 runs, 268912 normalized boundary assignments -/
def P1840 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(0, 3), (0, 4), (4, 1), (4, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(3, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1840 : List ℕ := [34963, 109861, 123396, 71414, 59610, 78630, 35989, 68387, 76707, 156749, 178178, 55443, 132686, 218113, 52059, 86964, 169622, 144745, 40277, 215627, 142765, 149326, 132173, 66342, 123909, 74468, 148873, 119300, 39250, 209921, 190466, 137078, 177686, 51867, 182658, 40085, 219659, 44269, 76579, 149070, 60251, 50349]

def B1840 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1840 : coverage (radices P1840.kinds) P1840.rules W1840 ||| exceptions B1840 = Slice.ones (radices P1840.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 4 marks, 1 runs, 268912 normalized boundary assignments -/
def P1841 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(0, 3), (0, 4), (4, 1), (5, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(3, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1841 : List ℕ := [119300, 156749, 178178, 35989, 144745, 52059, 55443, 132686, 123909, 14610, 169622, 75510, 86964, 9481, 215627, 142765, 59610, 74468, 218113, 182674, 176646, 68387, 148873, 219139, 78630, 71414, 209921, 103268, 39250, 109861, 190466, 111428, 222401, 125989, 39771, 186498, 177686, 76507, 25673, 103044, 152969]

def B1841 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1841 : coverage (radices P1841.kinds) P1841.rules W1841 ||| exceptions B1841 = Slice.ones (radices P1841.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 4 marks, 1 runs, 268912 normalized boundary assignments -/
def P1842 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(0, 3), (0, 4), (5, 1), (4, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(3, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1842 : List ℕ := [176646, 59610, 68387, 215627, 218113, 132686, 38061, 86964, 78630, 156749, 190466, 149366, 55443, 165526, 44261, 76699, 119300, 150957, 219139, 109861, 35989, 144745, 25673, 148086, 123909, 39771, 2130, 75995, 181174, 13092, 111661, 123396, 186514, 76571, 186294, 60251, 67278, 148873, 186386, 38253, 6290, 223947, 177030, 132429, 178178]

def B1842 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1842 : coverage (radices P1842.kinds) P1842.rules W1842 ||| exceptions B1842 = Slice.ones (radices P1842.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 4 marks, 1 runs, 268912 normalized boundary assignments -/
def P1843 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(0, 3), (0, 4), (5, 1), (5, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(3, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1843 : List ℕ := [176646, 156749, 68387, 218113, 86964, 132686, 215627, 1161, 35091, 76059, 149366, 612, 40173, 75510, 178178, 150957, 169622, 210177, 111460, 123909, 148873, 103789, 35989, 6290, 39771, 78630, 219139, 119300, 101669, 26714, 207579, 74468, 2194, 148086, 140214, 47426, 84811, 71899, 223235, 17481, 111364, 58565, 13609, 207067, 88451]

def B1843 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1843 : coverage (radices P1843.kinds) P1843.rules W1843 ||| exceptions B1843 = Slice.ones (radices P1843.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 4 marks, 1 runs, 268912 normalized boundary assignments -/
def P1844 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(0, 3), (5, 0), (4, 1), (5, 1)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(3, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1844 : List ℕ := [209921, 132686, 190466, 33965, 86964, 123396, 55443, 78630, 25188, 142765, 169622, 59610, 21641, 156749, 68387, 109861, 219139, 614, 42221, 134229, 144745, 145270, 112962, 14610, 176646, 215627, 107821, 88987, 35491, 123909, 44261, 69852, 47442, 187796, 215131, 109344, 57562, 203480, 86452, 21172, 158829, 110633, 214091, 168630, 150347, 222730, 185473, 37100, 72940, 147562]

def B1844 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1844 : coverage (radices P1844.kinds) P1844.rules W1844 ||| exceptions B1844 = Slice.ones (radices P1844.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 4 marks, 1 runs, 268912 normalized boundary assignments -/
def P1845 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(0, 3), (5, 0), (4, 1), (4, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(3, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1845 : List ℕ := [119300, 156749, 215627, 68387, 78630, 123909, 132686, 142765, 144745, 219139, 55443, 1165, 86964, 176646, 59610, 35989, 71414, 209921, 190466, 14610, 86772, 152969, 25188, 185473, 215131, 215755, 123652, 59738, 109861, 221764, 150411, 140681, 34963, 112898, 614, 184964, 217604, 77029, 117058, 177281, 219659, 111913, 125989, 177153, 217668, 25741]

def B1845 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1845 : coverage (radices P1845.kinds) P1845.rules W1845 ||| exceptions B1845 = Slice.ones (radices P1845.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 4 marks, 1 runs, 268912 normalized boundary assignments -/
def P1846 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(0, 3), (5, 0), (4, 1), (5, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(3, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1846 : List ℕ := [176646, 59610, 68387, 142765, 215627, 78630, 21641, 218113, 156749, 190466, 144745, 119428, 132686, 112898, 123396, 86964, 52059, 25188, 14610, 77221, 185729, 221892, 71414, 55443, 169622, 47442, 152969, 219139, 123909, 35989, 109861, 215883, 150347, 168630, 109989, 214600, 77029, 198221, 185473, 166163, 51610, 206017, 35611, 213571]

def B1846 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1846 : coverage (radices P1846.kinds) P1846.rules W1846 ||| exceptions B1846 = Slice.ones (radices P1846.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 4 marks, 1 runs, 268912 normalized boundary assignments -/
def P1847 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(0, 3), (5, 0), (5, 1), (4, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(3, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1847 : List ℕ := [209921, 132686, 190466, 78630, 86964, 123396, 55443, 101669, 169622, 156749, 35989, 199243, 68387, 59610, 144745, 169878, 109605, 215755, 21172, 26714, 13609, 219139, 77221, 44261, 59738, 151985, 222413, 185473, 150347, 67278, 3157, 148080, 69852, 171152, 112898, 109408, 49514, 11041, 221764, 152961, 176642, 166539, 38062, 86772, 123908, 47234, 145730, 38614, 217604, 214600, 25741, 15458, 112641]

def B1847 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1847 : coverage (radices P1847.kinds) P1847.rules W1847 ||| exceptions B1847 = Slice.ones (radices P1847.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 4 marks, 1 runs, 268912 normalized boundary assignments -/
def P1848 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(0, 3), (5, 0), (5, 1), (5, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(3, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1848 : List ℕ := [199243, 165526, 101669, 38614, 144745, 132173, 68387, 176646, 59610, 34963, 132686, 86964, 1165, 66150, 2323, 209921, 178178, 614, 69854, 3157, 186771, 123909, 111430, 77221, 2723, 1814, 101541, 150347, 203480, 67342, 104278, 21172, 49515, 214088, 99110, 152961, 221210, 50034, 71902, 222277, 187796, 1686, 205017, 174000, 39772, 141237, 112897, 2131, 119300, 166539, 109989, 39262, 3349, 5846, 70892, 77870]

def B1848 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1848 : coverage (radices P1848.kinds) P1848.rules W1848 ||| exceptions B1848 = Slice.ones (radices P1848.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 4 marks, 1 runs, 268912 normalized boundary assignments -/
def P1849 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(0, 3), (4, 1), (5, 1), (4, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(3, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1849 : List ℕ := [144745, 219139, 35989, 109861, 71414, 156749, 55443, 78630, 123396, 68387, 131702, 209921, 136054, 59610, 178178, 88987, 169622, 44261, 21641, 86964, 132686, 101669, 215627, 21156, 123909, 137046, 176646, 215131, 25188, 14610, 142765, 214728, 139697, 86772, 13609, 9481, 59738, 36077, 171152, 49514, 183698, 55971, 109408, 84379, 14089, 179234, 116752]

def B1849 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1849 : coverage (radices P1849.kinds) P1849.rules W1849 ||| exceptions B1849 = Slice.ones (radices P1849.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 4 marks, 1 runs, 268912 normalized boundary assignments -/
def P1850 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(0, 3), (4, 1), (5, 1), (5, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(3, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1850 : List ℕ := [209921, 66342, 86964, 132686, 190466, 33965, 142765, 215627, 169622, 109861, 55443, 145270, 123396, 156749, 71414, 21641, 25188, 14610, 88987, 59610, 199435, 176646, 107821, 47442, 21172, 190530, 13577, 152969, 118120, 90332, 169718, 109989, 26714, 79670, 101477, 165654, 139697, 55963, 203480, 84811, 42221, 144705, 217113, 199331, 119812, 35611, 45418, 201440, 215883]

def B1850 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1850 : coverage (radices P1850.kinds) P1850.rules W1850 ||| exceptions B1850 = Slice.ones (radices P1850.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 4 marks, 1 runs, 268912 normalized boundary assignments -/
def P1851 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(0, 3), (0, 4), (5, 0), (1, 3)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(4, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1851 : List ℕ := [119620, 157069, 210113, 199179, 55635, 78566, 190850, 165398, 6226, 8868, 17673, 116013, 79654, 76707, 39258, 70364, 44253, 132942, 144809, 158797, 132493, 9505, 202843, 4756, 55634, 43675, 38125, 86772, 223322, 148905, 180918, 47466, 134221, 176774, 66278, 211010, 83766, 185729, 111873, 33430, 140150, 187009, 184497]

def B1851 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1851 : coverage (radices P1851.kinds) P1851.rules W1851 ||| exceptions B1851 = Slice.ones (radices P1851.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 4 marks, 1 runs, 268912 normalized boundary assignments -/
def P1852 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(0, 3), (0, 4), (5, 0), (5, 1)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(4, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1852 : List ℕ := [119620, 157069, 165398, 78566, 190850, 210113, 55635, 199179, 6226, 8868, 17673, 101413, 39258, 148905, 74484, 26714, 13609, 39579, 172726, 134229, 150637, 76187, 184966, 148342, 223298, 111913, 124165, 202842, 176774, 77029, 123716, 186770, 676, 36053, 184964, 152961, 88451, 221892, 144198]

def B1852 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1852 : coverage (radices P1852.kinds) P1852.rules W1852 ||| exceptions B1852 = Slice.ones (radices P1852.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 4 marks, 1 runs, 268912 normalized boundary assignments -/
def P1853 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(0, 3), (0, 4), (5, 0), (3, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(4, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1853 : List ℕ := [119620, 157069, 101413, 210113, 17673, 78566, 190850, 199179, 6226, 55635, 8868, 165398, 132173, 202843, 40149, 78630, 148873, 215627, 111873, 149326, 184964, 43675, 39250, 34963, 74468, 116013, 66342, 93084, 10913, 218177, 178562, 169616, 82227, 124164, 52458, 169622, 223298, 176770, 76699, 22674, 153456, 217604, 222212, 111424, 176774]

def B1853 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1853 : coverage (radices P1853.kinds) P1853.rules W1853 ||| exceptions B1853 = Slice.ones (radices P1853.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 4 marks, 1 runs, 268912 normalized boundary assignments -/
def P1854 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(0, 3), (0, 4), (5, 0), (5, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(4, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1854 : List ℕ := [119620, 157069, 165398, 78566, 190850, 199179, 17673, 210113, 8868, 83766, 55635, 101413, 6226, 43675, 138349, 59802, 116013, 202843, 172726, 40149, 86900, 76187, 149326, 66278, 177409, 111873, 217732, 74468, 111430, 22610, 178562, 190530, 124994, 35154, 218305, 148873, 170386, 119428, 38742, 78564]

def B1854 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1854 : coverage (radices P1854.kinds) P1854.rules W1854 ||| exceptions B1854 = Slice.ones (radices P1854.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 4 marks, 1 runs, 268912 normalized boundary assignments -/
def P1855 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(0, 3), (0, 4), (1, 3), (5, 1)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(4, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1855 : List ℕ := [101413, 55635, 157069, 210113, 119620, 78566, 190850, 165398, 83766, 8868, 17673, 6226, 84915, 199179, 44253, 158797, 140721, 70364, 55955, 51563, 172726, 137070, 13609, 148342, 26714, 47426, 43675, 76707, 38125, 116013, 86772, 144809, 198739, 105517, 22610, 42229, 157057]

def B1855 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1855 : coverage (radices P1855.kinds) P1855.rules W1855 ||| exceptions B1855 = Slice.ones (radices P1855.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 4 marks, 1 runs, 268912 normalized boundary assignments -/
def P1856 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(0, 3), (0, 4), (1, 3), (3, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(4, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1856 : List ℕ := [55635, 101413, 210113, 157069, 119620, 78566, 190850, 165398, 8868, 17673, 6226, 79654, 202843, 84915, 44253, 149326, 158797, 199179, 43675, 132173, 38125, 172726, 68387, 186770, 169622, 60637, 123396, 59738, 9505, 215755, 34963, 109861, 76707, 218113, 12964, 4756, 144489, 169494, 2186]

def B1856 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1856 : coverage (radices P1856.kinds) P1856.rules W1856 ||| exceptions B1856 = Slice.ones (radices P1856.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 4 marks, 1 runs, 268912 normalized boundary assignments -/
def P1857 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(0, 3), (0, 4), (1, 3), (5, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(4, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1857 : List ℕ := [119620, 157069, 165398, 78566, 190850, 55635, 199179, 138349, 83766, 210113, 43675, 116013, 172726, 202843, 101413, 149326, 74484, 148905, 39258, 222409, 55955, 2130, 76187, 1289, 12964, 158797, 89011, 109605, 218369, 68515, 36053, 22610, 9505, 135278, 214217, 10913, 38125, 676, 111236, 107364, 169494, 117096, 57626]

def B1857 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1857 : coverage (radices P1857.kinds) P1857.rules W1857 ||| exceptions B1857 = Slice.ones (radices P1857.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 4 marks, 1 runs, 268912 normalized boundary assignments -/
def P1858 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(0, 3), (0, 4), (5, 1), (3, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(4, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1858 : List ℕ := [119620, 165398, 78566, 190850, 157069, 55635, 8868, 210113, 6226, 199179, 17673, 101413, 215627, 169622, 109861, 202843, 116013, 43675, 149366, 40173, 172726, 144809, 76699, 74484, 39258, 156749, 66342, 219203, 138325, 141238, 26714, 176774, 148873, 119300, 123716, 132429]

def B1858 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1858 : coverage (radices P1858.kinds) P1858.rules W1858 ||| exceptions B1858 = Slice.ones (radices P1858.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 4 marks, 1 runs, 268912 normalized boundary assignments -/
def P1859 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(0, 3), (0, 4), (5, 1), (5, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(4, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1859 : List ℕ := [119620, 157069, 165398, 78566, 190850, 55635, 101413, 210113, 138349, 43675, 199179, 83766, 84875, 137046, 44261, 202843, 116013, 172726, 59802, 8868, 6226, 78564, 17673, 153457, 202840, 184966, 111877, 76187, 17705, 21172, 47426, 149326, 70892, 2130, 132942, 37034, 111876, 141173]

def B1859 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1859 : coverage (radices P1859.kinds) P1859.rules W1859 ||| exceptions B1859 = Slice.ones (radices P1859.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

end Seven.GateG1
