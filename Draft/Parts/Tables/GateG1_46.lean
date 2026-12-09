module

public import Draft.Parts.Kernel.RowSplit

@[expose] public section

/-!
# Gate tables of the single clusters, part 46

For each stencil `P i` the words `W i` (colourings of the core, three bits per vertex) cover every normalized
boundary assignment except the indices `B i` (`T i`); `S i` gives a directed request for every sign pattern of the
ports that allows an exceptional index (`plan i`).  Large tables are checked in slices of their leading digits
(`N i_t…`, see `Parts.Kernel.RowSplit`).
-/
namespace Seven.GateG1
open Seven.GateMirror
local notation "ℕ" => Nat
set_option Elab.async false
/-- K33_0: 6 marks, 0 runs, 1075648 normalized boundary assignments -/
def P839 : Stencil := ⟨[], [(3, 0), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(3, 0), (5, 0), (1, 3), (4, 1), (3, 2), (5, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([] : List (ℕ × ℕ)) then .run else .direct⟩

def W839 : List ℕ := [3155, 39582, 154033, 119812, 222733, 13090, 187411, 76185, 124420, 2726, 50026, 104300, 11489, 113705, 59930, 150635, 80422, 70876, 34581, 183218, 25676, 87476, 170646, 133710, 219137, 221890, 208089, 5780, 145769, 199755, 141237, 38124, 186769, 72414, 35987, 150410, 121217, 184500, 170128, 132685, 148338, 91364, 1805, 15649, 107296, 214091, 74469, 206016, 178694, 185876, 209730, 52587, 4244, 176642, 182656, 221277, 38740, 60634, 68382, 178177, 134251, 124460, 112961, 198413, 89011, 110894, 222404, 92892, 104808, 41245, 23700, 75573, 100133, 3349, 45906, 191042, 2125, 117122, 93405, 2723, 99, 32923]

def B839 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T839 : coverage (radices P839.kinds) P839.rules W839 ||| exceptions B839 = Slice.ones (radices P839.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_0: 5 marks, 0 runs, 76832 normalized boundary assignments -/
def P840 : Stencil := ⟨[], [(3, 0), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(5, 0), (1, 3), (4, 1), (4, 2), (5, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([] : List (ℕ × ℕ)) then .run else .direct⟩

def W840 : List ℕ := [204889, 190978, 154033, 104300, 170646, 50026, 86324, 170390, 57498, 211265, 180402, 216139, 124164, 197899, 143465, 40168, 76185, 120324, 178738, 176770, 49322, 151729, 76696, 38124, 219225, 58074, 211969, 100133, 166294, 149360, 184465, 178566, 148338, 150632, 57514, 205065]

def B840 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T840 : coverage (radices P840.kinds) P840.rules W840 ||| exceptions B840 = Slice.ones (radices P840.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_0: 6 marks, 0 runs, 1075648 normalized boundary assignments -/
def P841 : Stencil := ⟨[], [(3, 0), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(3, 0), (5, 0), (1, 3), (4, 1), (4, 2), (5, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([] : List (ℕ × ℕ)) then .run else .direct⟩

def W841 : List ℕ := [76185, 221890, 15010, 219201, 146537, 185908, 68835, 183218, 38124, 39582, 19082, 157517, 187409, 208089, 141745, 185732, 58074, 15457, 1805, 141173, 223754, 36051, 220161, 25804, 68518, 22929, 124421, 104300, 178690, 132941, 22292, 124164, 176770, 150635, 70876, 13154, 11489, 113705, 59930, 148338, 108325, 52459, 5972, 87284, 113186, 222412, 65830, 107360, 75573, 45930, 141705, 32915, 166582, 187411, 14089, 199771, 134251, 112961, 21156, 109665, 173488, 110894, 211969, 74480, 144234, 182656, 108333, 211009, 50411, 120068, 19338, 206040, 214536, 165974, 27724, 145769, 17106, 134219]

def B841 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T841 : coverage (radices P841.kinds) P841.rules W841 ||| exceptions B841 = Slice.ones (radices P841.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_0: 5 marks, 0 runs, 76832 normalized boundary assignments -/
def P842 : Stencil := ⟨[], [(3, 0), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(5, 0), (4, 1), (5, 1), (3, 2), (4, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([] : List (ℕ × ℕ)) then .run else .direct⟩

def W842 : List ℕ := [204889, 124933, 87860, 170390, 45922, 180914, 217603, 214091, 141721, 190986, 219201, 120340, 176770, 90396, 212001, 119812, 180658, 210945, 191002, 49514, 170134, 100109, 181122, 176642, 208097, 45226, 181170, 141401, 219137, 69852, 123717, 199763, 141657]

def B842 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T842 : coverage (radices P842.kinds) P842.rules W842 ||| exceptions B842 = Slice.ones (radices P842.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_0: 6 marks, 0 runs, 1075648 normalized boundary assignments -/
def P843 : Stencil := ⟨[], [(3, 0), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(3, 0), (5, 0), (4, 1), (5, 1), (3, 2), (4, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([] : List (ℕ × ℕ)) then .run else .direct⟩

def W843 : List ℕ := [206937, 123908, 15649, 187411, 157517, 103788, 19082, 87860, 52459, 219201, 148338, 91332, 111458, 36051, 222733, 39582, 76185, 15138, 132941, 11361, 166566, 223770, 38124, 22164, 153985, 185876, 26380, 45890, 178722, 113705, 216171, 141173, 190986, 176770, 133710, 212001, 23633, 120372, 170654, 124164, 68518, 50034, 100117, 186753, 166542, 104276, 207065, 189058, 169620, 141237, 199779, 219329, 150635, 23697, 215626, 68390, 113190, 154001, 81193, 27234, 121873, 150410, 199787, 35486, 111362, 23649, 14986]

def B843 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T843 : coverage (radices P843.kinds) P843.rules W843 ||| exceptions B843 = Slice.ones (radices P843.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_0: 6 marks, 0 runs, 1075648 normalized boundary assignments -/
def P844 : Stencil := ⟨[], [(3, 0), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(3, 0), (5, 0), (4, 1), (5, 1), (4, 2), (5, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([] : List (ℕ × ℕ)) then .run else .direct⟩

def W844 : List ℕ := [176770, 22292, 68518, 148338, 124429, 208097, 34581, 113190, 60058, 22609, 52459, 153985, 75573, 199763, 27274, 132941, 76185, 124164, 15457, 50034, 104276, 56531, 178722, 19338, 146473, 25868, 103724, 222404, 211009, 185908, 199779, 170654, 150635, 190986, 108405, 113705, 141721, 72606, 91332, 45922, 186753, 133774, 58050, 51866, 223770, 68835, 5972, 166566, 166995, 12962, 38124, 1813, 25442, 222732, 150410, 219201, 72222, 77025, 187409, 53427, 53939, 206913, 206605, 58178, 184500, 141133, 183178, 70892, 175008, 111426, 103684, 185740, 157517, 120204]

def B844 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T844 : coverage (radices P844.kinds) P844.rules W844 ||| exceptions B844 = Slice.ones (radices P844.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_0: 6 marks, 0 runs, 1075648 normalized boundary assignments -/
def P845 : Stencil := ⟨[], [(3, 0), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(3, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([] : List (ℕ × ℕ)) then .run else .direct⟩

def W845 : List ℕ := [11361, 72414, 166566, 154001, 124428, 34453, 141237, 91332, 220177, 45922, 27210, 70892, 153985, 208089, 146793, 120372, 183178, 191002, 104300, 50034, 176642, 15138, 5780, 91340, 216139, 22673, 210945, 87428, 100109, 15649, 25676, 52587, 170654, 36051, 180914, 141721, 123908, 103788, 13090, 68510, 45890, 132685, 108341, 207065, 36011, 25250, 166582, 52459, 124164, 141173, 68390, 14417, 23697, 120340, 219201, 120076, 190986, 22681, 50002, 104260, 181170, 199763, 188930, 58074, 132941, 145769, 206913, 153713, 70940, 170910, 211969]

def B845 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T845 : coverage (radices P845.kinds) P845.rules W845 ||| exceptions B845 = Slice.ones (radices P845.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_0: 6 marks, 0 runs, 1075648 normalized boundary assignments -/
def P846 : Stencil := ⟨[], [(3, 0), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(3, 0), (1, 3), (4, 1), (5, 1), (3, 2), (5, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([] : List (ℕ × ℕ)) then .run else .direct⟩

def W846 : List ℕ := [11489, 181170, 146793, 59930, 5780, 87476, 133710, 208089, 104300, 123908, 45890, 212001, 70876, 166566, 23697, 15138, 26188, 141745, 50026, 210945, 80422, 170654, 22673, 199763, 190986, 216171, 91340, 108341, 50034, 189122, 68899, 72414, 100109, 45922, 120340, 120372, 141721, 146473, 106789, 70892, 107296, 220161, 153985, 190978, 168086, 183178, 170128, 34453, 120324, 213067, 52587, 214088, 141237, 199755, 14673, 58074, 67342, 155741, 35987, 154641, 60634, 207065, 91332, 91364, 25676, 35491, 100149, 176642, 125476, 151729, 11041, 53907, 183170, 46610, 108325, 203088, 183218, 87564, 142025, 145225, 19538, 188930, 202920]

def B846 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T846 : coverage (radices P846.kinds) P846.rules W846 ||| exceptions B846 = Slice.ones (radices P846.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_0: 6 marks, 0 runs, 1075648 normalized boundary assignments -/
def P847 : Stencil := ⟨[], [(3, 0), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(3, 0), (1, 3), (4, 1), (5, 1), (4, 2), (5, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([] : List (ℕ × ℕ)) then .run else .direct⟩

def W847 : List ℕ := [11361, 145769, 183218, 22292, 59930, 104300, 27274, 108341, 211009, 52459, 166550, 13154, 120196, 58050, 25804, 22929, 70892, 199755, 208089, 72606, 176770, 212001, 219201, 100117, 157517, 120372, 91332, 212009, 80806, 5908, 50034, 220177, 100109, 19082, 124420, 56531, 141721, 87476, 166542, 8481, 70884, 33443, 141173, 124164, 176818, 21772, 14417, 206937, 170678, 33445, 107360, 166558, 45930, 59221, 108325, 72222, 36051, 66830, 16458, 49842, 220161, 58202, 183178, 214216, 214219, 25250, 71476, 68518, 216155, 211273, 133205, 70916, 145833, 23761, 49810, 207384, 208097, 207177, 15457, 207385, 168608, 203416, 142257]

def B847 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T847 : coverage (radices P847.kinds) P847.rules W847 ||| exceptions B847 = Slice.ones (radices P847.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_0: 6 marks, 0 runs, 1075648 normalized boundary assignments -/
def P848 : Stencil := ⟨[], [(3, 0), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(3, 0), (1, 3), (4, 1), (3, 2), (4, 2), (5, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([] : List (ℕ × ℕ)) then .run else .direct⟩

def W848 : List ℕ := [22609, 100133, 211265, 52459, 87860, 60058, 15457, 103788, 25868, 80806, 189058, 132941, 70876, 35987, 183218, 27210, 145769, 5972, 120196, 211969, 58074, 141237, 11553, 36051, 13154, 181170, 219137, 25676, 22673, 219201, 87604, 22292, 25804, 87476, 123908, 176770, 104300, 59930, 52587, 72414, 27274, 22929, 207065, 68899, 157517, 189122, 19338, 13090, 207897, 80422, 199755, 211009, 12962, 72606, 68406, 208089, 124460, 188930, 49810, 58202, 87268, 145801, 68835, 70900, 176642, 123972, 141641, 15138, 58925, 27234, 201368, 20625, 143721, 117800, 182352]

def B848 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T848 : coverage (radices P848.kinds) P848.rules W848 ||| exceptions B848 = Slice.ones (radices P848.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_0: 6 marks, 0 runs, 1075648 normalized boundary assignments -/
def P849 : Stencil := ⟨[], [(3, 0), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(3, 0), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([] : List (ℕ × ℕ)) then .run else .direct⟩

def W849 : List ℕ := [11361, 35987, 123908, 141721, 132941, 80806, 181170, 60058, 13154, 141173, 19018, 212009, 91332, 120340, 26380, 219201, 190986, 176770, 36051, 120068, 15457, 22164, 199779, 191002, 87860, 103724, 72414, 166566, 211265, 207065, 108341, 52587, 134030, 70892, 220177, 216171, 141237, 132685, 5972, 176642, 133710, 153985, 11553, 58050, 212001, 70956, 52459, 199763, 191114, 50034, 72614, 103684, 104212, 87604, 211009, 208105, 146537, 154001, 26252, 154705, 27234, 68835, 103852, 145729, 87428, 14986, 51866, 183178, 68494, 141505, 141337]

def B849 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T849 : coverage (radices P849.kinds) P849.rules W849 ||| exceptions B849 = Slice.ones (radices P849.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_0: 4 marks, 1 runs, 268912 normalized boundary assignments -/
def P850 : Stencil := ⟨[], [(3, 0), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(5, 0), (1, 3), (4, 1), (5, 1)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(0, 4)] : List (ℕ × ℕ)) then .run else .direct⟩

def W850 : List ℕ := [147561, 40147, 185010, 76702, 111916, 223321, 74036, 149365, 37018, 76710, 211971, 37034, 223297, 40171, 216139, 184962, 16500, 190982, 74012, 149325, 120325, 111876, 147569, 41701, 142222, 83339, 137558, 51541, 113697, 175002, 23186, 170662, 208096, 70892, 16492, 104296, 155737, 153989, 183176, 205538, 177680, 177672]

def B850 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T850 : coverage (radices P850.kinds) P850.rules W850 ||| exceptions B850 = Slice.ones (radices P850.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_0: 4 marks, 1 runs, 268912 normalized boundary assignments -/
def P851 : Stencil := ⟨[], [(3, 0), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(5, 0), (1, 3), (4, 1), (3, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(0, 4)] : List (ℕ × ℕ)) then .run else .direct⟩

def W851 : List ℕ := [147561, 148341, 111876, 223321, 40147, 184498, 75572, 39578, 149325, 110892, 76710, 136558, 184962, 190470, 74012, 79139, 76190, 18513, 120325, 223425, 41693, 107301, 189446, 9484, 6802, 209411, 138601, 221273, 37034, 17996, 185266, 4770, 45931, 70363, 83379, 74982, 150635, 112132, 157774, 38736, 121344, 103790, 178688]

def B851 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T851 : coverage (radices P851.kinds) P851.rules W851 ||| exceptions B851 = Slice.ones (radices P851.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_0: 4 marks, 1 runs, 268912 normalized boundary assignments -/
def P852 : Stencil := ⟨[], [(3, 0), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(5, 0), (1, 3), (4, 1), (5, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(0, 4)] : List (ℕ × ℕ)) then .run else .direct⟩

def W852 : List ℕ := [147561, 76702, 185010, 223321, 111916, 40147, 74036, 149365, 37018, 8930, 108325, 211971, 6481, 17804, 216139, 174518, 50027, 4770, 201947, 223297, 170646, 111876, 18513, 9484, 184962, 152245, 149325, 137582, 38123, 190978, 120324, 83379, 147569, 51565, 72931, 140021, 37034, 142222, 208089, 53917, 125952, 11146, 215117, 14116, 113665]

def B852 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T852 : coverage (radices P852.kinds) P852.rules W852 ||| exceptions B852 = Slice.ones (radices P852.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_0: 4 marks, 1 runs, 268912 normalized boundary assignments -/
def P853 : Stencil := ⟨[], [(3, 0), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(5, 0), (4, 1), (5, 1), (3, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(0, 4)] : List (ℕ × ℕ)) then .run else .direct⟩

def W853 : List ℕ := [147561, 40147, 184498, 76702, 223321, 74036, 149325, 111916, 43229, 39578, 83339, 137558, 41698, 184962, 16500, 120373, 4265, 8474, 209923, 223425, 190470, 77024, 148341, 204009, 38123, 119812, 116596, 223768, 18513, 53941, 212011, 175002, 222728, 37034, 137561, 116076, 182662, 113184, 17484, 107269, 211488, 120341]

def B853 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T853 : coverage (radices P853.kinds) P853.rules W853 ||| exceptions B853 = Slice.ones (radices P853.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_0: 4 marks, 1 runs, 268912 normalized boundary assignments -/
def P854 : Stencil := ⟨[], [(3, 0), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(5, 0), (4, 1), (5, 1), (5, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(0, 4)] : List (ℕ × ℕ)) then .run else .direct⟩

def W854 : List ℕ := [147561, 40147, 221273, 111876, 148341, 37034, 184498, 76710, 7377, 17804, 74036, 174494, 116557, 8474, 6481, 16492, 37018, 136430, 92254, 4249, 110892, 153989, 83371, 189638, 18513, 158222, 152245, 18252, 175002, 113704, 41717, 216171, 120340, 185904, 8498, 83828, 80931, 170662, 145729, 168114, 39261, 21154, 104272, 168092, 157790, 24665]

def B854 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T854 : coverage (radices P854.kinds) P854.rules W854 ||| exceptions B854 = Slice.ones (radices P854.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_0: 4 marks, 1 runs, 268912 normalized boundary assignments -/
def P855 : Stencil := ⟨[], [(3, 0), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(5, 0), (4, 1), (3, 2), (5, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(0, 4)] : List (ℕ × ℕ)) then .run else .direct⟩

def W855 : List ℕ := [184962, 76190, 223297, 111916, 147569, 149325, 74036, 37034, 8930, 40147, 17804, 6481, 209923, 107301, 51549, 170134, 221273, 105832, 184498, 210179, 136558, 141237, 51029, 39578, 115052, 92702, 82867, 119301, 27745, 189638, 81187, 43930, 114796, 18513, 152245, 110889, 218632, 223257, 74469, 169616, 223832, 177712, 6289, 221890, 209411, 218123]

def B855 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T855 : coverage (radices P855.kinds) P855.rules W855 ||| exceptions B855 = Slice.ones (radices P855.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_0: 4 marks, 1 runs, 268912 normalized boundary assignments -/
def P856 : Stencil := ⟨[], [(3, 0), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(1, 3), (4, 1), (5, 1), (3, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(0, 4)] : List (ℕ × ℕ)) then .run else .direct⟩

def W856 : List ℕ := [147561, 185010, 40147, 76702, 223321, 38123, 149325, 75572, 39578, 111916, 148341, 111940, 76710, 74012, 184962, 149833, 137558, 223297, 37034, 92382, 209411, 221273, 111876, 120373, 224265, 189446, 41701, 70371, 147569, 58050, 168114, 115525, 112164, 204011, 17484, 116588, 6818, 40275, 171152, 26697]

def B856 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T856 : coverage (radices P856.kinds) P856.rules W856 ||| exceptions B856 = Slice.ones (radices P856.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_0: 4 marks, 1 runs, 268912 normalized boundary assignments -/
def P857 : Stencil := ⟨[], [(3, 0), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(1, 3), (4, 1), (5, 1), (5, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(0, 4)] : List (ℕ × ℕ)) then .run else .direct⟩

def W857 : List ℕ := [147561, 40147, 185010, 76702, 111916, 223321, 74036, 149365, 37018, 74982, 216139, 38123, 6481, 17804, 223297, 108325, 175002, 153989, 74012, 190978, 149325, 184962, 111876, 147569, 115573, 76710, 115565, 7377, 141749, 9996, 18513, 70878, 212009, 51565, 6818, 177664, 24665, 204011, 37034, 6802, 177712, 50034]

def B857 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T857 : coverage (radices P857.kinds) P857.rules W857 ||| exceptions B857 = Slice.ones (radices P857.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_0: 4 marks, 1 runs, 268912 normalized boundary assignments -/
def P858 : Stencil := ⟨[], [(3, 0), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(1, 3), (4, 1), (3, 2), (5, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(0, 4)] : List (ℕ × ℕ)) then .run else .direct⟩

def W858 : List ℕ := [147561, 148341, 111876, 223321, 40147, 184498, 75572, 6481, 76702, 149325, 184962, 74012, 38123, 18252, 8930, 39578, 17804, 76710, 46379, 190534, 186898, 71902, 211969, 37034, 221273, 174470, 43738, 120324, 15649, 118120, 158222, 27745, 125952, 41242, 138601, 82036, 76190, 92702, 186288, 154037, 19529, 219672, 112448]

def B858 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T858 : coverage (radices P858.kinds) P858.rules W858 ||| exceptions B858 = Slice.ones (radices P858.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_0: 4 marks, 1 runs, 268912 normalized boundary assignments -/
def P859 : Stencil := ⟨[], [(3, 0), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(4, 1), (5, 1), (3, 2), (5, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(0, 4)] : List (ℕ × ℕ)) then .run else .direct⟩

def W859 : List ℕ := [221273, 38123, 111876, 149325, 184962, 37034, 76702, 150633, 17804, 75572, 6481, 8930, 40147, 184498, 110892, 148341, 39578, 174494, 223297, 74012, 119429, 182192, 91334, 147569, 76710, 43738, 105832, 140213, 83339, 210179, 138473, 116596, 223257, 24666, 46339, 19537, 50539, 152245, 113704, 120372, 147825, 177672]

def B859 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T859 : coverage (radices P859.kinds) P859.rules W859 ||| exceptions B859 = Slice.ones (radices P859.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_0: 4 marks, 1 runs, 268912 normalized boundary assignments -/
def P860 : Stencil := ⟨[], [(3, 0), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(3, 0), (1, 3), (4, 1), (5, 1)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(5, 0)] : List (ℕ × ℕ)) then .run else .direct⟩

def W860 : List ℕ := [113697, 186769, 76185, 111426, 222733, 113190, 222404, 148338, 223770, 187411, 38124, 185732, 222412, 47441, 150410, 112961, 150635, 3155, 2726, 75573, 1805, 185908, 77025, 39582, 111458, 221890, 38740, 154033, 84914, 185876, 58082, 211494, 113158, 220185, 137068, 189965, 58588, 104276, 124461, 166582, 212001, 223754, 6814, 220179]

def B860 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T860 : coverage (radices P860.kinds) P860.rules W860 ||| exceptions B860 = Slice.ones (radices P860.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_0: 4 marks, 1 runs, 268912 normalized boundary assignments -/
def P861 : Stencil := ⟨[], [(3, 0), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(3, 0), (1, 3), (4, 1), (3, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(5, 0)] : List (ℕ × ℕ)) then .run else .direct⟩

def W861 : List ℕ := [113697, 148338, 223754, 222412, 187411, 111458, 174005, 150635, 2726, 55441, 3155, 1805, 92890, 185876, 186753, 113190, 38124, 222733, 77025, 39582, 111426, 113705, 137068, 101667, 222404, 44249, 150410, 165525, 185908, 221890, 219137, 146793, 84914, 133710, 8992, 168086, 87476, 178694, 223770, 115051, 220163, 222724, 27210, 121891, 185905, 78]

def B861 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T861 : coverage (radices P861.kinds) P861.rules W861 ||| exceptions B861 = Slice.ones (radices P861.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_0: 4 marks, 1 runs, 268912 normalized boundary assignments -/
def P862 : Stencil := ⟨[], [(3, 0), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(3, 0), (1, 3), (4, 1), (4, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(5, 0)] : List (ℕ × ℕ)) then .run else .direct⟩

def W862 : List ℕ := [113186, 221890, 76185, 222733, 112961, 150410, 75573, 2726, 187411, 136620, 186769, 222404, 90850, 185732, 1805, 39582, 3155, 113190, 111426, 113705, 38740, 223770, 150635, 43353, 152972, 141173, 222412, 67381, 52459, 186753, 185876, 12962, 68518, 50010, 27274, 220163, 47441, 124420, 183315, 74464, 74469, 210434, 170934]

def B862 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T862 : coverage (radices P862.kinds) P862.rules W862 ||| exceptions B862 = Slice.ones (radices P862.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_0: 4 marks, 1 runs, 268912 normalized boundary assignments -/
def P863 : Stencil := ⟨[], [(3, 0), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(3, 0), (1, 3), (4, 1), (5, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(5, 0)] : List (ℕ × ℕ)) then .run else .direct⟩

def W863 : List ℕ := [113697, 39582, 90850, 186769, 3155, 185908, 222733, 38740, 222404, 113190, 2702, 111426, 76185, 221890, 137076, 150410, 187411, 47441, 112961, 111458, 153012, 75573, 150635, 1805, 223770, 44265, 222412, 2726, 190978, 198413, 82802, 58074, 134251, 77025, 58604, 80418, 101030, 211458, 189973, 166582, 185732, 211969]

def B863 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T863 : coverage (radices P863.kinds) P863.rules W863 ||| exceptions B863 = Slice.ones (radices P863.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_0: 4 marks, 1 runs, 268912 normalized boundary assignments -/
def P864 : Stencil := ⟨[], [(3, 0), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(0, 4), (1, 3), (4, 1), (5, 1)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(5, 0)] : List (ℕ × ℕ)) then .run else .direct⟩

def W864 : List ℕ := [222733, 148338, 185731, 148875, 111918, 44249, 38740, 84874, 74033, 174517, 4244, 211462, 16498, 121859, 84914, 137068, 44257, 211494, 189957, 189965, 115523, 201926, 157789, 8473, 113190, 185011, 16490, 77025, 168092, 137044, 174469, 79150, 223325, 50034, 124429, 39254, 137076, 6814, 187408, 113697, 154510, 113696, 216171, 104276, 16458, 184979, 120372]

def B864 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T864 : coverage (radices P864.kinds) P864.rules W864 ||| exceptions B864 = Slice.ones (radices P864.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_0: 4 marks, 1 runs, 268912 normalized boundary assignments -/
def P865 : Stencil := ⟨[], [(3, 0), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(0, 4), (1, 3), (4, 1), (3, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(5, 0)] : List (ℕ × ℕ)) then .run else .direct⟩

def W865 : List ℕ := [113190, 76185, 223301, 38124, 115523, 39262, 84914, 174469, 188933, 135532, 11553, 119811, 187411, 150410, 222733, 8481, 210950, 201926, 44249, 38126, 16458, 76189, 5780, 148875, 2722, 185904, 26709, 185908, 113696, 77025, 205017, 75573, 215626, 220163, 82866, 145774, 1813, 9996, 223325, 26189, 39582, 147569, 111918, 38740, 13606, 23696, 200924, 21139, 119299, 185267]

def B865 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T865 : coverage (radices P865.kinds) P865.rules W865 ||| exceptions B865 = Slice.ones (radices P865.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_0: 4 marks, 1 runs, 268912 normalized boundary assignments -/
def P866 : Stencil := ⟨[], [(3, 0), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(0, 4), (1, 3), (4, 1), (4, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(5, 0)] : List (ℕ × ℕ)) then .run else .direct⟩

def W866 : List ℕ := [222733, 74485, 76185, 185731, 147570, 115523, 5908, 203294, 137068, 11361, 19082, 223325, 185011, 113190, 44249, 173621, 148339, 4244, 111918, 121859, 8481, 211014, 38740, 180402, 102700, 185872, 1812, 148875, 76189, 189973, 74033, 39262, 84914, 16458, 204889, 174465, 38126, 211470, 27272, 223754, 201926, 58077, 150410, 117803, 134217, 104292, 185908, 21139, 180866, 207897, 121350, 24652]

def B866 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T866 : coverage (radices P866.kinds) P866.rules W866 ||| exceptions B866 = Slice.ones (radices P866.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_0: 4 marks, 1 runs, 268912 normalized boundary assignments -/
def P867 : Stencil := ⟨[], [(3, 0), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(0, 4), (1, 3), (4, 1), (5, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(5, 0)] : List (ℕ × ℕ)) then .run else .direct⟩

def W867 : List ℕ := [222733, 74485, 76185, 201926, 135340, 121891, 189957, 84914, 41241, 16458, 111918, 185011, 150410, 117867, 11489, 137068, 223325, 5972, 43417, 211270, 148875, 38124, 180338, 187408, 4244, 217731, 177414, 82034, 113705, 174469, 145774, 216139, 113704, 185876, 136430, 200860, 119427, 74017, 2698, 215113, 124997, 37020, 8481, 74469, 50027, 170646, 108325, 84, 153140, 147530, 177664]

def B867 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T867 : coverage (radices P867.kinds) P867.rules W867 ||| exceptions B867 = Slice.ones (radices P867.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_0: 4 marks, 1 runs, 268912 normalized boundary assignments -/
def P868 : Stencil := ⟨[], [(3, 0), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(0, 4), (4, 1), (5, 1), (3, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(5, 0)] : List (ℕ × ℕ)) then .run else .direct⟩

def W868 : List ℕ := [222733, 148338, 184963, 77025, 116075, 137044, 82354, 111918, 38740, 41177, 174005, 203486, 210950, 136556, 84874, 53939, 44257, 115571, 189973, 123397, 8473, 218115, 174469, 4268, 157789, 183178, 23699, 74469, 148339, 39254, 70894, 213098, 137566, 170134, 118123, 4252, 147818, 26189, 59613, 177158, 201964, 102764, 82867, 119347, 178182, 124437]

def B868 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T868 : coverage (radices P868.kinds) P868.rules W868 ||| exceptions B868 = Slice.ones (radices P868.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_0: 4 marks, 1 runs, 268912 normalized boundary assignments -/
def P869 : Stencil := ⟨[], [(3, 0), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(0, 4), (4, 1), (5, 1), (4, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(5, 0)] : List (ℕ × ℕ)) then .run else .direct⟩

def W869 : List ℕ := [147562, 185011, 38740, 148339, 111918, 211494, 189061, 44265, 137044, 77025, 120067, 211014, 174493, 4268, 19082, 44257, 203294, 157789, 216171, 79150, 204889, 74469, 115571, 86771, 189965, 39254, 187411, 150410, 189973, 69916, 674, 113184, 222728, 221893, 185908, 83371, 8473, 102700, 8497, 53939, 201924, 211470, 32937, 111426, 152971, 180402, 123715, 147570, 111878, 155756, 196713]

def B869 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T869 : coverage (radices P869.kinds) P869.rules W869 ||| exceptions B869 = Slice.ones (radices P869.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_0: 4 marks, 1 runs, 268912 normalized boundary assignments -/
def P870 : Stencil := ⟨[], [(3, 0), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(0, 4), (4, 1), (3, 2), (4, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(5, 0)] : List (ℕ × ℕ)) then .run else .direct⟩

def W870 : List ℕ := [184963, 150410, 148339, 173621, 112966, 41177, 37036, 203486, 223325, 82866, 5908, 115523, 11553, 187411, 19082, 144814, 206937, 103724, 189973, 211014, 174469, 38126, 189061, 120067, 74469, 135532, 148875, 6822, 180402, 77025, 9997, 214091, 113190, 39262, 217795, 43225, 1292, 223752, 27728, 3171, 76189, 111429, 185904, 109609, 74009, 221893, 218123, 54928, 3345, 76185, 169492, 111878]

def B870 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T870 : coverage (radices P870.kinds) P870.rules W870 ||| exceptions B870 = Slice.ones (radices P870.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_0: 4 marks, 1 runs, 268912 normalized boundary assignments -/
def P871 : Stencil := ⟨[], [(3, 0), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(0, 4), (4, 1), (3, 2), (5, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(5, 0)] : List (ℕ × ℕ)) then .run else .direct⟩

def W871 : List ℕ := [184963, 150410, 148339, 41241, 211270, 120195, 82034, 190469, 111918, 135340, 43417, 11489, 203422, 223325, 38124, 115523, 23699, 174005, 5972, 82866, 135532, 123397, 177414, 218115, 19539, 74469, 109857, 180658, 39254, 77025, 222728, 3169, 80422, 144750, 56339, 2722, 209926, 150635, 23176, 202974, 113184, 172789, 215626, 132684, 9992, 178198, 147570, 115522, 148875, 124933, 158216, 123394]

def B871 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T871 : coverage (radices P871.kinds) P871.rules W871 ||| exceptions B871 = Slice.ones (radices P871.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_0: 4 marks, 1 runs, 268912 normalized boundary assignments -/
def P872 : Stencil := ⟨[], [(3, 0), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(0, 4), (4, 1), (4, 2), (5, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(5, 0)] : List (ℕ × ℕ)) then .run else .direct⟩

def W872 : List ℕ := [74009, 222733, 38740, 113190, 39582, 82674, 190533, 19082, 172789, 210182, 41241, 116139, 135340, 189973, 185011, 211270, 136428, 109601, 11361, 5908, 170390, 102700, 115523, 82034, 147570, 56339, 119427, 76189, 149320, 77025, 180338, 1292, 223301, 111878, 80806, 113186, 59930, 157197, 43353, 47446, 117867, 189125, 124163, 25868, 217731, 177414, 74469, 196700, 204889, 218371, 124997, 38126]

def B872 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T872 : coverage (radices P872.kinds) P872.rules W872 ||| exceptions B872 = Slice.ones (radices P872.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_0: 4 marks, 1 runs, 268912 normalized boundary assignments -/
def P873 : Stencil := ⟨[], [(3, 0), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(1, 3), (4, 1), (5, 1), (3, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(5, 0)] : List (ℕ × ℕ)) then .run else .direct⟩

def W873 : List ℕ := [77025, 39262, 110889, 148338, 185908, 74485, 221274, 150410, 37036, 185732, 148907, 38740, 223754, 82354, 76189, 113705, 185876, 78114, 113953, 148875, 74009, 39582, 221890, 39254, 186036, 1291, 677, 210945, 75573, 223770, 186004, 223818, 147562, 139697, 113697, 90818, 74469, 183218, 106785, 26188, 212001]

def B873 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T873 : coverage (radices P873.kinds) P873.rules W873 ||| exceptions B873 = Slice.ones (radices P873.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_0: 5 marks, 1 runs, 3764768 normalized boundary assignments -/
def P874 : Stencil := ⟨[], [(3, 0), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(3, 0), (1, 3), (4, 1), (5, 1), (3, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(5, 0)] : List (ℕ × ℕ)) then .run else .direct⟩

def W874 : List ℕ := [113697, 148338, 223754, 187411, 222412, 111458, 189957, 150635, 1805, 2726, 3155, 39582, 113190, 152964, 55441, 185908, 77025, 222733, 186753, 75573, 222404, 92890, 38124, 111426, 44249, 137044, 113705, 223770, 84890, 150410, 137068, 165525, 221890, 2702, 47465, 101667, 185732, 121875, 78626, 154001, 112961, 189965, 211494, 199246, 50026, 153524, 156748, 15649, 84914, 58074, 76185, 27210, 110894, 219137, 8992, 91332, 176642, 199763, 111918, 184499, 187409, 141745, 52587, 35987, 166566, 221277, 214088, 207065, 121859, 100117, 68390, 132725, 45890, 44265, 170128, 213067, 82866, 178694, 27226, 137076, 100109, 15633, 68382, 8997, 170654, 223325, 14089, 53403, 218636, 211470, 222724, 35483, 47441, 23697, 125996, 27730, 35494, 112170, 25676, 113706, 26706]

def B874 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T874 : coverage (radices P874.kinds) P874.rules W874 ||| exceptions B874 = Slice.ones (radices P874.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_0: 4 marks, 1 runs, 268912 normalized boundary assignments -/
def P875 : Stencil := ⟨[], [(3, 0), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(1, 3), (4, 1), (5, 1), (4, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(5, 0)] : List (ℕ × ℕ)) then .run else .direct⟩

def W875 : List ℕ := [74009, 113697, 148875, 223770, 37036, 221890, 74485, 39262, 77025, 185908, 112961, 147570, 113705, 185732, 39254, 185876, 150635, 223754, 35478, 148338, 184500, 80802, 76185, 56529, 206937, 2726, 137044, 147562, 37020, 74033, 38126, 124164, 22609, 26380, 222412, 54467, 82626, 134227]

def B875 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T875 : coverage (radices P875.kinds) P875.rules W875 ||| exceptions B875 = Slice.ones (radices P875.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_0: 5 marks, 1 runs, 3764768 normalized boundary assignments -/
def P876 : Stencil := ⟨[], [(3, 0), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(3, 0), (1, 3), (4, 1), (5, 1), (4, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(5, 0)] : List (ℕ × ℕ)) then .run else .direct⟩

def W876 : List ℕ := [185876, 222412, 111458, 150635, 186753, 3155, 1805, 2726, 43353, 75573, 222733, 187411, 150410, 113190, 223770, 121859, 38740, 148338, 113705, 111426, 153012, 221890, 39582, 77025, 84890, 47465, 112961, 136620, 186769, 185732, 100117, 222404, 52459, 90850, 166542, 211494, 121875, 189965, 38124, 82674, 76185, 185908, 12962, 153985, 199763, 44257, 27274, 166566, 211462, 91332, 22609, 45890, 141173, 137044, 189957, 100109, 199779, 58074, 113697, 6814, 157516, 84874, 87860, 72606, 168086, 185011, 25868, 15457, 104808, 213067, 111918, 74013, 3171, 145745, 223754, 214216, 44265, 221276, 206913, 150634, 67381, 110890, 71476, 87428, 171024, 173621, 141133, 131181, 184499, 39580, 4788, 103232, 190978, 218636, 155741, 132942, 121393, 39574, 112134, 157789]

def B876 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T876 : coverage (radices P876.kinds) P876.rules W876 ||| exceptions B876 = Slice.ones (radices P876.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_0: 5 marks, 1 runs, 3764768 normalized boundary assignments -/
def P877 : Stencil := ⟨[], [(3, 0), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(3, 0), (1, 3), (4, 1), (5, 1), (5, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(5, 0)] : List (ℕ × ℕ)) then .run else .direct⟩

def W877 : List ℕ := [113697, 186769, 222412, 39582, 111426, 2726, 3155, 78690, 1805, 150635, 187411, 75573, 156876, 223770, 48169, 113190, 38740, 222733, 185732, 148338, 76185, 222404, 112961, 185908, 186753, 50026, 153012, 221890, 100109, 111458, 2702, 55697, 68707, 90842, 141745, 199763, 150410, 211494, 121875, 189965, 47465, 137068, 124420, 84890, 166566, 1813, 3171, 211462, 44265, 87604, 166995, 91332, 113705, 104276, 208089, 58050, 198413, 134251, 13154, 185876, 101030, 145729, 22929, 223754, 80418, 25804, 203422, 184499, 10032, 154641, 185011, 108341, 35486, 37036, 38108, 183178, 11489, 157197, 91356, 218636, 137886, 39574, 213083, 184963, 124460, 46954, 76189, 89012, 168118, 124421, 201964, 80434, 149360, 100117, 112170, 167003]

def B877 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T877 : coverage (radices P877.kinds) P877.rules W877 ||| exceptions B877 = Slice.ones (radices P877.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_0: 4 marks, 1 runs, 268912 normalized boundary assignments -/
def P878 : Stencil := ⟨[], [(3, 0), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(1, 3), (4, 1), (3, 2), (4, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(5, 0)] : List (ℕ × ℕ)) then .run else .direct⟩

def W878 : List ℕ := [74009, 150410, 113697, 223770, 39254, 184500, 75573, 39582, 221890, 76185, 110889, 38126, 112961, 77025, 221274, 150635, 185876, 147570, 38740, 80674, 37036, 74469, 180914, 176770, 206937, 150603, 152972, 223754, 185732, 169620, 124460, 47441, 104300, 41177, 186769, 172981, 172465, 48297]

def B878 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T878 : coverage (radices P878.kinds) P878.rules W878 ||| exceptions B878 = Slice.ones (radices P878.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_0: 5 marks, 1 runs, 3764768 normalized boundary assignments -/
def P879 : Stencil := ⟨[], [(3, 0), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(3, 0), (1, 3), (4, 1), (3, 2), (4, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(5, 0)] : List (ℕ × ℕ)) then .run else .direct⟩

def W879 : List ℕ := [2702, 75573, 3155, 222733, 111458, 186769, 203486, 1813, 118123, 222412, 77025, 185876, 38124, 113190, 187411, 223770, 150410, 113705, 39582, 137068, 150635, 44249, 186753, 38740, 84914, 111426, 185732, 221890, 112961, 101667, 148338, 76185, 153524, 1805, 222404, 2726, 78626, 165525, 27274, 132685, 55441, 211470, 121891, 174005, 156748, 68390, 170384, 170390, 17480, 90850, 213067, 113186, 206937, 222732, 221277, 223325, 11553, 35987, 107360, 106789, 218116, 47441, 210945, 184963, 184499, 188930, 223834, 43225, 111918, 69916, 8992, 110894, 187409, 15457, 108325, 35157, 49323, 72478, 116584, 35486, 52459, 78754, 221893, 201926, 74480, 178182, 187521, 75569, 13577, 19082, 125997, 53401, 82866, 177718, 2126, 104774, 23633, 35478, 9993, 33429, 105768, 27732, 35029]

def B879 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T879 : coverage (radices P879.kinds) P879.rules W879 ||| exceptions B879 = Slice.ones (radices P879.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_0: 4 marks, 1 runs, 268912 normalized boundary assignments -/
def P880 : Stencil := ⟨[], [(3, 0), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(1, 3), (4, 1), (3, 2), (5, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(5, 0)] : List (ℕ × ℕ)) then .run else .direct⟩

def W880 : List ℕ := [77025, 110889, 39582, 185732, 148338, 185908, 223754, 148907, 221274, 37036, 38740, 113705, 180338, 74485, 150635, 74033, 150410, 56337, 112961, 76189, 137068, 165525, 39254, 68390, 113953, 221890, 84914, 92253, 147530, 215626, 220161, 74009, 197902, 185876, 675, 39134, 20625, 46382]

def B880 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T880 : coverage (radices P880.kinds) P880.rules W880 ||| exceptions B880 = Slice.ones (radices P880.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_0: 5 marks, 1 runs, 3764768 normalized boundary assignments -/
def P881 : Stencil := ⟨[], [(3, 0), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(3, 0), (1, 3), (4, 1), (3, 2), (5, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(5, 0)] : List (ℕ × ℕ)) then .run else .direct⟩

def W881 : List ℕ := [3155, 39582, 1805, 113190, 186769, 222732, 38740, 185732, 76185, 150635, 111426, 223770, 187411, 136428, 2726, 75573, 113705, 150410, 222404, 222733, 185908, 78626, 112961, 77025, 165525, 90842, 44265, 156748, 199246, 47441, 221890, 84890, 152972, 101667, 113186, 55441, 178694, 186369, 220163, 141745, 104300, 68390, 17480, 118123, 221277, 186753, 35987, 45930, 132685, 91356, 141237, 203486, 187409, 124421, 184499, 13154, 22164, 68707, 208089, 55697, 148338, 76704, 34581, 123394, 43225, 110894, 133774, 1291, 223325, 149320, 6288, 139697, 153140, 181171, 11553, 52587, 27210, 211470, 185876, 677, 107296, 38120, 74033, 75568, 147562, 101475, 113697, 150411, 74469, 165973, 40144, 101539, 168084, 74672, 186897, 170646, 123908, 32923, 70364, 196683]

def B881 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T881 : coverage (radices P881.kinds) P881.rules W881 ||| exceptions B881 = Slice.ones (radices P881.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_0: 4 marks, 1 runs, 268912 normalized boundary assignments -/
def P882 : Stencil := ⟨[], [(3, 0), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(1, 3), (4, 1), (4, 2), (5, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(5, 0)] : List (ℕ × ℕ)) then .run else .direct⟩

def W882 : List ℕ := [74009, 112961, 38126, 150410, 185732, 223770, 39254, 185908, 77025, 147562, 221890, 76189, 113697, 39582, 184500, 148339, 110889, 221274, 74033, 38740, 208089, 74485, 185876, 147570, 223754, 67381, 148907, 37020, 90850, 113705, 186753, 157773, 165973, 110881, 75557, 48169, 102700, 68518]

def B882 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T882 : coverage (radices P882.kinds) P882.rules W882 ||| exceptions B882 = Slice.ones (radices P882.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_0: 5 marks, 1 runs, 3764768 normalized boundary assignments -/
def P883 : Stencil := ⟨[], [(3, 0), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(3, 0), (1, 3), (4, 1), (4, 2), (5, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(5, 0)] : List (ℕ × ℕ)) then .run else .direct⟩

def W883 : List ℕ := [76185, 111426, 113190, 221890, 38740, 222412, 152972, 222733, 185732, 39582, 113705, 82674, 1805, 2726, 187411, 186753, 38124, 150635, 78690, 3155, 185908, 141173, 199310, 75573, 90850, 47465, 150410, 101475, 223770, 222404, 112961, 43353, 165653, 148338, 77025, 113186, 186769, 136620, 27274, 72606, 55697, 170646, 12962, 52459, 184499, 185011, 124421, 15457, 206937, 22292, 124164, 101030, 220163, 145769, 214219, 214216, 156876, 104300, 221277, 111918, 211462, 8928, 176770, 190978, 58074, 199755, 173621, 170678, 67381, 74033, 18248, 120324, 56529, 49834, 157516, 110894, 75569, 107365, 104808, 26388, 17800, 8481, 84890, 34581, 223325, 141133, 168084, 211969, 65819, 18514, 23204, 23649, 174465, 44265, 215128, 151665, 54801, 49322, 146473, 51538, 141709, 211010, 187393]

def B883 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T883 : coverage (radices P883.kinds) P883.rules W883 ||| exceptions B883 = Slice.ones (radices P883.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_0: 4 marks, 1 runs, 268912 normalized boundary assignments -/
def P884 : Stencil := ⟨[], [(3, 0), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(4, 1), (5, 1), (3, 2), (4, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(5, 0)] : List (ℕ × ℕ)) then .run else .direct⟩

def W884 : List ℕ := [74009, 39254, 184500, 221890, 147562, 113697, 148339, 77025, 223754, 37020, 185876, 110889, 75573, 221274, 148875, 38124, 112961, 35486, 185732, 72414, 133205, 34966, 48489, 124164, 137076, 76189, 157516, 23633, 56529, 15010, 153524, 104276, 13090, 204889, 115523, 86321, 139377, 47441, 44257, 210945]

def B884 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T884 : coverage (radices P884.kinds) P884.rules W884 ||| exceptions B884 = Slice.ones (radices P884.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_0: 4 marks, 1 runs, 268912 normalized boundary assignments -/
def P885 : Stencil := ⟨[], [(3, 0), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(4, 1), (3, 2), (4, 2), (5, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(5, 0)] : List (ℕ × ℕ)) then .run else .direct⟩

def W885 : List ℕ := [74009, 39254, 184500, 223754, 113697, 37020, 150410, 221890, 150635, 76189, 221274, 185908, 77025, 110889, 148338, 185732, 112961, 75573, 38124, 56465, 135340, 84890, 34966, 132685, 92698, 205017, 22292, 146793, 139697, 675, 148875, 124164, 86108, 190533, 13090, 219137, 82674, 44265, 86321, 45417]

def B885 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T885 : coverage (radices P885.kinds) P885.rules W885 ||| exceptions B885 = Slice.ones (radices P885.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_0: 4 marks, 1 runs, 268912 normalized boundary assignments -/
def P886 : Stencil := ⟨[], [(3, 0), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(3, 0), (0, 4), (5, 0), (4, 1)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(1, 3)] : List (ℕ × ℕ)) then .run else .direct⟩

def W886 : List ℕ := [120324, 208089, 45930, 148298, 220161, 104300, 190978, 108325, 150643, 91356, 187443, 178694, 124421, 39598, 2145, 1300, 216139, 58074, 75549, 170646, 211969, 154033, 183218, 220163, 145769, 650, 18505, 39578, 87476, 9508, 75572, 150633, 4754, 38100, 76193, 111876, 108293, 186886, 216131, 220169, 215129, 88481, 185876, 189970, 113701, 124449]

def B886 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T886 : coverage (radices P886.kinds) P886.rules W886 ||| exceptions B886 = Slice.ones (radices P886.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_0: 4 marks, 1 runs, 268912 normalized boundary assignments -/
def P887 : Stencil := ⟨[], [(3, 0), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(3, 0), (0, 4), (4, 1), (4, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(1, 3)] : List (ℕ × ℕ)) then .run else .direct⟩

def W887 : List ℕ := [58074, 104300, 178694, 124420, 220163, 45930, 208089, 216139, 108325, 183218, 21780, 170646, 154033, 70876, 145769, 50026, 25868, 132941, 211969, 1300, 68518, 37714, 190978, 89331, 150446, 59229, 141745, 87476, 2129, 68835, 14433, 71452, 51029, 21154, 146350, 77027, 650, 91356, 108333, 19082, 149365, 104292, 10313, 37021, 2722, 40173, 68851]

def B887 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T887 : coverage (radices P887.kinds) P887.rules W887 ||| exceptions B887 = Slice.ones (radices P887.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_0: 4 marks, 1 runs, 268912 normalized boundary assignments -/
def P888 : Stencil := ⟨[], [(3, 0), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(3, 0), (0, 4), (4, 1), (5, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(1, 3)] : List (ℕ × ℕ)) then .run else .direct⟩

def W888 : List ℕ := [120324, 208089, 45930, 211969, 70876, 183218, 170646, 108325, 216139, 190978, 154033, 104300, 220163, 178694, 124421, 2145, 650, 91356, 1300, 14689, 25290, 150641, 58909, 150446, 21908, 100141, 75572, 154673, 40171, 91364, 149833, 37530, 145966, 91676, 58066, 120356, 85107, 149609, 24652, 13154, 186898, 145777, 181632, 59946, 113156, 3145, 74]

def B888 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T888 : coverage (radices P888.kinds) P888.rules W888 ||| exceptions B888 = Slice.ones (radices P888.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_0: 4 marks, 1 runs, 268912 normalized boundary assignments -/
def P889 : Stencil := ⟨[], [(3, 0), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(3, 0), (5, 0), (4, 1), (4, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(1, 3)] : List (ℕ × ℕ)) then .run else .direct⟩

def W889 : List ℕ := [120324, 208089, 216139, 190978, 154033, 39598, 220161, 50026, 91356, 104300, 183218, 59229, 166550, 10337, 178694, 5396, 222733, 75549, 21780, 145769, 25226, 141173, 124164, 68518, 176770, 36051, 14433, 58074, 85235, 124420, 17034, 87476, 108325, 3155, 38100, 2702, 150643, 219201, 202268, 72606, 45930, 175153, 166582, 121889, 91933]

def B889 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T889 : coverage (radices P889.kinds) P889.rules W889 ||| exceptions B889 = Slice.ones (radices P889.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_0: 4 marks, 1 runs, 268912 normalized boundary assignments -/
def P890 : Stencil := ⟨[], [(3, 0), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(3, 0), (5, 0), (4, 1), (5, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(1, 3)] : List (ℕ × ℕ)) then .run else .direct⟩

def W890 : List ℕ := [211969, 183218, 91356, 38100, 178690, 42781, 216139, 141745, 113198, 150643, 25290, 222749, 120324, 14689, 166550, 52138, 3171, 39598, 187411, 185748, 108325, 124421, 58074, 5332, 148298, 75549, 45930, 76193, 111458, 70900, 186753, 185908, 221898, 112993, 222732, 145769, 39574, 125442, 142577, 187443, 218628, 166995, 104300, 113705]

def B890 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T890 : coverage (radices P890.kinds) P890.rules W890 ||| exceptions B890 = Slice.ones (radices P890.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_0: 4 marks, 1 runs, 268912 normalized boundary assignments -/
def P891 : Stencil := ⟨[], [(3, 0), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(3, 0), (4, 1), (4, 2), (5, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(1, 3)] : List (ℕ × ℕ)) then .run else .direct⟩

def W891 : List ℕ := [145769, 183218, 141745, 178690, 199755, 170646, 120324, 17226, 104300, 10337, 87476, 58909, 5332, 51882, 21908, 100133, 220161, 124420, 85107, 71516, 25226, 45930, 206937, 14689, 52459, 142449, 108069, 166550, 68518, 132941, 108333, 89139, 10657, 176770, 190978, 145966, 68851, 153993, 25876, 142385, 180978, 141705, 145777, 22601]

def B891 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T891 : coverage (radices P891.kinds) P891.rules W891 ||| exceptions B891 = Slice.ones (radices P891.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_0: 5 marks, 1 runs, 3764768 normalized boundary assignments -/
def P892 : Stencil := ⟨[], [(3, 0), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(3, 0), (0, 4), (5, 0), (4, 1), (5, 1)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(1, 3)] : List (ℕ × ℕ)) then .run else .direct⟩

def W892 : List ℕ := [120324, 208089, 45930, 148298, 220161, 70876, 108325, 150643, 190978, 104300, 216139, 154033, 150446, 2145, 1300, 124421, 178694, 170646, 58074, 75549, 183218, 145769, 187443, 650, 222748, 38100, 39598, 75572, 185748, 77027, 211969, 112993, 221898, 39578, 18505, 220163, 113198, 87476, 168594, 107812, 1813, 222733, 150633, 3171, 38749, 76193, 166542, 53395, 2722, 3153, 223305, 38102, 78118, 182704, 125442, 179201, 1292, 149325, 206040, 75573, 2726, 76185, 150635, 155725, 103272, 168118, 76197, 178690, 1805, 148299, 50034, 186769, 77043, 222749, 111916, 39594, 103277, 104768, 39254, 72923, 42203, 185728, 65843, 98597, 124420, 150640, 218628, 40168, 21154, 58066, 75556, 88497, 70364, 153993, 199753, 41691, 16498, 115570, 185874, 23220, 74485, 223770, 70894, 210432, 187411, 23190, 124437]

def B892 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T892 : coverage (radices P892.kinds) P892.rules W892 ||| exceptions B892 = Slice.ones (radices P892.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_0: 4 marks, 1 runs, 268912 normalized boundary assignments -/
def P893 : Stencil := ⟨[], [(3, 0), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(0, 4), (5, 0), (4, 1), (3, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(1, 3)] : List (ℕ × ℕ)) then .run else .direct⟩

def W893 : List ℕ := [124421, 8481, 170646, 53907, 183218, 41693, 79142, 4244, 50026, 70876, 87475, 104300, 208089, 145774, 157773, 141745, 178694, 187443, 16458, 108325, 220163, 113198, 222749, 216139, 148299, 70900, 38100, 2145, 75548, 650, 12578, 42203, 117101, 39594, 150643, 221274, 70884, 185872, 149365, 180610, 71910, 113664, 223325, 185876, 223754, 58588]

def B893 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T893 : coverage (radices P893.kinds) P893.rules W893 ||| exceptions B893 = Slice.ones (radices P893.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_0: 5 marks, 1 runs, 3764768 normalized boundary assignments -/
def P894 : Stencil := ⟨[], [(3, 0), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(3, 0), (0, 4), (5, 0), (4, 1), (3, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(1, 3)] : List (ℕ × ℕ)) then .run else .direct⟩

def W894 : List ℕ := [120324, 208089, 45930, 220163, 183218, 91356, 178694, 154033, 104300, 216139, 75549, 170646, 112993, 650, 190978, 124421, 39598, 108325, 211969, 150643, 1300, 2145, 221898, 185748, 150633, 39578, 75572, 38100, 148298, 76193, 133710, 34453, 68899, 113198, 187443, 223297, 222749, 13090, 70876, 25676, 2722, 40147, 76710, 186769, 87476, 149325, 3153, 111426, 75172, 168626, 147563, 185010, 174512, 215113, 100141, 150446, 220185, 32915, 89014, 38749, 141737, 38102, 216131, 132685, 65830, 50027, 4754, 1804, 178742, 213067, 178690, 111916, 168576, 76197, 39262, 199771, 88497, 221896, 125956, 39594, 68390, 149833, 221901, 50002, 26721, 53403, 104808, 35478, 112389, 125442, 60653, 70884, 70900, 186753, 147534, 224449, 66870, 108333, 150641, 107776, 168086, 35987, 8484, 149360, 1621, 75035, 218652, 26697, 133238, 107812, 111424]

def B894 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T894 : coverage (radices P894.kinds) P894.rules W894 ||| exceptions B894 = Slice.ones (radices P894.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_0: 4 marks, 1 runs, 268912 normalized boundary assignments -/
def P895 : Stencil := ⟨[], [(3, 0), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(0, 4), (5, 0), (4, 1), (4, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(1, 3)] : List (ℕ × ℕ)) then .run else .direct⟩

def W895 : List ℕ := [124421, 8481, 104300, 79142, 108325, 145774, 83379, 70876, 156493, 183218, 220163, 41693, 185747, 113198, 221901, 141745, 16458, 4244, 50026, 39582, 10337, 222749, 112966, 169366, 58077, 208089, 187443, 53907, 87475, 51882, 6822, 108901, 223301, 150643, 185731, 17042, 4260, 113190, 148875, 108333, 50387, 170678, 169492]

def B895 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T895 : coverage (radices P895.kinds) P895.rules W895 ||| exceptions B895 = Slice.ones (radices P895.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_0: 5 marks, 1 runs, 3764768 normalized boundary assignments -/
def P896 : Stencil := ⟨[], [(3, 0), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(3, 0), (0, 4), (5, 0), (4, 1), (4, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(1, 3)] : List (ℕ × ℕ)) then .run else .direct⟩

def W896 : List ℕ := [120324, 208089, 216139, 178690, 220161, 183218, 5396, 113198, 25226, 154033, 75549, 70876, 145769, 108325, 39598, 124421, 87476, 50026, 104300, 10337, 150643, 58074, 166550, 40147, 12962, 222748, 124164, 141745, 132941, 17034, 72606, 187443, 134030, 68835, 170646, 52459, 14433, 45930, 146350, 219201, 190978, 59229, 89331, 75548, 21780, 141173, 1813, 110854, 142449, 141705, 3155, 37714, 75172, 181680, 68518, 38749, 39578, 148299, 32915, 155725, 150633, 211969, 221898, 150446, 38124, 2145, 2722, 33427, 76710, 148298, 112453, 186769, 1804, 13588, 205528, 184451, 185908, 85235, 145270, 187270, 26721, 131189, 224451, 182656, 134261, 76193, 65822, 76185, 113697, 147566, 174464, 208073, 3153, 223770, 223325, 24658, 120320, 177666, 70364, 68005]

def B896 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T896 : coverage (radices P896.kinds) P896.rules W896 ||| exceptions B896 = Slice.ones (radices P896.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_0: 4 marks, 1 runs, 268912 normalized boundary assignments -/
def P897 : Stencil := ⟨[], [(3, 0), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(0, 4), (5, 0), (4, 1), (5, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(1, 3)] : List (ℕ × ℕ)) then .run else .direct⟩

def W897 : List ℕ := [124421, 8481, 170646, 39598, 108325, 54675, 104300, 79142, 183218, 141749, 178694, 220163, 70876, 221901, 87475, 53907, 50026, 145774, 208089, 58077, 213835, 4244, 10657, 16458, 113198, 142577, 157773, 222749, 85107, 181683, 112966, 1300, 8457, 4260, 16466, 175344, 216139, 147562, 149897, 108965, 190978, 177664, 169206, 87580]

def B897 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T897 : coverage (radices P897.kinds) P897.rules W897 ||| exceptions B897 = Slice.ones (radices P897.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_0: 5 marks, 1 runs, 3764768 normalized boundary assignments -/
def P898 : Stencil := ⟨[], [(3, 0), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(3, 0), (0, 4), (5, 0), (4, 1), (5, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(1, 3)] : List (ℕ × ℕ)) then .run else .direct⟩

def W898 : List ℕ := [120324, 208089, 45930, 148298, 220161, 104300, 108325, 190978, 91356, 150643, 10657, 1300, 124421, 178694, 187443, 150446, 25290, 14689, 166550, 58074, 75549, 216139, 141745, 21908, 39594, 145769, 183218, 58909, 75572, 113198, 39582, 107812, 222733, 40147, 87476, 215113, 674, 77043, 221898, 38749, 220163, 1813, 113697, 185748, 222404, 76185, 2702, 68707, 150633, 154033, 76702, 1804, 113186, 168594, 211969, 39578, 112993, 149325, 38100, 40171, 187409, 39598, 142262, 199771, 150635, 189956, 88497, 17226, 211458, 145261, 187270, 148338, 100141, 34589, 166582, 9508, 149365, 3155, 75573, 206040, 26697, 106789, 121217, 77, 77029, 4246, 185728, 117096, 223754, 3171, 65830, 220169, 144234, 2121, 185010, 74469, 51053, 131150, 177686, 112129, 157197, 219660]

def B898 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T898 : coverage (radices P898.kinds) P898.rules W898 ||| exceptions B898 = Slice.ones (radices P898.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_0: 5 marks, 1 runs, 3764768 normalized boundary assignments -/
def P899 : Stencil := ⟨[], [(3, 0), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(3, 0), (0, 4), (4, 1), (5, 1), (3, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(1, 3)] : List (ℕ × ℕ)) then .run else .direct⟩

def W899 : List ℕ := [120324, 208089, 45930, 211969, 70876, 183218, 170646, 108325, 216139, 190978, 154033, 104300, 2145, 650, 150446, 77043, 1300, 38749, 145769, 45890, 124421, 220163, 25676, 87476, 133710, 39594, 223321, 37714, 75172, 149833, 15649, 207065, 22164, 75548, 50026, 150641, 178742, 166566, 58066, 2722, 100141, 178694, 141745, 22689, 68899, 100109, 181130, 111916, 52587, 74036, 221896, 37530, 53395, 87460, 25684, 149365, 23697, 1804, 199763, 213067, 185744, 2129, 187062, 124453, 40171, 223305, 220187, 153985, 177670, 78118, 76702, 174512, 146801, 211977, 103276, 188938, 91332, 115528, 177666, 87964, 68915, 60138, 103764, 149325, 103272, 206040, 58074, 113696, 75163, 75572, 123404, 187270, 223320, 178710, 112453, 185008, 206041, 221899, 182706, 219659, 219649, 1636, 103232, 141705, 124461, 70878, 125956, 90844, 37739, 216131, 107820, 178702, 1828, 153009, 112992, 76510, 215129, 21132, 9508, 79622, 176658, 53403, 121856, 178178]

def B899 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T899 : coverage (radices P899.kinds) P899.rules W899 ||| exceptions B899 = Slice.ones (radices P899.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_0: 5 marks, 1 runs, 3764768 normalized boundary assignments -/
def P900 : Stencil := ⟨[], [(3, 0), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(3, 0), (0, 4), (4, 1), (5, 1), (4, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(1, 3)] : List (ℕ × ℕ)) then .run else .direct⟩

def W900 : List ℕ := [120324, 208089, 45930, 216139, 220163, 108325, 190978, 104300, 154033, 91356, 183218, 166550, 178694, 124421, 211969, 170646, 85235, 2145, 650, 1300, 150446, 38749, 25226, 14433, 21780, 142449, 68835, 87476, 37714, 58074, 70876, 39594, 75172, 149897, 59229, 141745, 134030, 145769, 89331, 100117, 146350, 2722, 176770, 52459, 23633, 178738, 75572, 1804, 5396, 207897, 100109, 10337, 40171, 111916, 184978, 17034, 78118, 205528, 199763, 155725, 183346, 147561, 141173, 115560, 39578, 166566, 206041, 220185, 219201, 157517, 223305, 112997, 16498, 105512, 185872, 103276, 158793, 53395, 224451, 71452, 146318, 113696, 138158, 91332, 185010, 46957, 103956, 67366, 72606, 75550, 68851, 50026, 199755, 182656, 177666, 34653, 4772, 88998, 14418, 221896, 70371, 107808, 145262, 221273, 125956, 3153, 100, 158829, 4754, 112128, 120320, 121892]

def B900 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T900 : coverage (radices P900.kinds) P900.rules W900 ||| exceptions B900 = Slice.ones (radices P900.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_0: 5 marks, 1 runs, 3764768 normalized boundary assignments -/
def P901 : Stencil := ⟨[], [(3, 0), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(3, 0), (0, 4), (4, 1), (5, 1), (5, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(1, 3)] : List (ℕ × ℕ)) then .run else .direct⟩

def W901 : List ℕ := [120324, 208089, 45930, 211969, 70876, 183218, 170646, 108325, 216139, 190978, 154033, 104300, 2145, 58909, 77043, 650, 150446, 1300, 91676, 145966, 45890, 21908, 124421, 14689, 25290, 220163, 89139, 74980, 100117, 166542, 223321, 178694, 42781, 47658, 149365, 149897, 37714, 40171, 3153, 2722, 154673, 75572, 150633, 39578, 68707, 142577, 111916, 198729, 104276, 107820, 184978, 17226, 78118, 111876, 174512, 196683, 115560, 145769, 10657, 199763, 5332, 166566, 163990, 197259, 155725, 220187, 168626, 148878, 216171, 58074, 75548, 46957, 178742, 185744, 98597, 187270, 125957, 20625, 137070, 177666, 150641, 177670, 157773, 125956, 219649, 104808, 134217, 84915, 224451, 1804, 54675, 211977, 89014, 215129, 50026, 184994, 112453, 91340, 38749, 56339, 124460, 186898, 131190, 197283, 178710, 124429, 201944, 88988, 68723, 46642, 179202, 74460, 177718, 185856]

def B901 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T901 : coverage (radices P901.kinds) P901.rules W901 ||| exceptions B901 = Slice.ones (radices P901.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_0: 4 marks, 1 runs, 268912 normalized boundary assignments -/
def P902 : Stencil := ⟨[], [(3, 0), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(0, 4), (4, 1), (3, 2), (4, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(1, 3)] : List (ℕ × ℕ)) then .run else .direct⟩

def W902 : List ℕ := [8481, 83379, 170646, 16458, 157773, 141745, 145774, 104300, 53907, 79142, 58077, 208089, 50026, 70876, 146350, 124421, 108325, 220163, 183218, 87475, 59229, 51882, 4244, 142449, 178694, 213707, 89331, 69916, 216139, 1300, 2145, 74467, 120320, 650, 182678, 178566, 125440, 102700, 214219, 108333, 220227, 207897, 112448, 1828, 12450, 73, 8457]

def B902 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T902 : coverage (radices P902.kinds) P902.rules W902 ||| exceptions B902 = Slice.ones (radices P902.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_0: 5 marks, 1 runs, 3764768 normalized boundary assignments -/
def P903 : Stencil := ⟨[], [(3, 0), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(3, 0), (0, 4), (4, 1), (3, 2), (4, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(1, 3)] : List (ℕ × ℕ)) then .run else .direct⟩

def W903 : List ℕ := [58074, 104300, 50026, 124420, 166550, 108325, 220163, 216139, 208089, 178690, 91356, 154033, 183218, 145769, 1300, 39594, 650, 120324, 141745, 45930, 59229, 2145, 21780, 142449, 25226, 71452, 149897, 211969, 74980, 146350, 37714, 89331, 27210, 70876, 190978, 22164, 150641, 68835, 51882, 87476, 15649, 75548, 132941, 178742, 219201, 220187, 100141, 50002, 5396, 52459, 14433, 40171, 166582, 206937, 39578, 74996, 70884, 150633, 58066, 17034, 141705, 42845, 176262, 72606, 104808, 145737, 149325, 181680, 83379, 199771, 124461, 75572, 10337, 50010, 124164, 137582, 75172, 2722, 1804, 178694, 87268, 15138, 34453, 205528, 74035, 27721, 21130, 103724, 112960, 185744, 37034, 74468, 111916, 141737, 222400, 35987, 220353, 36051, 58197, 219651, 70364, 187270, 37018, 70900, 27276]

def B903 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T903 : coverage (radices P903.kinds) P903.rules W903 ||| exceptions B903 = Slice.ones (radices P903.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_0: 4 marks, 1 runs, 268912 normalized boundary assignments -/
def P904 : Stencil := ⟨[], [(3, 0), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(0, 4), (4, 1), (3, 2), (5, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(1, 3)] : List (ℕ × ℕ)) then .run else .direct⟩

def W904 : List ℕ := [8481, 83379, 170646, 183218, 178694, 4244, 216139, 70876, 157773, 220163, 208089, 156365, 53907, 79142, 145966, 141745, 58909, 89139, 16458, 42781, 52138, 124421, 103788, 104300, 80230, 108965, 10657, 53915, 142577, 5332, 157805, 674, 50002, 75572, 213851, 224448, 40171, 8457, 4754, 16466, 85107, 220171, 207041, 218115, 104292, 2121, 37034, 81]

def B904 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T904 : coverage (radices P904.kinds) P904.rules W904 ||| exceptions B904 = Slice.ones (radices P904.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_0: 5 marks, 1 runs, 3764768 normalized boundary assignments -/
def P905 : Stencil := ⟨[], [(3, 0), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(3, 0), (0, 4), (4, 1), (3, 2), (5, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(1, 3)] : List (ℕ × ℕ)) then .run else .direct⟩

def W905 : List ℕ := [58074, 104300, 45930, 124421, 208089, 211969, 108325, 91356, 170646, 183218, 178694, 216139, 141745, 1300, 650, 2145, 89139, 111876, 220163, 145966, 21908, 71516, 25290, 39594, 68899, 14689, 58909, 150641, 120324, 22673, 34453, 52138, 75548, 190978, 74980, 133710, 13090, 37586, 103788, 149897, 185010, 77043, 17226, 112172, 5332, 150633, 181170, 183170, 223321, 75060, 37018, 87460, 104260, 120356, 166582, 201944, 23697, 178706, 145737, 85107, 40171, 10657, 76702, 155725, 149365, 115560, 199771, 15649, 163990, 174512, 42781, 80678, 37530, 184962, 26188, 149865, 190994, 154033, 27210, 106789, 149366, 112429, 674, 223752, 1292, 58066, 37610, 154673, 91676, 8457, 133233, 39250, 111912, 224449, 37597, 187264, 89011, 1105, 221888, 75171, 113696, 38741, 87476, 69854, 116584, 133229, 44253, 74036, 133742, 201560, 14098, 112453, 1801, 13577]

def B905 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T905 : coverage (radices P905.kinds) P905.rules W905 ||| exceptions B905 = Slice.ones (radices P905.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_0: 4 marks, 1 runs, 268912 normalized boundary assignments -/
def P906 : Stencil := ⟨[], [(3, 0), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(0, 4), (4, 1), (4, 2), (5, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(1, 3)] : List (ℕ × ℕ)) then .run else .direct⟩

def W906 : List ℕ := [8481, 83379, 170646, 16458, 157773, 141745, 145774, 104300, 53907, 79142, 58077, 208089, 50026, 89139, 70876, 4244, 183218, 178694, 216139, 220163, 108325, 124421, 54675, 142449, 2145, 59229, 146350, 51882, 107365, 80230, 124677, 208073, 187264, 79158, 213707, 108333, 5396, 50411, 187270, 151665, 113664, 81, 112160, 169488, 143465, 112488]

def B906 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T906 : coverage (radices P906.kinds) P906.rules W906 ||| exceptions B906 = Slice.ones (radices P906.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_0: 5 marks, 1 runs, 3764768 normalized boundary assignments -/
def P907 : Stencil := ⟨[], [(3, 0), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(3, 0), (0, 4), (4, 1), (4, 2), (5, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(1, 3)] : List (ℕ × ℕ)) then .run else .direct⟩

def W907 : List ℕ := [58074, 104300, 50026, 124420, 166550, 108325, 220163, 85107, 178690, 91356, 17034, 208089, 14689, 137902, 87476, 145966, 141745, 199755, 71452, 5332, 59229, 183218, 47786, 211969, 89139, 10337, 190978, 21908, 149325, 219201, 124164, 42845, 25226, 150641, 39578, 14433, 68835, 146350, 37586, 154673, 58909, 134030, 52459, 21780, 176770, 34581, 75572, 75172, 206937, 145769, 132941, 216139, 120324, 2722, 108333, 180914, 149897, 170646, 178742, 103724, 187062, 36051, 111916, 108896, 68518, 155725, 85235, 53395, 221896, 201944, 38749, 176386, 107365, 215113, 138158, 224323, 76702, 1300, 150633, 157517, 37594, 133233, 224475, 45930, 213832, 124741, 46957, 124452, 137582, 117160, 9508, 58090, 223321, 37714, 219649, 2129, 105092, 10657, 111908, 37018, 46613, 27746, 53403]

def B907 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T907 : coverage (radices P907.kinds) P907.rules W907 ||| exceptions B907 = Slice.ones (radices P907.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_0: 5 marks, 1 runs, 3764768 normalized boundary assignments -/
def P908 : Stencil := ⟨[], [(3, 0), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(3, 0), (5, 0), (4, 1), (5, 1), (3, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(1, 3)] : List (ℕ × ℕ)) then .run else .direct⟩

def W908 : List ℕ := [211969, 183218, 91356, 178694, 38100, 75549, 154033, 216139, 170646, 120324, 50026, 208089, 39598, 100133, 148298, 58074, 104300, 76193, 150643, 145769, 87476, 187411, 124421, 221898, 80678, 112993, 22164, 186753, 222404, 27210, 185748, 11553, 38748, 77041, 113194, 222749, 187443, 150442, 45890, 35987, 132685, 13090, 65830, 22673, 25676, 72414, 91332, 141237, 3171, 153985, 113198, 190978, 215112, 32915, 182704, 131149, 113705, 120356, 1805, 206040, 111426, 188938, 107808, 52587, 3155, 119828, 210977, 221250, 103272, 166566, 213083, 38744, 76197, 110849, 651, 38102, 178706, 50034, 121860, 2149, 270, 77040, 2150, 185876, 1813, 184500, 75573, 183186, 132725, 56499, 39582, 145257, 131182, 216171, 3235, 221253, 111913, 182656, 19570, 219161, 74009, 121905, 218628, 148299, 67366, 58588, 9505, 51058, 203992, 41701, 116584, 178742, 211977, 215130, 66830, 132214, 33435, 221892, 179233, 212002, 34477]

def B908 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T908 : coverage (radices P908.kinds) P908.rules W908 ||| exceptions B908 = Slice.ones (radices P908.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_0: 5 marks, 1 runs, 3764768 normalized boundary assignments -/
def P909 : Stencil := ⟨[], [(3, 0), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(3, 0), (5, 0), (4, 1), (5, 1), (4, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(1, 3)] : List (ℕ × ℕ)) then .run else .direct⟩

def W909 : List ℕ := [120324, 208089, 45930, 178690, 170646, 183218, 211969, 70876, 154033, 39598, 199755, 38100, 124421, 58074, 104300, 10337, 150643, 145769, 76193, 148298, 108325, 220163, 185748, 5396, 75549, 17034, 141173, 68518, 87476, 52459, 112993, 221898, 132941, 190978, 25868, 14433, 85235, 36051, 146350, 59229, 170678, 124164, 12962, 22609, 25226, 113198, 141745, 21780, 150635, 222749, 170654, 111426, 189956, 187443, 219201, 121857, 201940, 71452, 42845, 131149, 113705, 75573, 148338, 72606, 91356, 38124, 35478, 179233, 133197, 3155, 223754, 50002, 185908, 12938, 117290, 88449, 25876, 100133, 113158, 216155, 141705, 222404, 50026, 223770, 22625, 186753, 220169, 105000, 49842, 65830, 66854, 121873, 141425, 113697, 88497, 120340, 177674]

def B909 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T909 : coverage (radices P909.kinds) P909.rules W909 ||| exceptions B909 = Slice.ones (radices P909.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_0: 5 marks, 1 runs, 3764768 normalized boundary assignments -/
def P910 : Stencil := ⟨[], [(3, 0), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(3, 0), (5, 0), (4, 1), (5, 1), (5, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(1, 3)] : List (ℕ × ℕ)) then .run else .direct⟩

def W910 : List ℕ := [211969, 183218, 91356, 178694, 104300, 141745, 124421, 45930, 75549, 170646, 108325, 216139, 58074, 14689, 21908, 85107, 87476, 208089, 145966, 17226, 187411, 10657, 38100, 39598, 221898, 120324, 112993, 148298, 76193, 42781, 113198, 190978, 150643, 153985, 25804, 71516, 220163, 185748, 222733, 75573, 187443, 113705, 45890, 166566, 185908, 52138, 222749, 179201, 5332, 137902, 223770, 91332, 148338, 39582, 1805, 121857, 154673, 38124, 211458, 53395, 3155, 101030, 78118, 38742, 76185, 133774, 216171, 222724, 125442, 185732, 77029, 70876, 185876, 54675, 13154, 91676, 112961, 137078, 156365, 76208, 150442, 111458, 190986, 199763, 98597, 148296, 221890, 8497, 150632, 47650, 168118, 104808, 51536, 212009, 53907, 120228, 188482, 167011, 34605, 19338, 121876, 201948, 58909, 133237, 187316, 177666]

def B910 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T910 : coverage (radices P910.kinds) P910.rules W910 ||| exceptions B910 = Slice.ones (radices P910.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_0: 4 marks, 1 runs, 268912 normalized boundary assignments -/
def P911 : Stencil := ⟨[], [(3, 0), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(5, 0), (4, 1), (3, 2), (4, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(1, 3)] : List (ℕ × ℕ)) then .run else .direct⟩

def W911 : List ℕ := [141745, 199755, 190978, 166550, 120324, 45930, 108325, 211969, 104300, 183218, 91356, 208089, 145769, 217153, 213707, 208961, 58074, 169366, 176770, 86324, 188546, 170646, 180914, 206937, 103724, 216139, 103980, 108901, 123140, 207897, 154033, 50026, 177158, 143465, 218307, 91932, 219201, 45906, 149320, 57498, 2702, 142449, 76696, 124740, 219137, 183344, 25250]

def B911 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T911 : coverage (radices P911.kinds) P911.rules W911 ||| exceptions B911 = Slice.ones (radices P911.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_0: 5 marks, 1 runs, 3764768 normalized boundary assignments -/
def P912 : Stencil := ⟨[], [(3, 0), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(3, 0), (5, 0), (4, 1), (3, 2), (4, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(1, 3)] : List (ℕ × ℕ)) then .run else .direct⟩

def W912 : List ℕ := [58074, 104300, 211969, 183218, 70876, 45930, 75549, 170646, 124421, 178694, 154033, 199755, 208089, 5396, 89331, 14433, 108325, 185748, 39598, 220163, 148298, 51882, 141173, 145769, 150643, 124164, 132941, 38100, 76193, 17034, 190978, 142449, 146350, 185908, 50026, 71452, 52459, 222749, 219201, 141745, 36051, 21780, 68518, 59229, 187443, 222412, 141705, 111426, 113198, 10337, 72606, 186753, 223770, 22164, 15649, 181170, 25226, 113705, 120324, 32915, 182656, 131149, 216139, 206040, 112993, 170630, 206937, 33427, 65830, 1805, 103272, 179074, 75573, 100133, 216131, 166550, 103788, 27210, 150443, 108333, 220187, 39662, 148875, 50002, 72414, 110849, 132494, 175024, 26186, 12946, 87476, 124420, 651, 11553, 60074, 21580, 112425, 20620]

def B912 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T912 : coverage (radices P912.kinds) P912.rules W912 ||| exceptions B912 = Slice.ones (radices P912.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_0: 4 marks, 1 runs, 268912 normalized boundary assignments -/
def P913 : Stencil := ⟨[], [(3, 0), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(5, 0), (4, 1), (3, 2), (5, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(1, 3)] : List (ℕ × ℕ)) then .run else .direct⟩

def W913 : List ℕ := [208089, 45930, 120324, 211969, 70876, 108325, 183218, 170646, 190978, 199755, 154033, 104300, 100453, 165142, 217217, 58074, 209153, 52138, 213835, 188482, 108965, 45906, 197259, 142577, 185747, 145769, 21907, 39592, 2149, 1805, 221898, 124460, 13606, 38744, 150640, 221260, 38748, 169174, 651, 153993, 185731, 113194, 124420, 149320, 40080, 2726, 111910, 77041, 74033]

def B913 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T913 : coverage (radices P913.kinds) P913.rules W913 ||| exceptions B913 = Slice.ones (radices P913.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_0: 5 marks, 1 runs, 3764768 normalized boundary assignments -/
def P914 : Stencil := ⟨[], [(3, 0), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(3, 0), (5, 0), (4, 1), (3, 2), (5, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(1, 3)] : List (ℕ × ℕ)) then .run else .direct⟩

def W914 : List ℕ := [199755, 141745, 190978, 120324, 208089, 45930, 211969, 39598, 91356, 108325, 183218, 170646, 104300, 21908, 148298, 89139, 75549, 14689, 58074, 113198, 5332, 52138, 222749, 150643, 187411, 10657, 111426, 71516, 25290, 112993, 11553, 222732, 22673, 38100, 178694, 220163, 124421, 185748, 19018, 87476, 13090, 221898, 121217, 150635, 142577, 32915, 189636, 72414, 213834, 85107, 42781, 145769, 5780, 137902, 68390, 76193, 187443, 33427, 25676, 131149, 150442, 201944, 100453, 58909, 216131, 141237, 65830, 104260, 211977, 66870, 651, 185012, 106797, 1813, 103272, 2702, 124460, 111913, 199771, 68198, 209153, 182704, 38748, 77041, 170678, 38102, 168070, 215128, 113697, 174976, 223322, 80225, 47658, 92253, 132685, 148338, 220185, 87459, 107296, 1302, 183411, 217219, 36011, 170128, 70364, 145966, 205528, 74485, 68899, 35987, 203968]

def B914 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T914 : coverage (radices P914.kinds) P914.rules W914 ||| exceptions B914 = Slice.ones (radices P914.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_0: 4 marks, 1 runs, 268912 normalized boundary assignments -/
def P915 : Stencil := ⟨[], [(3, 0), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(5, 0), (4, 1), (4, 2), (5, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(1, 3)] : List (ℕ × ℕ)) then .run else .direct⟩

def W915 : List ℕ := [145769, 183218, 141745, 178690, 199755, 170646, 118916, 120324, 45930, 104300, 58074, 211969, 208089, 165142, 70876, 108325, 213835, 180914, 188482, 209153, 169174, 100709, 166294, 50026, 91356, 216139, 220161, 91676, 207897, 50002, 142449, 52138, 70884, 197259, 145737, 151729, 197835, 50010, 108901, 58026, 182834, 153993, 219201]

def B915 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T915 : coverage (radices P915.kinds) P915.rules W915 ||| exceptions B915 = Slice.ones (radices P915.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_0: 5 marks, 1 runs, 3764768 normalized boundary assignments -/
def P916 : Stencil := ⟨[], [(3, 0), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(3, 0), (5, 0), (4, 1), (4, 2), (5, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(1, 3)] : List (ℕ × ℕ)) then .run else .direct⟩

def W916 : List ℕ := [208089, 120324, 45930, 178690, 170646, 183218, 211969, 70876, 154033, 39598, 199755, 59229, 25226, 21908, 145769, 104300, 58074, 76193, 124421, 75573, 220163, 17034, 100133, 85235, 10337, 87476, 5332, 71452, 68518, 148298, 112993, 124164, 52459, 150643, 51882, 176770, 113198, 187443, 141745, 132941, 10657, 113697, 25868, 58909, 216155, 72606, 146350, 5396, 42781, 221898, 219201, 170678, 36051, 17226, 190978, 169364, 91356, 185876, 134030, 121857, 145966, 222732, 12962, 185748, 75549, 166550, 206937, 85107, 38100, 110854, 180914, 150635, 113190, 25290, 39582, 47786, 213834, 33427, 108333, 124452, 185908, 182672, 14689, 220361, 51602, 68835, 174512, 219649, 103276, 136040, 108325, 221274, 14986, 221253]

def B916 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T916 : coverage (radices P916.kinds) P916.rules W916 ||| exceptions B916 = Slice.ones (radices P916.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_0: 5 marks, 1 runs, 3764768 normalized boundary assignments -/
def P917 : Stencil := ⟨[], [(3, 0), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(3, 0), (4, 1), (5, 1), (3, 2), (4, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(1, 3)] : List (ℕ × ℕ)) then .run else .direct⟩

def W917 : List ℕ := [145769, 183218, 141745, 178690, 199755, 170646, 120324, 45930, 104300, 108325, 211969, 208089, 91356, 17034, 89331, 21780, 14433, 58074, 138158, 124420, 5396, 51882, 25226, 59229, 181170, 142449, 220161, 71452, 27210, 34453, 80806, 103788, 22673, 190978, 216139, 10337, 70876, 87476, 141705, 68899, 50002, 182834, 45890, 52459, 220185, 154737, 153985, 124460, 124676, 70884, 206937, 146350, 12962, 50026, 145737, 42845, 217153, 91932, 35987, 103980, 91364, 153993, 207073, 201936, 65843, 207897, 72606, 132941, 68518, 155725, 5780, 47786, 176674, 181130, 220225, 125452, 124164, 36003, 57538, 71476, 174496, 183186, 15649, 132693, 103764, 204008, 168086, 154033, 133197, 145833, 22196, 183344, 170902, 89395, 219153, 143681, 219651, 211009, 25692, 219201, 13601, 183170, 218649, 219225, 146545, 207065, 189058, 181810, 67358, 109824, 103272, 8473, 49898, 109856, 115568, 22665, 23697, 139673]

def B917 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T917 : coverage (radices P917.kinds) P917.rules W917 ||| exceptions B917 = Slice.ones (radices P917.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_0: 5 marks, 1 runs, 3764768 normalized boundary assignments -/
def P918 : Stencil := ⟨[], [(3, 0), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(3, 0), (4, 1), (5, 1), (3, 2), (5, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(1, 3)] : List (ℕ × ℕ)) then .run else .direct⟩

def W918 : List ℕ := [208089, 45930, 120324, 211969, 70876, 108325, 170646, 183218, 190978, 199755, 154033, 104300, 145769, 25290, 21908, 14689, 142577, 58909, 89139, 45890, 145966, 10657, 5332, 34453, 52138, 133710, 42781, 190986, 212001, 137902, 91332, 91676, 56467, 181170, 85107, 13090, 157261, 219265, 17226, 80678, 58074, 25676, 22673, 176386, 165142, 87476, 100453, 168086, 71516, 103788, 47658, 213067, 219153, 175344, 98597, 176674, 216171, 120340, 123916, 215112, 154673, 168592, 123972, 170654, 141705, 211977, 108341, 101669, 68366, 207065, 208065, 122948, 125957, 132693, 115560, 4764, 70884, 219649, 52587, 89011, 13609, 153993, 176898, 135534, 58066, 141721, 219651, 190994, 206040, 210177, 199771, 118916, 100141, 174496, 36003, 206041, 26212, 88963, 182706, 23689, 202584, 50034, 166582, 68899, 87460, 44253, 120452, 19370, 219297, 145737, 25692, 133229, 34067, 120356, 34461, 90844, 197283, 41181, 209921, 181640, 141737, 53403, 117104, 145745, 103276, 13106, 6804, 201432, 33435, 72932, 206616, 144758, 11145, 219273]

def B918 : List ℕ := []


def W918_0 : List ℕ := [208089, 45930, 120324, 211969, 70876, 108325, 170646, 183218, 190978, 199755, 154033, 104300, 145769, 25290, 21908, 14689, 142577, 58909, 89139, 45890, 145966, 10657, 5332, 34453, 52138, 133710, 42781, 190986, 212001, 137902, 91332, 91676, 56467, 181170, 85107, 13090, 157261, 219265, 17226, 80678, 58074, 25676, 22673, 165142, 87476, 100453, 71516, 103788, 47658, 219153, 175344, 176674, 216171, 120340, 123916, 215112, 154673, 168592, 123972, 170654, 141705, 211977, 108341, 101669, 68366, 207065, 208065, 125957, 132693, 115560, 70884, 52587, 89011, 153993, 176898, 58066, 141721, 219651, 190994, 206040, 199771, 100141, 174496, 36003, 26212, 88963, 23689, 202584, 50034, 166582, 68899, 87460, 44253, 120452, 19370, 219297, 145737, 25692, 133229, 120356, 34461, 197283, 181640, 141737, 117104, 145745, 13106, 6804, 201432, 33435, 206616, 144758, 219273]

set_option maxRecDepth 100000 in
theorem N918_0 : Full (radices P918.kinds) [0] P918.rules W918_0
    (sliceBad (Slice.size [49, 14, 14, 14, 14]) 0 B918) := by
  decide +kernel


def W918_1 : List ℕ := [208089, 45930, 120324, 211969, 70876, 108325, 170646, 183218, 190978, 199755, 154033, 104300, 145769, 25290, 21908, 14689, 142577, 58909, 89139, 45890, 145966, 10657, 5332, 34453, 52138, 133710, 42781, 190986, 212001, 137902, 91332, 91676, 56467, 181170, 85107, 13090, 157261, 219265, 17226, 80678, 58074, 25676, 22673, 176386, 87476, 168086, 71516, 103788, 47658, 213067, 219153, 98597, 176674, 216171, 120340, 123916, 154673, 123972, 170654, 141705, 211977, 108341, 68366, 207065, 208065, 122948, 132693, 4764, 70884, 219649, 52587, 13609, 153993, 176898, 135534, 58066, 141721, 190994, 210177, 199771, 118916, 100141, 36003, 206041, 26212, 182706, 23689, 50034, 166582, 68899, 87460, 120452, 19370, 219297, 145737, 25692, 34067, 120356, 34461, 90844, 41181, 209921, 141737, 53403, 145745, 103276, 13106, 72932, 11145, 219273]

set_option maxRecDepth 100000 in
theorem N918_1 : Full (radices P918.kinds) [1] P918.rules W918_1
    (sliceBad (Slice.size [49, 14, 14, 14, 14]) 1 B918) := by
  decide +kernel


set_option maxHeartbeats 4000000 in
theorem N918 : Full (radices P918.kinds) [] P918.rules W918
    B918 :=
  full_of_slices_sub (b := 2) (r := [49, 14, 14, 14, 14]) (fun t => match t with
    | 0 => W918_0
    | 1 => W918_1
    | _ => [])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) fun t ht =>
    match t, ht with
    | 0, _ => ⟨by decide +kernel, N918_0⟩
    | 1, _ => ⟨by decide +kernel, N918_1⟩
    | _ + 2, h => absurd h (by omega)

theorem T918 : coverage (radices P918.kinds) P918.rules W918 ||| exceptions B918 = Slice.ones (radices P918.kinds) :=
  (full_iff _ _ _ _).2 N918

end Seven.GateG1
