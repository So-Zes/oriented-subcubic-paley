module

public import Draft.Parts.Kernel.RowSplit

@[expose] public section

/-!
# Gate tables of the single clusters, part 50

For each stencil `P i` the words `W i` (colourings of the core, three bits per vertex) cover every normalized
boundary assignment except the indices `B i` (`T i`); `S i` gives a directed request for every sign pattern of the
ports that allows an exceptional index (`plan i`).  Large tables are checked in slices of their leading digits
(`N i_t…`, see `Parts.Kernel.RowSplit`).
-/
namespace Seven.GateG1
open Seven.GateMirror
local notation "ℕ" => Nat
set_option Elab.async false
/-- K33_0: 3 marks, 2 runs, 941192 normalized boundary assignments -/
def P1157 : Stencil := ⟨[], [(3, 0), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(3, 0), (1, 3), (3, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(5, 0), (4, 1)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1157 : List ℕ := [211486, 137036, 121899, 84898, 190005, 44241, 90866, 47449, 153004, 199747, 186753, 100101, 201932, 115554, 166534, 165525, 2726, 1805, 84890, 3155, 113190, 44265, 222733, 137076, 22673, 187411, 156748, 176642, 123908, 78110, 174480, 148338, 38124, 39582, 210945, 3235, 53419, 11553, 8992, 216139, 2134, 170646, 17480, 155765, 115555, 113186, 222404, 76185, 120833, 18512, 223770, 199246, 135534, 157805, 124421, 178694, 213067, 208089, 224282, 2854, 8997, 215128]

def B1157 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1157 : coverage (radices P1157.kinds) P1157.rules W1157 ||| exceptions B1157 = Slice.ones (radices P1157.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_0: 3 marks, 2 runs, 941192 normalized boundary assignments -/
def P1158 : Stencil := ⟨[], [(3, 0), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(3, 0), (1, 3), (4, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(5, 0), (4, 1)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1158 : List ℕ := [121899, 84898, 47449, 190005, 137036, 211486, 44241, 90866, 153004, 19555, 6798, 100101, 166534, 199747, 10005, 201932, 115554, 113190, 174481, 39582, 187411, 150635, 1805, 141173, 2726, 222404, 186753, 111426, 3155, 52459, 75573, 222733, 76185, 148338, 223770, 185876, 108333, 216139, 17058, 4768, 53417, 155764, 185011, 78110, 206913, 45930, 148904, 37720, 53403, 5388, 10320, 4772, 109089, 142441, 171024, 210446, 199755]

def B1158 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1158 : coverage (radices P1158.kinds) P1158.rules W1158 ||| exceptions B1158 = Slice.ones (radices P1158.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_0: 3 marks, 2 runs, 941192 normalized boundary assignments -/
def P1159 : Stencil := ⟨[], [(3, 0), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(3, 0), (1, 3), (5, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(5, 0), (4, 1)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1159 : List ℕ := [211486, 44241, 90866, 153004, 121899, 190005, 47449, 137036, 84898, 19555, 6798, 10005, 199747, 166534, 100101, 201932, 115554, 174481, 113190, 187411, 222733, 150635, 39582, 75573, 3155, 2726, 1805, 198726, 48169, 99590, 120364, 99587, 19552, 45914, 185732, 208089, 85091, 10000, 187409, 164483, 150410, 155764, 35483, 107817, 211265, 121897, 7376, 223770, 70372, 77025, 135340, 146474, 218625, 165973, 16458]

def B1159 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1159 : coverage (radices P1159.kinds) P1159.rules W1159 ||| exceptions B1159 = Slice.ones (radices P1159.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_0: 2 marks, 2 runs, 67228 normalized boundary assignments -/
def P1160 : Stencil := ⟨[], [(3, 0), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(5, 1), (3, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(5, 0), (4, 1)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1160 : List ℕ := [53417, 90866, 137036, 211482, 84898, 44241, 99587, 174485, 78106, 148338, 121897, 47449, 201934, 164485, 155764, 133189, 147562, 120340, 153004, 221274, 2134, 39582]

def B1160 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1160 : coverage (radices P1160.kinds) P1160.rules W1160 ||| exceptions B1160 = Slice.ones (radices P1160.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_0: 3 marks, 2 runs, 941192 normalized boundary assignments -/
def P1161 : Stencil := ⟨[], [(3, 0), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(3, 0), (5, 1), (3, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(5, 0), (4, 1)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1161 : List ℕ := [211486, 137036, 90866, 44241, 84898, 121899, 190005, 47449, 153004, 199246, 1813, 19555, 6798, 101667, 186753, 111426, 222404, 75573, 141713, 70892, 187411, 222733, 39582, 13090, 5772, 108309, 11537, 164485, 19018, 2726, 216171, 113697, 164483, 70860, 3155, 137076, 50018, 170638, 99587, 99590, 44265, 146793, 223770, 55441, 58050, 186036, 201932, 90850, 121891, 113705, 222741, 88473, 80670, 6822, 22196, 198221]

def B1161 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1161 : coverage (radices P1161.kinds) P1161.rules W1161 ||| exceptions B1161 = Slice.ones (radices P1161.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_0: 3 marks, 2 runs, 941192 normalized boundary assignments -/
def P1162 : Stencil := ⟨[], [(3, 0), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(3, 0), (5, 1), (4, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(5, 0), (4, 1)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1162 : List ℕ := [190005, 44241, 153004, 211486, 84898, 121899, 137036, 90866, 47449, 19555, 6798, 10005, 52459, 113190, 198726, 141721, 111426, 198725, 1805, 187411, 2726, 3155, 108341, 223770, 70892, 222733, 186753, 103724, 148338, 199779, 189972, 216171, 201932, 78110, 99590, 39582, 19082, 120372, 176818, 174481, 157516, 100117, 88987, 72606, 113705, 155764, 164483, 164485, 137078, 54508, 183178, 99587, 144194, 169492, 215128, 201934, 181768]

def B1162 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1162 : coverage (radices P1162.kinds) P1162.rules W1162 ||| exceptions B1162 = Slice.ones (radices P1162.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_0: 3 marks, 2 runs, 941192 normalized boundary assignments -/
def P1163 : Stencil := ⟨[], [(3, 0), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(3, 0), (5, 1), (5, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(5, 0), (4, 1)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1163 : List ℕ := [190005, 153004, 211486, 44241, 90866, 121899, 47449, 137036, 84898, 11473, 19555, 6798, 34581, 185732, 112961, 221890, 137870, 157236, 47642, 85091, 1805, 80414, 174481, 56361, 108309, 199779, 198726, 10000, 99587, 141721, 187411, 198725, 70892, 222412, 186753, 19338, 99590, 45922, 155765, 115554, 50034, 104276, 185908, 113705, 201934, 6808, 154665, 78106, 91700, 205541, 77029, 3155, 191002, 215128, 221293, 210450]

def B1163 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1163 : coverage (radices P1163.kinds) P1163.rules W1163 ||| exceptions B1163 = Slice.ones (radices P1163.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_0: 2 marks, 2 runs, 67228 normalized boundary assignments -/
def P1164 : Stencil := ⟨[], [(3, 0), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(3, 2), (4, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(5, 0), (4, 1)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1164 : List ℕ := [53417, 78106, 155764, 44241, 198726, 137036, 223754, 153004, 115555, 90866, 47449, 84898, 185876, 164485, 147570, 76185, 37036, 74009, 210945, 56553, 139633]

def B1164 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1164 : coverage (radices P1164.kinds) P1164.rules W1164 ||| exceptions B1164 = Slice.ones (radices P1164.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_0: 3 marks, 2 runs, 941192 normalized boundary assignments -/
def P1165 : Stencil := ⟨[], [(3, 0), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(3, 0), (3, 2), (4, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(5, 0), (4, 1)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1165 : List ℕ := [137036, 211486, 90866, 44241, 121899, 84898, 190005, 47449, 153004, 6798, 10005, 19555, 199246, 165525, 101667, 111426, 186753, 222404, 39582, 150635, 75573, 76185, 187409, 103788, 113697, 52459, 180914, 189972, 148338, 198726, 19018, 201928, 99590, 99587, 11553, 5780, 55441, 198725, 78106, 211466, 15014, 72606, 157517, 120068, 53417, 136588, 11360, 1813, 27730, 117795, 81186, 59610, 23633, 207041, 152972, 5388, 80286, 215104, 1099]

def B1165 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1165 : coverage (radices P1165.kinds) P1165.rules W1165 ||| exceptions B1165 = Slice.ones (radices P1165.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_0: 2 marks, 2 runs, 67228 normalized boundary assignments -/
def P1166 : Stencil := ⟨[], [(3, 0), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(3, 2), (5, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(5, 0), (4, 1)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1166 : List ℕ := [53417, 90866, 137036, 99587, 44241, 78106, 174485, 211482, 150410, 47449, 115555, 84898, 150635, 221890, 74033, 164485, 121897, 39582, 56465, 22673, 148338, 157260]

def B1166 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1166 : coverage (radices P1166.kinds) P1166.rules W1166 ||| exceptions B1166 = Slice.ones (radices P1166.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_0: 3 marks, 2 runs, 941192 normalized boundary assignments -/
def P1167 : Stencil := ⟨[], [(3, 0), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(3, 0), (3, 2), (5, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(5, 0), (4, 1)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1167 : List ℕ := [137036, 211486, 90866, 190005, 44241, 121899, 47449, 84898, 153004, 5964, 174481, 19555, 165525, 199246, 101667, 222404, 111426, 75573, 1805, 2726, 39582, 150635, 19018, 11537, 187411, 222733, 80670, 115552, 164485, 6792, 53417, 91700, 78110, 38124, 10000, 198726, 198725, 82866, 27730, 155764, 142569, 99587, 201928, 221274, 60122, 22929, 85091, 164483, 187409, 111918, 207065, 190530, 35987, 14098, 141197, 146474, 5972, 110890, 176898, 182336, 101475, 99075]

def B1167 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1167 : coverage (radices P1167.kinds) P1167.rules W1167 ||| exceptions B1167 = Slice.ones (radices P1167.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_0: 3 marks, 2 runs, 941192 normalized boundary assignments -/
def P1168 : Stencil := ⟨[], [(3, 0), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(3, 0), (4, 2), (5, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(5, 0), (4, 1)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1168 : List ℕ := [137036, 190005, 211486, 90866, 121899, 47449, 153004, 44241, 84898, 6798, 10005, 19555, 164485, 201932, 164483, 34581, 185732, 174481, 112961, 115554, 221890, 91956, 113190, 222733, 43353, 187411, 150635, 3171, 99590, 99587, 154665, 82674, 92698, 198725, 185908, 198726, 39582, 12962, 101475, 22929, 1813, 48169, 173845, 59930, 2702, 148904, 121963, 150410, 70372, 9480, 165958, 42773, 5908, 152812, 214211, 174480, 165126]

def B1168 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1168 : coverage (radices P1168.kinds) P1168.rules W1168 ||| exceptions B1168 = Slice.ones (radices P1168.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_0: 3 marks, 2 runs, 941192 normalized boundary assignments -/
def P1169 : Stencil := ⟨[], [(3, 0), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(3, 0), (1, 3), (4, 1)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(5, 0), (5, 1)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1169 : List ℕ := [179241, 211494, 58572, 121875, 137044, 218676, 90818, 35470, 108341, 152964, 1805, 125466, 199763, 44265, 166566, 84874, 170654, 189965, 144226, 216171, 44257, 88465, 112961, 70892, 3171, 6814, 152972, 47441, 84914, 134243, 1813, 100109, 45890, 223770, 2702, 113186, 187409, 19563, 185908, 222732, 67349, 90850, 10037, 137068, 222404, 113705, 174513, 91340, 58074, 211470, 141721, 178722, 189973, 186753, 115546, 189996, 113190, 187427, 111474, 2718]

def B1169 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1169 : coverage (radices P1169.kinds) P1169.rules W1169 ||| exceptions B1169 = Slice.ones (radices P1169.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_0: 3 marks, 2 runs, 941192 normalized boundary assignments -/
def P1170 : Stencil := ⟨[], [(3, 0), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(3, 0), (4, 1), (4, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(5, 0), (5, 1)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1170 : List ℕ := [189965, 88465, 211494, 125466, 44257, 137044, 170654, 218676, 1813, 216171, 152964, 67349, 179241, 84890, 3171, 47425, 100109, 121875, 108341, 166566, 84874, 50034, 199763, 141721, 90818, 2702, 38124, 185908, 117803, 222412, 10037, 183178, 145729, 113705, 223770, 60042, 104276, 137076, 91340, 58050, 146529, 199779, 189973, 87428, 111458, 208097, 146342, 12930, 25860, 108889, 185876, 100149, 215562, 6814, 21764, 120332, 104998, 82674, 38740, 206349, 121873]

def B1170 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1170 : coverage (radices P1170.kinds) P1170.rules W1170 ||| exceptions B1170 = Slice.ones (radices P1170.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_0: 2 marks, 2 runs, 67228 normalized boundary assignments -/
def P1171 : Stencil := ⟨[], [(3, 0), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(0, 4), (4, 1)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(5, 0), (3, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1171 : List ℕ := [119299, 43225, 82354, 210950, 136556, 172981, 150346, 56467, 107301, 135532, 218115, 188933, 214091, 14614, 177158, 82866, 190469, 11553, 205017, 116075, 170134, 38612, 123429, 209926, 77217, 223325, 111918, 102764, 21643]

def B1171 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1171 : coverage (radices P1171.kinds) P1171.rules W1171 ||| exceptions B1171 = Slice.ones (radices P1171.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_0: 2 marks, 2 runs, 67228 normalized boundary assignments -/
def P1172 : Stencil := ⟨[], [(3, 0), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(1, 3), (4, 1)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(5, 0), (3, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1172 : List ℕ := [76057, 221762, 184372, 39774, 38612, 38062, 77217, 110633, 112897, 148083, 223770, 39254, 205017, 148875, 118123, 15138, 56465, 103788, 150346, 185908, 74677, 49514, 221274, 132685, 202950, 74161, 205001]

def B1172 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1172 : coverage (radices P1172.kinds) P1172.rules W1172 ||| exceptions B1172 = Slice.ones (radices P1172.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_0: 3 marks, 2 runs, 941192 normalized boundary assignments -/
def P1173 : Stencil := ⟨[], [(3, 0), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(3, 0), (1, 3), (4, 1)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(5, 0), (3, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1173 : List ℕ := [199246, 174005, 78626, 157260, 55441, 165525, 203486, 101667, 156748, 118123, 56465, 80674, 221762, 185476, 112897, 60122, 77217, 113510, 187793, 38060, 222925, 148082, 187795, 76057, 113705, 185908, 219137, 222924, 111426, 38612, 222404, 39774, 35987, 1805, 110638, 166037, 2662, 43225, 75573, 84914, 146793, 142761, 18512, 166038, 221213, 111918, 27210, 150635, 3347, 186753, 75504, 68382, 136556, 40144, 150346, 82354, 224325, 224285, 92378, 218116, 2702, 110626, 124933, 41197, 121379, 184339, 218636, 190485]

def B1173 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1173 : coverage (radices P1173.kinds) P1173.rules W1173 ||| exceptions B1173 = Slice.ones (radices P1173.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_0: 2 marks, 2 runs, 67228 normalized boundary assignments -/
def P1174 : Stencil := ⟨[], [(3, 0), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(4, 1), (5, 1)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(5, 0), (3, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1174 : List ℕ := [110633, 39774, 77217, 38060, 148083, 112897, 38612, 223770, 221890, 184372, 76061, 185476, 148875, 147562, 181170, 113697, 157260, 74033, 92890, 207065, 80674, 205017, 55441, 112961, 110889]

def B1174 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1174 : coverage (radices P1174.kinds) P1174.rules W1174 ||| exceptions B1174 = Slice.ones (radices P1174.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_0: 2 marks, 2 runs, 67228 normalized boundary assignments -/
def P1175 : Stencil := ⟨[], [(3, 0), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(4, 1), (4, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(5, 0), (3, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1175 : List ℕ := [110633, 39774, 185476, 76057, 77217, 148082, 221890, 38062, 112897, 75509, 223770, 148875, 185908, 38740, 221274, 150346, 181170, 87796, 111426, 153524, 90850, 17483, 184369, 6822]

def B1175 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1175 : coverage (radices P1175.kinds) P1175.rules W1175 ||| exceptions B1175 = Slice.ones (radices P1175.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_0: 2 marks, 2 runs, 67228 normalized boundary assignments -/
def P1176 : Stencil := ⟨[], [(3, 0), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(4, 1), (5, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(5, 0), (3, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1176 : List ℕ := [110633, 39774, 185476, 76057, 77217, 148082, 221890, 38062, 112897, 75509, 223770, 148875, 185908, 38740, 221274, 150346, 181170, 45097, 113697, 41241, 221762, 158282, 205017, 45353]

def B1176 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1176 : coverage (radices P1176.kinds) P1176.rules W1176 ||| exceptions B1176 = Slice.ones (radices P1176.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_0: 2 marks, 2 runs, 67228 normalized boundary assignments -/
def P1177 : Stencil := ⟨[], [(3, 0), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(1, 3), (4, 1)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(5, 0), (4, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1177 : List ℕ := [41113, 153460, 78562, 190853, 199182, 116011, 135276, 38740, 92573, 150410, 221274, 74033, 48361, 184500, 55124, 101411, 168084, 143465, 77025, 82226, 8329, 204889]

def B1177 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1177 : coverage (radices P1177.kinds) P1177.rules W1177 ||| exceptions B1177 = Slice.ones (radices P1177.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_0: 3 marks, 2 runs, 941192 normalized boundary assignments -/
def P1178 : Stencil := ⟨[], [(3, 0), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(3, 0), (1, 3), (4, 1)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(5, 0), (4, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1178 : List ℕ := [101411, 55633, 157068, 78562, 165397, 199182, 48361, 153460, 93082, 11361, 114987, 18184, 72606, 15010, 222733, 180914, 103724, 187411, 6224, 200798, 121153, 75573, 3155, 185876, 150635, 43353, 113190, 189058, 211009, 2726, 187409, 50026, 124164, 170902, 219201, 111426, 139377, 210118, 82674, 100133, 141173, 44265, 214219, 185732, 58074, 113158, 172720, 198157, 80806, 135278, 138344, 87860, 52459, 15441, 109088, 141425, 210434]

def B1178 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1178 : coverage (radices P1178.kinds) P1178.rules W1178 ||| exceptions B1178 = Slice.ones (radices P1178.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_0: 3 marks, 2 runs, 941192 normalized boundary assignments -/
def P1179 : Stencil := ⟨[], [(3, 0), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(3, 0), (1, 3), (4, 1)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(5, 0), (5, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1179 : List ℕ := [15393, 52331, 181106, 132877, 219521, 68262, 124100, 153140, 78690, 27146, 55697, 156876, 72350, 113186, 222733, 173877, 35923, 48169, 22929, 221890, 185732, 103660, 141109, 199310, 187411, 117867, 92698, 207257, 22036, 178497, 113190, 34581, 13154, 38124, 176962, 25804, 145769, 77025, 123586, 218500, 84890, 222732, 39582, 38740, 2702, 214411, 8928, 68707, 41241, 75573, 150635, 87604, 150632, 214408, 27724]

def B1179 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1179 : coverage (radices P1179.kinds) P1179.rules W1179 ||| exceptions B1179 = Slice.ones (radices P1179.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_0: 3 marks, 2 runs, 941192 normalized boundary assignments -/
def P1180 : Stencil := ⟨[], [(3, 0), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(3, 0), (0, 4), (5, 0)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(1, 3), (4, 1)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1180 : List ℕ := [120364, 100101, 18529, 9492, 191026, 45914, 166534, 4746, 211993, 199747, 91380, 39598, 141745, 137037, 154025, 50026, 185748, 44243, 75549, 112993, 221898, 84902, 70876, 93427, 187443, 150410, 211969, 120324, 190978, 38748, 113198, 150635, 72931, 222749, 10001, 9489, 4748, 6796, 75573, 178694, 50002, 77027, 78110, 79134, 144242, 215113, 26721, 125957, 134217, 20628, 55978, 40147, 150442, 149365, 166582, 45906, 125474, 2145, 106757, 144234, 35486, 222404, 14092, 187393, 104808, 145774, 210432, 219675, 125444]

def B1180 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1180 : coverage (radices P1180.kinds) P1180.rules W1180 ||| exceptions B1180 = Slice.ones (radices P1180.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_0: 3 marks, 2 runs, 941192 normalized boundary assignments -/
def P1181 : Stencil := ⟨[], [(3, 0), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(3, 0), (0, 4), (3, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(1, 3), (4, 1)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1181 : List ℕ := [45914, 120364, 93427, 18529, 9492, 166534, 100101, 4746, 211993, 199747, 91380, 154025, 108325, 50026, 70876, 44243, 183218, 145737, 170646, 120324, 178694, 141745, 5772, 211969, 216139, 191026, 56491, 157301, 91364, 9489, 173456, 80670, 19042, 50002, 53419, 75548, 117088, 55979, 190978, 18530, 199771, 22673, 70884, 149833, 3153, 650, 45930, 220163, 79134, 72414, 78110, 21130, 19554, 124421, 123948, 166582, 223320, 104300, 158837, 27732, 2722, 58066, 136013, 46957, 216155, 13090, 37586, 154033, 89011, 26721, 11537]

def B1181 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1181 : coverage (radices P1181.kinds) P1181.rules W1181 ||| exceptions B1181 = Slice.ones (radices P1181.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_0: 3 marks, 2 runs, 941192 normalized boundary assignments -/
def P1182 : Stencil := ⟨[], [(3, 0), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(3, 0), (0, 4), (4, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(1, 3), (4, 1)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1182 : List ℕ := [45914, 120364, 9492, 100101, 18529, 199747, 191026, 211993, 4746, 166534, 70876, 50026, 44243, 91380, 154025, 42837, 19106, 141745, 5900, 138126, 10337, 220163, 190978, 216139, 1300, 124421, 85219, 80806, 17034, 46941, 154033, 170646, 120324, 145769, 108325, 45930, 58074, 141173, 37586, 2129, 26380, 178694, 70884, 211969, 93427, 199771, 53419, 55979, 117088, 650, 84390, 51029, 149897, 89014, 76702, 23633, 59229, 39594, 52459, 44245, 136013, 56531, 34645, 22609, 51037, 10321, 6796]

def B1182 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1182 : coverage (radices P1182.kinds) P1182.rules W1182 ||| exceptions B1182 = Slice.ones (radices P1182.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_0: 3 marks, 2 runs, 941192 normalized boundary assignments -/
def P1183 : Stencil := ⟨[], [(3, 0), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(3, 0), (0, 4), (5, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(1, 3), (4, 1)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1183 : List ℕ := [120364, 166534, 9492, 100101, 18529, 4746, 191026, 199747, 211993, 91380, 45914, 170646, 216139, 154025, 108325, 70876, 220163, 178694, 141745, 124421, 50026, 201416, 18530, 117088, 4748, 173456, 53419, 157237, 9489, 55979, 91676, 158833, 19554, 145737, 89139, 145966, 58909, 184978, 2722, 106789, 10001, 131149, 203979, 3153, 190978, 84390, 120324, 6796, 74036, 79646, 203995, 60627, 142222, 168086, 120236, 211969, 37586, 100133, 99620, 38741, 157813, 183170, 149609, 215104, 6818, 80414]

def B1183 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1183 : coverage (radices P1183.kinds) P1183.rules W1183 ||| exceptions B1183 = Slice.ones (radices P1183.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_0: 3 marks, 2 runs, 941192 normalized boundary assignments -/
def P1184 : Stencil := ⟨[], [(3, 0), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(3, 0), (5, 0), (3, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(1, 3), (4, 1)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1184 : List ℕ := [211993, 91380, 100101, 120364, 166534, 191026, 199747, 45914, 39598, 174481, 112993, 75549, 4748, 173456, 216139, 154025, 150643, 9489, 6796, 50026, 18530, 115552, 70876, 56467, 124420, 68390, 154033, 220161, 178690, 34453, 157261, 38100, 76193, 201416, 15649, 148298, 119852, 108325, 222748, 166550, 78110, 158837, 213059, 55979, 108333, 221898, 155765, 79134, 19042, 5772, 168070, 104292, 98565, 179202, 44245, 218628, 53419, 183186, 145262, 117088, 56491, 45906, 219161, 60634, 189970, 123394, 168596, 177158, 120356]

def B1184 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1184 : coverage (radices P1184.kinds) P1184.rules W1184 ||| exceptions B1184 = Slice.ones (radices P1184.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_0: 3 marks, 2 runs, 941192 normalized boundary assignments -/
def P1185 : Stencil := ⟨[], [(3, 0), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(3, 0), (5, 0), (4, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(1, 3), (4, 1)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1185 : List ℕ := [120364, 166534, 191026, 100101, 211993, 91380, 154025, 199747, 45914, 85219, 39598, 141745, 216139, 10321, 38100, 70876, 17058, 75549, 112993, 173456, 4748, 138126, 150643, 50026, 170646, 124420, 178690, 220161, 25868, 108325, 144202, 88481, 42837, 71452, 153993, 187411, 100141, 113198, 199771, 154737, 201416, 166582, 78110, 190978, 158837, 155765, 179201, 9489, 45930, 79646, 91364, 140109, 220251, 6822, 134030, 120356, 85235, 52459, 222749, 104808, 113190, 6796, 163971, 221901, 10001, 148338, 104992]

def B1185 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1185 : coverage (radices P1185.kinds) P1185.rules W1185 ||| exceptions B1185 = Slice.ones (radices P1185.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_0: 3 marks, 2 runs, 941192 normalized boundary assignments -/
def P1186 : Stencil := ⟨[], [(3, 0), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(3, 0), (5, 0), (5, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(1, 3), (4, 1)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1186 : List ℕ := [211993, 91380, 100101, 120364, 166534, 191026, 199747, 45914, 39598, 10641, 85091, 112993, 148298, 38100, 70876, 221898, 150643, 154025, 42773, 185748, 75549, 76193, 45930, 115554, 154033, 201932, 113190, 222733, 190978, 137870, 178706, 124420, 220161, 50002, 75573, 154673, 91676, 9489, 52138, 117088, 100141, 4748, 93429, 2726, 150635, 47658, 173456, 179201, 65846, 218628, 199771, 201416, 18530, 190004, 35502, 125442, 144234, 210458, 79710, 108325, 216155, 25804, 90869, 183216, 166550, 211458, 98374, 222724, 169172, 112961, 3155]

def B1186 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1186 : coverage (radices P1186.kinds) P1186.rules W1186 ||| exceptions B1186 = Slice.ones (radices P1186.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_0: 3 marks, 2 runs, 941192 normalized boundary assignments -/
def P1187 : Stencil := ⟨[], [(3, 0), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(3, 0), (3, 2), (4, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(1, 3), (4, 1)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1187 : List ℕ := [45914, 120364, 199747, 191026, 166534, 211993, 100101, 91380, 154025, 42837, 170646, 216139, 108325, 50026, 70876, 21780, 85219, 18530, 201416, 25868, 141745, 12962, 190978, 10321, 183218, 211969, 4748, 120324, 5396, 17034, 117088, 145737, 208089, 104300, 58066, 146350, 87476, 91364, 27210, 145769, 23633, 178690, 124420, 154033, 70884, 100133, 5772, 53419, 173456, 91356, 98565, 55979, 50002, 11361, 215128, 211481, 22625, 88987, 8465, 60634, 146537, 58074, 32923, 108333, 108357, 217611, 138126, 173488, 24658, 27746, 9489]

def B1187 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1187 : coverage (radices P1187.kinds) P1187.rules W1187 ||| exceptions B1187 = Slice.ones (radices P1187.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_0: 3 marks, 2 runs, 941192 normalized boundary assignments -/
def P1188 : Stencil := ⟨[], [(3, 0), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(3, 0), (3, 2), (5, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(1, 3), (4, 1)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1188 : List ℕ := [211993, 91380, 100101, 120364, 166534, 191026, 199747, 154025, 45914, 9489, 201416, 19362, 4748, 117088, 216139, 141745, 173456, 34453, 18530, 70876, 220161, 178690, 170646, 124420, 108325, 45930, 208089, 133710, 189170, 137038, 120236, 104300, 68899, 211289, 91364, 183218, 22673, 52138, 41685, 158837, 98565, 79646, 155765, 44245, 55979, 137550, 78110, 84899, 103276, 58909, 120356, 211977, 89139, 219659, 93428, 5332, 25676, 10657, 196675, 176946, 142569, 115552, 19018, 145769, 66867, 153993, 27746, 21908, 219265, 17226, 168624, 66851, 168576, 107264, 214080]

def B1188 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1188 : coverage (radices P1188.kinds) P1188.rules W1188 ||| exceptions B1188 = Slice.ones (radices P1188.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_0: 3 marks, 2 runs, 941192 normalized boundary assignments -/
def P1189 : Stencil := ⟨[], [(3, 0), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(3, 0), (4, 2), (5, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(1, 3), (4, 1)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1189 : List ℕ := [154025, 191026, 100101, 211993, 199747, 120364, 166534, 5324, 45914, 108325, 50026, 170646, 91380, 42837, 17034, 117088, 18530, 141745, 211969, 71452, 120324, 120236, 10321, 138126, 190978, 5396, 199755, 189170, 91356, 4748, 173456, 51882, 85219, 211289, 157517, 6796, 9489, 52459, 19554, 137550, 201416, 154673, 12962, 208089, 47658, 71068, 87460, 183218, 168086, 5900, 220161, 157237, 80414, 53907, 104300, 142449, 21908, 10001, 10337, 80422, 201544, 22929, 208961, 207193, 180290]

def B1189 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1189 : coverage (radices P1189.kinds) P1189.rules W1189 ||| exceptions B1189 = Slice.ones (radices P1189.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_0: 3 marks, 2 runs, 941192 normalized boundary assignments -/
def P1190 : Stencil := ⟨[], [(3, 0), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(3, 0), (0, 4), (4, 1)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(1, 3), (4, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1190 : List ℕ := [10337, 21780, 59229, 45802, 166422, 154737, 42845, 191362, 212161, 51882, 124421, 199691, 14433, 5396, 12962, 77043, 120644, 178694, 25226, 183218, 91932, 220163, 135278, 202840, 34645, 89331, 52459, 25868, 82227, 99877, 138158, 172720, 17034, 146350, 41117, 36051, 22609, 70876, 68518, 153969, 116008, 132941, 101413, 7252, 149897, 79078, 14986, 70900, 39578, 134030, 56531, 85235, 10913, 169494, 69918, 206361, 206936, 2722, 138349, 3169, 141681, 165398, 58074, 86323, 120640, 1828, 41693, 216067, 186902, 24658, 7250]

def B1190 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1190 : coverage (radices P1190.kinds) P1190.rules W1190 ||| exceptions B1190 = Slice.ones (radices P1190.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_0: 2 marks, 2 runs, 67228 normalized boundary assignments -/
def P1191 : Stencil := ⟨[], [(3, 0), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(5, 0), (4, 1)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(1, 3), (4, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1191 : List ℕ := [208961, 99877, 169366, 154737, 119044, 197323, 47786, 206937, 125253, 108901, 165270, 91932, 50026, 69916, 183218, 188546, 218307, 217803, 124164, 103980, 86324, 100709, 170518, 166422, 142449, 153969, 180914, 174768, 81121]

def B1191 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1191 : coverage (radices P1191.kinds) P1191.rules W1191 ||| exceptions B1191 = Slice.ones (radices P1191.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_0: 3 marks, 2 runs, 941192 normalized boundary assignments -/
def P1192 : Stencil := ⟨[], [(3, 0), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(3, 0), (5, 0), (4, 1)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(1, 3), (4, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1192 : List ℕ := [99877, 212161, 91548, 138158, 120644, 17034, 85235, 47786, 190978, 199691, 14433, 142449, 42845, 21780, 154737, 80806, 71452, 25226, 10337, 56531, 124164, 157517, 5396, 219201, 166422, 176770, 50026, 68518, 206937, 36051, 104300, 207897, 141173, 72606, 183218, 132941, 52459, 113705, 134030, 185876, 25868, 180914, 156490, 120356, 45802, 211969, 103724, 68835, 172720, 170646, 135278, 60058, 163990, 111426, 202268, 109600, 53395, 165398, 185908, 202840, 179126]

def B1192 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1192 : coverage (radices P1192.kinds) P1192.rules W1192 ||| exceptions B1192 = Slice.ones (radices P1192.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_0: 3 marks, 2 runs, 941192 normalized boundary assignments -/
def P1193 : Stencil := ⟨[], [(3, 0), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(3, 0), (4, 1), (5, 1)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(1, 3), (4, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1193 : List ℕ := [10337, 59229, 47786, 17034, 212161, 120644, 166422, 191362, 199691, 14433, 85235, 21780, 25226, 42845, 138158, 91932, 5396, 154737, 99877, 80806, 124420, 103724, 56531, 176770, 50026, 141745, 219201, 134030, 212009, 202840, 157517, 82227, 60058, 34645, 71452, 89331, 124204, 180914, 176802, 146350, 25868, 71068, 68835, 219217, 108293, 183218, 52459, 199179, 213099, 141173, 216139, 36067, 153937, 51866, 124172, 91548, 53395, 219651, 16650, 202832, 116008, 168086, 24666, 41645, 145729, 108896, 145481]

def B1193 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1193 : coverage (radices P1193.kinds) P1193.rules W1193 ||| exceptions B1193 = Slice.ones (radices P1193.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_0: 3 marks, 2 runs, 941192 normalized boundary assignments -/
def P1194 : Stencil := ⟨[], [(3, 0), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(3, 0), (4, 1), (3, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(1, 3), (4, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1194 : List ℕ := [10337, 21780, 59229, 45802, 166422, 154737, 71452, 191362, 212161, 141173, 25226, 120132, 137838, 91932, 85299, 17034, 14433, 207065, 199691, 124420, 51882, 178690, 154033, 5204, 220161, 99877, 41117, 145769, 142449, 70876, 47786, 181170, 91556, 12962, 52459, 153929, 99885, 72606, 17162, 207897, 34453, 133710, 211137, 141681, 103724, 178738, 58202, 120644, 157581, 165270, 70884, 180786, 56659, 106797, 220185, 91364, 103980, 5908, 45930, 34003, 120068]

def B1194 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1194 : coverage (radices P1194.kinds) P1194.rules W1194 ||| exceptions B1194 = Slice.ones (radices P1194.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_0: 3 marks, 2 runs, 941192 normalized boundary assignments -/
def P1195 : Stencil := ⟨[], [(3, 0), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(3, 0), (4, 1), (5, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(1, 3), (4, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1195 : List ℕ := [10337, 47786, 59229, 154737, 71452, 146350, 21780, 25226, 212161, 99877, 72606, 120644, 25868, 14433, 142449, 190978, 199691, 180914, 103724, 153969, 124420, 80806, 104300, 91548, 22609, 176770, 5396, 208089, 138158, 220161, 17034, 206937, 45802, 134030, 34645, 82227, 108325, 85235, 12962, 51882, 120196, 91932, 170646, 141673, 216139, 182834, 36051, 133646, 146537, 42845, 116008, 68835, 211009, 141737, 210433, 123180, 107136, 204929]

def B1195 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1195 : coverage (radices P1195.kinds) P1195.rules W1195 ||| exceptions B1195 = Slice.ones (radices P1195.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_0: 2 marks, 2 runs, 67228 normalized boundary assignments -/
def P1196 : Stencil := ⟨[], [(3, 0), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(0, 4), (4, 1)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(1, 3), (5, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1196 : List ℕ := [139569, 214411, 59485, 107237, 72350, 178502, 103660, 145966, 170326, 42781, 218499, 89139, 49258, 17226, 137902, 124421, 183218, 4244, 52331, 86691, 156365, 85107, 5988, 205057]

def B1196 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1196 : coverage (radices P1196.kinds) P1196.rules W1196 ||| exceptions B1196 = Slice.ones (radices P1196.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_0: 3 marks, 2 runs, 941192 normalized boundary assignments -/
def P1197 : Stencil := ⟨[], [(3, 0), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(3, 0), (0, 4), (4, 1)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(1, 3), (5, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1197 : List ℕ := [22036, 103660, 176962, 68262, 52331, 132877, 219521, 181106, 15393, 141109, 207257, 72350, 124100, 35923, 27146, 58909, 154033, 89139, 145966, 91356, 17226, 52138, 5332, 10657, 71516, 187058, 150641, 166550, 39594, 199771, 176978, 142577, 199755, 100133, 214408, 65827, 170320, 107237, 221249, 215113, 133774, 75548, 34581, 189122, 75188, 154166, 164498, 157197, 137902, 99620, 184978, 68707, 74467, 25804, 102532, 46637, 154126]

def B1197 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1197 : coverage (radices P1197.kinds) P1197.rules W1197 ||| exceptions B1197 = Slice.ones (radices P1197.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_0: 3 marks, 2 runs, 941192 normalized boundary assignments -/
def P1198 : Stencil := ⟨[], [(3, 0), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(3, 0), (5, 0), (4, 1)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(1, 3), (5, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1198 : List ℕ := [15393, 124100, 132877, 207257, 52331, 176962, 27146, 68262, 22036, 181106, 219521, 103660, 72350, 154033, 108325, 35923, 77041, 45930, 170646, 141109, 199755, 91356, 10657, 17226, 150442, 208089, 112993, 38100, 221898, 183218, 26124, 23569, 185748, 14882, 108333, 220187, 137902, 42781, 85107, 185908, 211969, 215946, 108293, 132909, 47662, 11489, 142577, 27170, 112961, 145934, 221890, 146473, 178706]

def B1198 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1198 : coverage (radices P1198.kinds) P1198.rules W1198 ||| exceptions B1198 = Slice.ones (radices P1198.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_0: 3 marks, 2 runs, 941192 normalized boundary assignments -/
def P1199 : Stencil := ⟨[], [(3, 0), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(3, 0), (4, 1), (5, 1)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(1, 3), (5, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1199 : List ℕ := [207257, 124100, 15393, 132877, 52331, 176962, 68262, 22036, 219521, 181106, 141109, 103660, 27146, 35923, 72350, 89139, 45930, 58909, 145966, 207265, 5332, 181066, 85107, 42781, 170646, 137902, 71516, 108325, 124108, 216139, 141745, 219537, 145769, 183218, 87476, 91676, 213067, 115528, 53379, 208089, 10657, 107232, 34581, 189122, 156365, 169808, 100453, 211969, 215944, 98381, 106789, 153985, 84875, 211465]

def B1199 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1199 : coverage (radices P1199.kinds) P1199.rules W1199 ||| exceptions B1199 = Slice.ones (radices P1199.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_0: 3 marks, 2 runs, 941192 normalized boundary assignments -/
def P1200 : Stencil := ⟨[], [(3, 0), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(3, 0), (4, 1), (3, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(1, 3), (5, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1200 : List ℕ := [207257, 14882, 52331, 132877, 124100, 72350, 23569, 181106, 103660, 141109, 35923, 26124, 176962, 89267, 219521, 22036, 52138, 14689, 25290, 68262, 21908, 71516, 154673, 47658, 208089, 91356, 133902, 100141, 10657, 142577, 34389, 15393, 108325, 190978, 133774, 120324, 211969, 17226, 183186, 65699, 107232, 85107, 25676, 107237, 42909, 59485, 144654, 104292, 54675, 87732, 45930, 22673, 144649, 170320, 183218, 58066, 42781, 175408]

def B1200 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1200 : coverage (radices P1200.kinds) P1200.rules W1200 ||| exceptions B1200 = Slice.ones (radices P1200.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_0: 3 marks, 2 runs, 941192 normalized boundary assignments -/
def P1201 : Stencil := ⟨[], [(3, 0), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(3, 0), (4, 1), (4, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(1, 3), (5, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1201 : List ℕ := [23569, 68262, 141109, 103660, 176962, 207257, 52331, 132877, 15393, 124100, 181106, 35923, 27146, 72350, 219521, 21908, 91356, 14689, 52138, 5332, 104300, 142577, 17226, 58909, 25290, 154033, 183218, 108325, 47658, 10657, 170646, 70876, 216139, 68835, 87476, 124420, 137902, 211265, 169360, 107237, 154673, 216155, 107232, 189058, 178690, 146537, 214411, 85043, 137774, 5972, 214408, 8457]

def B1201 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1201 : coverage (radices P1201.kinds) P1201.rules W1201 ||| exceptions B1201 = Slice.ones (radices P1201.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_0: 3 marks, 2 runs, 941192 normalized boundary assignments -/
def P1202 : Stencil := ⟨[], [(3, 0), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(3, 0), (0, 4), (5, 0)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(4, 1), (5, 1)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1202 : List ℕ := [124468, 208081, 50018, 187433, 39566, 108309, 216163, 1284, 113182, 58098, 137037, 220201, 178714, 2113, 183202, 87468, 100109, 67349, 170638, 222773, 145753, 75540, 150627, 220179, 153985, 75573, 38124, 642, 70860, 77027, 124428, 141713, 183178, 39582, 91332, 134243, 150635, 178726, 185908, 6814, 187435, 45890, 13612, 2702, 125466, 38733, 40171, 84878, 178718, 212001, 199779, 121873, 10004, 91340, 60627, 4738, 134251, 218676, 124469]

def B1202 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1202 : coverage (radices P1202.kinds) P1202.rules W1202 ||| exceptions B1202 = Slice.ones (radices P1202.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_0: 3 marks, 2 runs, 941192 normalized boundary assignments -/
def P1203 : Stencil := ⟨[], [(3, 0), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(3, 0), (0, 4), (3, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(4, 1), (5, 1)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1203 : List ℕ := [124468, 170638, 50018, 108309, 220203, 216163, 208081, 70860, 178714, 642, 166566, 154001, 124428, 2113, 87468, 58098, 1284, 145753, 183202, 100109, 45890, 153985, 75572, 199763, 70892, 150633, 104268, 208097, 6810, 190986, 124437, 178726, 50034, 91332, 141721, 183194, 5780, 19553, 39562, 212001, 15657, 207057, 212009, 78110, 154534, 22196, 124469, 178702, 23721, 75540, 56467, 107820, 116565, 100149, 26689, 66822, 4770, 123908, 120340, 149593, 133209, 157789]

def B1203 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1203 : coverage (radices P1203.kinds) P1203.rules W1203 ||| exceptions B1203 = Slice.ones (radices P1203.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_0: 3 marks, 2 runs, 941192 normalized boundary assignments -/
def P1204 : Stencil := ⟨[], [(3, 0), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(3, 0), (0, 4), (4, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(4, 1), (5, 1)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1204 : List ℕ := [124468, 208081, 50018, 220203, 642, 108309, 104268, 58098, 170638, 178714, 216163, 166566, 145753, 25860, 70860, 87468, 141713, 183202, 45890, 220177, 100109, 2113, 67348, 153985, 216171, 75572, 72606, 124429, 45922, 146342, 191002, 38741, 120372, 208097, 199763, 50034, 91372, 88990, 19561, 44259, 179242, 12570, 166542, 70852, 24692, 104792, 84878, 91332, 14425, 168110, 158829, 55946, 52459, 10033, 213107, 212009, 164482, 221936, 19538, 150625, 8497, 112140, 20633]

def B1204 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1204 : coverage (radices P1204.kinds) P1204.rules W1204 ||| exceptions B1204 = Slice.ones (radices P1204.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_0: 3 marks, 2 runs, 941192 normalized boundary assignments -/
def P1205 : Stencil := ⟨[], [(3, 0), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(3, 0), (0, 4), (5, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(4, 1), (5, 1)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1205 : List ℕ := [124468, 170638, 50018, 108309, 220203, 216163, 208081, 642, 178714, 70860, 166566, 58098, 124428, 1284, 154001, 145753, 100109, 87468, 2113, 183202, 75540, 39562, 216171, 212001, 170654, 150625, 108341, 220177, 190986, 178726, 104268, 77011, 45938, 91332, 141721, 104276, 199763, 145729, 6810, 183178, 99588, 10036, 124437, 208097, 175006, 91372, 149365, 9516, 20649, 58893, 181672, 58050, 46933, 68691, 21170, 5356, 117080, 124469, 166558, 145958, 158945, 178702]

def B1205 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1205 : coverage (radices P1205.kinds) P1205.rules W1205 ||| exceptions B1205 = Slice.ones (radices P1205.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_0: 3 marks, 2 runs, 941192 normalized boundary assignments -/
def P1206 : Stencil := ⟨[], [(3, 0), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(3, 0), (5, 0), (3, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(4, 1), (5, 1)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1206 : List ℕ := [178714, 104268, 141713, 222772, 150627, 170638, 108309, 124468, 50018, 220201, 70860, 199763, 75541, 166566, 25668, 35470, 145753, 13058, 187435, 208097, 22657, 185772, 222773, 50034, 183202, 39582, 113178, 183178, 153985, 216163, 121897, 15657, 68390, 221938, 104276, 100109, 76185, 45890, 113182, 208081, 91332, 22196, 35987, 133189, 6814, 157261, 150635, 78110, 6798, 10037, 112961, 212009, 124436, 133734, 77033, 191002, 177714, 19554, 44245, 13569, 211482, 222741, 141721, 179233]

def B1206 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1206 : coverage (radices P1206.kinds) P1206.rules W1206 ||| exceptions B1206 = Slice.ones (radices P1206.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_0: 3 marks, 2 runs, 941192 normalized boundary assignments -/
def P1207 : Stencil := ⟨[], [(3, 0), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(3, 0), (5, 0), (4, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(4, 1), (5, 1)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1207 : List ℕ := [124468, 208081, 50018, 187433, 39566, 216163, 108309, 58098, 145753, 22593, 104268, 141713, 220201, 178714, 134243, 166566, 70860, 67349, 25860, 183178, 45890, 87468, 150635, 222773, 80798, 183202, 170638, 91332, 113182, 208097, 5908, 75573, 125466, 42837, 153985, 199763, 212009, 120372, 39582, 14401, 191002, 5388, 10321, 22324, 124428, 85219, 178698, 51850, 218676, 6822, 176818, 52459, 19563, 113186, 17074, 121897, 222732, 220177, 187435, 103948, 190004]

def B1207 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1207 : coverage (radices P1207.kinds) P1207.rules W1207 ||| exceptions B1207 = Slice.ones (radices P1207.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_0: 3 marks, 2 runs, 941192 normalized boundary assignments -/
def P1208 : Stencil := ⟨[], [(3, 0), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(3, 0), (5, 0), (5, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(4, 1), (5, 1)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1208 : List ℕ := [124468, 208081, 50018, 187433, 39566, 216163, 141713, 220201, 112985, 22913, 58098, 104276, 100109, 75541, 70860, 183202, 178718, 170638, 25796, 134243, 211482, 87468, 13122, 222773, 141721, 183178, 113182, 58050, 187435, 166566, 208097, 216171, 100117, 10037, 145729, 150635, 91332, 199763, 85091, 104268, 19338, 14657, 1813, 156402, 75573, 19555, 47454, 10001, 108341, 88987, 77009, 186769, 189964, 6822, 157205, 189122, 145753, 52106, 113186, 5356, 191002, 212001, 124428, 113178]

def B1208 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1208 : coverage (radices P1208.kinds) P1208.rules W1208 ||| exceptions B1208 = Slice.ones (radices P1208.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_0: 3 marks, 2 runs, 941192 normalized boundary assignments -/
def P1209 : Stencil := ⟨[], [(3, 0), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(3, 0), (3, 2), (4, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(4, 1), (5, 1)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1209 : List ℕ := [145753, 183202, 170638, 178714, 141713, 104268, 216163, 108309, 220201, 208081, 124468, 50018, 91332, 153985, 58098, 70860, 12930, 87468, 100109, 199763, 14401, 104276, 11553, 183178, 87860, 23721, 47770, 216171, 208097, 26228, 22657, 178722, 15130, 25668, 70892, 34445, 108341, 220177, 133734, 181154, 191002, 25900, 132685, 124428, 145817, 22196, 141393, 141697, 15657, 211033, 219137, 19042, 142689, 49986, 25266, 217651, 210969, 72916, 71572, 23193, 11033]

def B1209 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1209 : coverage (radices P1209.kinds) P1209.rules W1209 ||| exceptions B1209 = Slice.ones (radices P1209.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_0: 3 marks, 2 runs, 941192 normalized boundary assignments -/
def P1210 : Stencil := ⟨[], [(3, 0), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(3, 0), (3, 2), (5, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(4, 1), (5, 1)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1210 : List ℕ := [208081, 50018, 124468, 220201, 108309, 70860, 166566, 104268, 178714, 183178, 141713, 216163, 58098, 21892, 13058, 145753, 25668, 87468, 104276, 100109, 170638, 19042, 199763, 108341, 14657, 68883, 133734, 26228, 216171, 15130, 23721, 208097, 34445, 170654, 183202, 58050, 50034, 22657, 5324, 168110, 188978, 210969, 125468, 17250, 141721, 146785, 119852, 91372, 14681, 87956, 10641, 201456, 154665, 33413, 179242, 21932, 87428, 155765, 145729, 13106, 121900, 34949, 142569, 201928, 9473, 60106, 207057, 103072, 170128, 10969, 210249]

def B1210 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1210 : coverage (radices P1210.kinds) P1210.rules W1210 ||| exceptions B1210 = Slice.ones (radices P1210.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_0: 3 marks, 2 runs, 941192 normalized boundary assignments -/
def P1211 : Stencil := ⟨[], [(3, 0), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(3, 0), (4, 2), (5, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(4, 1), (5, 1)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1211 : List ℕ := [141713, 216163, 178714, 104268, 170638, 183202, 124468, 208081, 220201, 108309, 91340, 50018, 22593, 87468, 14657, 58098, 145753, 91332, 166566, 183178, 208097, 220177, 70860, 216171, 100109, 104276, 14401, 108341, 60058, 22324, 15002, 68819, 178698, 21932, 25860, 70892, 59914, 146473, 50034, 141697, 89107, 170654, 91956, 25266, 120196, 52459, 87236, 141721, 199763, 142561, 51746, 10641, 5420, 219225, 48026, 220193, 92020, 15465, 145793, 87564, 145497]

def B1211 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1211 : coverage (radices P1211.kinds) P1211.rules W1211 ||| exceptions B1211 = Slice.ones (radices P1211.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_0: 2 marks, 2 runs, 67228 normalized boundary assignments -/
def P1212 : Stencil := ⟨[], [(3, 0), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(3, 0), (5, 0)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(4, 1), (3, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1212 : List ℕ := [5260, 155049, 91892, 16994, 47962, 10513, 138062, 42709, 85411, 112897, 35987, 132685, 185476, 68390, 188930, 181170, 103788, 26188, 185876, 2726, 207065, 119812, 206541, 112961]

def B1212 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1212 : coverage (radices P1212.kinds) P1212.rules W1212 ||| exceptions B1212 = Slice.ones (radices P1212.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_0: 2 marks, 2 runs, 67228 normalized boundary assignments -/
def P1213 : Stencil := ⟨[], [(3, 0), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(0, 4), (5, 0)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(4, 1), (3, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1213 : List ℕ := [5260, 80158, 16994, 156277, 10513, 54443, 138062, 42709, 85411, 217603, 177158, 124933, 206541, 142761, 112966, 218123, 105318, 69852, 117602, 223768, 188466, 185011, 111109]

def B1213 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1213 : coverage (radices P1213.kinds) P1213.rules W1213 ||| exceptions B1213 = Slice.ones (radices P1213.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_0: 3 marks, 2 runs, 941192 normalized boundary assignments -/
def P1214 : Stencil := ⟨[], [(3, 0), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(3, 0), (0, 4), (5, 0)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(4, 1), (3, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1214 : List ℕ := [5260, 155049, 16994, 91892, 10513, 47962, 138062, 42709, 85411, 99588, 132685, 164482, 80670, 56491, 198721, 221762, 219137, 176642, 142761, 123908, 22673, 71412, 13090, 52058, 222733, 25676, 113510, 3155, 2726, 174480, 155765, 52587, 72414, 207065, 1813, 218116, 201928, 185908, 184371, 111916, 124933, 170134, 164998, 91893, 74468, 27234, 110638, 169616, 150410, 103788, 115552, 23697, 75573, 112897, 122925, 141237, 202440, 32923, 111106, 178182, 1812]

def B1214 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1214 : coverage (radices P1214.kinds) P1214.rules W1214 ||| exceptions B1214 = Slice.ones (radices P1214.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_0: 3 marks, 2 runs, 941192 normalized boundary assignments -/
def P1215 : Stencil := ⟨[], [(3, 0), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(3, 0), (0, 4), (1, 3)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(4, 1), (3, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1215 : List ℕ := [16994, 91892, 138062, 10513, 155049, 5260, 47962, 42709, 85411, 99588, 132685, 210969, 188978, 119852, 164482, 198721, 56467, 80678, 25676, 103788, 176642, 219137, 123908, 207065, 181170, 53419, 117600, 155765, 175504, 202440, 78110, 22673, 68899, 185010, 52587, 170646, 120364, 13090, 68390, 35987, 100101, 133710, 141237, 80670, 111916, 108325, 72414, 19553, 118828, 137078, 76534, 51053, 56491, 8468, 154025, 44269, 84382, 2185, 1801]

def B1215 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1215 : coverage (radices P1215.kinds) P1215.rules W1215 ||| exceptions B1215 = Slice.ones (radices P1215.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_0: 3 marks, 2 runs, 941192 normalized boundary assignments -/
def P1216 : Stencil := ⟨[], [(3, 0), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(3, 0), (0, 4), (5, 1)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(4, 1), (3, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1216 : List ℕ := [16994, 91892, 138062, 10513, 155049, 5260, 47962, 42709, 85411, 119852, 188978, 198721, 99588, 164482, 210969, 157301, 56491, 25676, 80670, 103788, 13090, 181170, 219137, 141721, 123908, 35987, 68390, 132685, 176642, 50034, 207065, 22673, 70892, 72414, 52587, 141237, 27226, 124429, 111916, 178726, 11537, 115552, 19042, 53403, 22196, 208081, 104308, 133710, 150414, 132693, 220179, 674, 223297, 5772, 111620, 112180, 118828]

def B1216 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1216 : coverage (radices P1216.kinds) P1216.rules W1216 ||| exceptions B1216 = Slice.ones (radices P1216.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_0: 3 marks, 2 runs, 941192 normalized boundary assignments -/
def P1217 : Stencil := ⟨[], [(3, 0), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(3, 0), (0, 4), (4, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(4, 1), (3, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1217 : List ℕ := [5260, 155049, 42709, 16994, 47962, 10513, 91892, 85411, 138062, 119812, 188978, 198721, 210969, 164482, 99588, 56491, 13090, 157301, 22673, 80670, 25676, 123908, 72414, 219137, 103788, 141237, 52459, 68835, 146537, 68390, 40147, 60058, 207065, 35987, 22156, 132685, 146857, 174480, 6794, 18513, 41309, 157557, 146793, 87860, 176770, 84902, 9484, 60250, 5780, 206937, 77027, 34517, 137037]

def B1217 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1217 : coverage (radices P1217.kinds) P1217.rules W1217 ||| exceptions B1217 = Slice.ones (radices P1217.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_0: 3 marks, 2 runs, 941192 normalized boundary assignments -/
def P1218 : Stencil := ⟨[], [(3, 0), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(3, 0), (0, 4), (5, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(4, 1), (3, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1218 : List ℕ := [5260, 42709, 47962, 85411, 16994, 10513, 138062, 155049, 91892, 210969, 119852, 188978, 99588, 164482, 198721, 80670, 56491, 157301, 25676, 22673, 13090, 207065, 103788, 181170, 123908, 176642, 219137, 100613, 5844, 166022, 6794, 164998, 118828, 44243, 133710, 137037, 120236, 188466, 34581, 84902, 19553, 146793, 197699, 202440, 206017, 84891, 175504, 132685, 149366, 223297, 47642, 27338, 37021, 2634, 181122, 177158]

def B1218 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1218 : coverage (radices P1218.kinds) P1218.rules W1218 ||| exceptions B1218 = Slice.ones (radices P1218.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_0: 2 marks, 2 runs, 67228 normalized boundary assignments -/
def P1219 : Stencil := ⟨[], [(3, 0), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(5, 0), (1, 3)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(4, 1), (3, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1219 : List ℕ := [208921, 91892, 164998, 155049, 100613, 47962, 118828, 181170, 108325, 188466, 103788, 216139, 207065, 170134, 197707, 16994, 185876, 117600, 187409, 123429, 10005, 202440, 40296, 40080, 8465]

def B1219 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1219 : coverage (radices P1219.kinds) P1219.rules W1219 ||| exceptions B1219 = Slice.ones (radices P1219.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_0: 3 marks, 2 runs, 941192 normalized boundary assignments -/
def P1220 : Stencil := ⟨[], [(3, 0), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(3, 0), (5, 0), (1, 3)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(4, 1), (3, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1220 : List ℕ := [16994, 91892, 138062, 155049, 47962, 10513, 5260, 42709, 85411, 221762, 68390, 185476, 132685, 35987, 112897, 208921, 120364, 191026, 197187, 207065, 103788, 19018, 188978, 123908, 113697, 181170, 210969, 53419, 202440, 25676, 87476, 13090, 11553, 150955, 50002, 166534, 22673, 176642, 219137, 185876, 47450, 117600, 91356, 100613, 76705, 123948, 197699, 174480, 88987, 223754, 60628, 140681, 222925, 72920, 53931, 178177, 155765, 111649, 3155, 113666, 2662]

def B1220 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1220 : coverage (radices P1220.kinds) P1220.rules W1220 ||| exceptions B1220 = Slice.ones (radices P1220.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_0: 2 marks, 2 runs, 67228 normalized boundary assignments -/
def P1221 : Stencil := ⟨[], [(3, 0), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(5, 0), (5, 1)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(4, 1), (3, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1221 : List ℕ := [208921, 155049, 91892, 197187, 169102, 52066, 100613, 213603, 47962, 108821, 188466, 71372, 164998, 107301, 141713, 214091, 219153, 103788, 69868, 181170, 212001, 119852, 213571]

def B1221 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1221 : coverage (radices P1221.kinds) P1221.rules W1221 ||| exceptions B1221 = Slice.ones (radices P1221.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_0: 3 marks, 2 runs, 941192 normalized boundary assignments -/
def P1222 : Stencil := ⟨[], [(3, 0), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(3, 0), (5, 0), (5, 1)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(4, 1), (3, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1222 : List ℕ := [16994, 91892, 138062, 155049, 10513, 47962, 5260, 42709, 85411, 210969, 119852, 188978, 221762, 185476, 112897, 132685, 35987, 68390, 207065, 103788, 181170, 72414, 15138, 150635, 27210, 50034, 108341, 15633, 141237, 164998, 185908, 53419, 197699, 197187, 223770, 113705, 113510, 166022, 202440, 22156, 123916, 70892, 154001, 199779, 117600, 188442, 89515, 210945, 177682, 25202, 222922, 157789, 178722, 211482, 107816, 196699, 219657, 35486]

def B1222 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1222 : coverage (radices P1222.kinds) P1222.rules W1222 ||| exceptions B1222 = Slice.ones (radices P1222.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_0: 2 marks, 2 runs, 67228 normalized boundary assignments -/
def P1223 : Stencil := ⟨[], [(3, 0), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(5, 0), (4, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(4, 1), (3, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1223 : List ℕ := [208921, 91892, 164998, 155049, 100613, 52058, 118828, 181170, 47962, 188466, 107301, 170390, 169094, 19555, 202440, 204889, 150632, 201932, 175504, 175505, 170134, 119852, 49306, 149104]

def B1223 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1223 : coverage (radices P1223.kinds) P1223.rules W1223 ||| exceptions B1223 = Slice.ones (radices P1223.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_0: 3 marks, 2 runs, 941192 normalized boundary assignments -/
def P1224 : Stencil := ⟨[], [(3, 0), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(3, 0), (5, 0), (4, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(4, 1), (3, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1224 : List ℕ := [5260, 155049, 42709, 47962, 91892, 16994, 10513, 138062, 85411, 112897, 188930, 119852, 210969, 185476, 132685, 35987, 68390, 181170, 157557, 72606, 25676, 13090, 207065, 187411, 211482, 189106, 190004, 197187, 113705, 219137, 103724, 22164, 197699, 80798, 123908, 52058, 56555, 211033, 164998, 166022, 71412, 38740, 11553, 222925, 68835, 140681, 215626, 39582, 21644, 174480, 132981, 25378, 89507, 38612, 87860, 104448, 169990]

def B1224 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1224 : coverage (radices P1224.kinds) P1224.rules W1224 ||| exceptions B1224 = Slice.ones (radices P1224.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_0: 2 marks, 2 runs, 67228 normalized boundary assignments -/
def P1225 : Stencil := ⟨[], [(3, 0), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(5, 0), (5, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(4, 1), (3, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1225 : List ℕ := [208921, 91892, 100613, 155049, 197187, 47962, 188466, 103788, 207065, 118828, 181170, 197771, 107301, 205081, 154665, 180658, 211289, 5260, 223754, 52058, 176642, 84896, 185475, 54444]

def B1225 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1225 : coverage (radices P1225.kinds) P1225.rules W1225 ||| exceptions B1225 = Slice.ones (radices P1225.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_0: 3 marks, 2 runs, 941192 normalized boundary assignments -/
def P1226 : Stencil := ⟨[], [(3, 0), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(3, 0), (5, 0), (5, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(4, 1), (3, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1226 : List ℕ := [5260, 42709, 155049, 10513, 47962, 16994, 138062, 91892, 85411, 47642, 157301, 119852, 221762, 112897, 185476, 68390, 35987, 181170, 176642, 219137, 207065, 103788, 113705, 190004, 25676, 13090, 174481, 53419, 197187, 208921, 202440, 19362, 174480, 72414, 188466, 100613, 99077, 150955, 117600, 125988, 71540, 164998, 78110, 109856, 77025, 157197, 120236, 197699, 26188, 170134, 22153, 44240, 39256, 11473, 213826, 187795, 119812, 218121, 202444, 84899, 100614, 201864]

def B1226 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1226 : coverage (radices P1226.kinds) P1226.rules W1226 ||| exceptions B1226 = Slice.ones (radices P1226.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_0: 3 marks, 2 runs, 941192 normalized boundary assignments -/
def P1227 : Stencil := ⟨[], [(3, 0), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(3, 0), (1, 3), (4, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(4, 1), (3, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1227 : List ℕ := [10513, 138062, 16994, 91892, 155049, 42709, 5260, 47962, 85411, 119852, 188978, 210969, 35987, 68390, 132685, 22673, 120068, 207065, 211009, 72606, 176642, 189058, 52459, 108325, 87476, 219137, 58074, 141173, 19018, 78110, 164998, 188466, 175504, 104300, 68899, 145769, 80806, 21644, 5780, 117600, 156277, 197187, 53419, 183218, 66275, 157517, 197699, 45930, 177158, 100613, 14601, 124164, 141745, 19042, 115552, 142761, 14609]

def B1227 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1227 : coverage (radices P1227.kinds) P1227.rules W1227 ||| exceptions B1227 = Slice.ones (radices P1227.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_0: 3 marks, 2 runs, 941192 normalized boundary assignments -/
def P1228 : Stencil := ⟨[], [(3, 0), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(3, 0), (1, 3), (5, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(4, 1), (3, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1228 : List ℕ := [10513, 85411, 5260, 47962, 42709, 16994, 138062, 155049, 91892, 210969, 188978, 119852, 35987, 132685, 68390, 207065, 181170, 103788, 197187, 166534, 99077, 208921, 100613, 155765, 5836, 123908, 22673, 117600, 15649, 118828, 164998, 25676, 176642, 145769, 22164, 188466, 120236, 175504, 219137, 168624, 17250, 19018, 91700, 11473, 58074, 84891, 189042, 56491, 66339, 197707, 10641, 47450, 181872, 218633, 173840, 211201, 83363, 107936, 173296, 206025]

def B1228 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1228 : coverage (radices P1228.kinds) P1228.rules W1228 ||| exceptions B1228 = Slice.ones (radices P1228.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_0: 3 marks, 2 runs, 941192 normalized boundary assignments -/
def P1229 : Stencil := ⟨[], [(3, 0), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(3, 0), (5, 1), (4, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(4, 1), (3, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1229 : List ℕ := [10513, 47962, 85411, 5260, 91892, 16994, 155049, 42709, 138062, 210969, 188978, 119852, 141721, 13090, 197187, 52459, 68390, 197699, 123908, 22673, 176642, 219137, 103724, 19018, 141173, 25676, 35987, 108341, 72414, 211009, 22156, 206937, 157301, 115552, 99077, 60058, 17010, 21676, 176818, 178722, 56531, 14617, 51538, 11361, 181170, 132693, 175504, 72606, 15138, 189058, 87860, 212009, 206873, 133710, 50034, 107784, 214027]

def B1229 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1229 : coverage (radices P1229.kinds) P1229.rules W1229 ||| exceptions B1229 = Slice.ones (radices P1229.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_0: 3 marks, 2 runs, 941192 normalized boundary assignments -/
def P1230 : Stencil := ⟨[], [(3, 0), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(3, 0), (5, 1), (5, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(4, 1), (3, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1230 : List ℕ := [10513, 85411, 47962, 5260, 42709, 16994, 138062, 155049, 91892, 210969, 188978, 119852, 197187, 80670, 197699, 189122, 133710, 157301, 34453, 56491, 68899, 183202, 22673, 13090, 42741, 25676, 103788, 119812, 166022, 164998, 5964, 85419, 11681, 99077, 19018, 100613, 207065, 220177, 119940, 157197, 188930, 5844, 189042, 11489, 141721, 50034, 191002, 189170, 19042, 103564, 176178, 5772, 80422, 219161, 123972, 169160]

def B1230 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1230 : coverage (radices P1230.kinds) P1230.rules W1230 ||| exceptions B1230 = Slice.ones (radices P1230.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_0: 3 marks, 2 runs, 941192 normalized boundary assignments -/
def P1231 : Stencil := ⟨[], [(3, 0), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(3, 0), (4, 2), (5, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(4, 1), (3, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1231 : List ℕ := [10513, 85411, 5260, 47962, 42709, 16994, 138062, 155049, 91892, 154665, 210969, 188978, 120196, 34453, 68899, 133710, 189170, 5836, 19362, 211289, 123908, 17250, 56491, 11665, 120108, 211009, 197187, 118828, 100613, 52459, 22673, 197699, 141173, 157261, 35987, 59930, 99077, 80806, 201928, 80670, 87860, 72606, 5780, 11553, 156277, 180274, 117600, 11473, 214088, 45338, 144745, 219137, 164998, 196699, 175376, 107008, 116736]

def B1231 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1231 : coverage (radices P1231.kinds) P1231.rules W1231 ||| exceptions B1231 = Slice.ones (radices P1231.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_0: 3 marks, 2 runs, 941192 normalized boundary assignments -/
def P1232 : Stencil := ⟨[], [(3, 0), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(3, 0), (5, 0), (1, 3)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(4, 1), (4, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1232 : List ℕ := [10321, 47770, 157557, 19106, 211033, 56555, 120108, 166406, 5900, 189106, 80806, 219201, 199683, 91956, 138126, 85219, 42837, 154729, 198157, 176770, 124164, 166931, 68518, 104300, 208089, 183218, 60058, 15457, 100101, 185908, 52459, 141173, 21772, 23633, 72606, 25868, 113705, 11361, 34645, 103684, 175121, 215562, 211993, 120644, 115552, 155765, 170646, 191410, 18186, 116008, 17058, 14417, 39582, 220251, 25250, 99173, 172720, 36051, 222732, 141385, 108069, 14409, 99845, 18514]

def B1232 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1232 : coverage (radices P1232.kinds) P1232.rules W1232 ||| exceptions B1232 = Slice.ones (radices P1232.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_0: 3 marks, 2 runs, 941192 normalized boundary assignments -/
def P1233 : Stencil := ⟨[], [(3, 0), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(3, 0), (5, 0), (5, 1)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(4, 1), (4, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1233 : List ℕ := [10321, 47770, 157557, 120108, 211033, 154729, 17058, 91956, 5388, 189106, 80806, 56555, 99853, 138126, 199699, 85219, 42837, 68518, 80798, 176770, 60058, 103724, 22609, 121153, 25868, 146537, 87860, 206937, 166414, 117282, 202252, 180914, 36051, 175121, 100902, 52459, 124164, 108053, 72606, 211482, 141173, 3155, 25250, 81129, 157517, 6798, 124788, 154731, 91957, 141697, 26420, 174465, 169492, 182794, 15002, 209602, 185908, 170662, 220395, 198157, 99861]

def B1233 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1233 : coverage (radices P1233.kinds) P1233.rules W1233 ||| exceptions B1233 = Slice.ones (radices P1233.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_0: 3 marks, 2 runs, 941192 normalized boundary assignments -/
def P1234 : Stencil := ⟨[], [(3, 0), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(3, 0), (5, 0), (3, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(4, 1), (4, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1234 : List ℕ := [5388, 189106, 80798, 120172, 19106, 211033, 11345, 157557, 47770, 124164, 56555, 17186, 189362, 219201, 100902, 211137, 42837, 166931, 87860, 138126, 198157, 52459, 207065, 146537, 10385, 85283, 5772, 120108, 169492, 188930, 132941, 154729, 10005, 5196, 176770, 19042, 68518, 181170, 36051, 60058, 3155, 121897, 91956, 111426, 180786, 141133, 189828, 11537, 42645, 89315, 115552, 70372, 197315, 140681, 103788, 9993, 206873, 206913, 211161, 221892, 140680, 111873, 119812]

def B1234 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1234 : coverage (radices P1234.kinds) P1234.rules W1234 ||| exceptions B1234 = Slice.ones (radices P1234.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_0: 3 marks, 2 runs, 941192 normalized boundary assignments -/
def P1235 : Stencil := ⟨[], [(3, 0), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(3, 0), (5, 0), (5, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(4, 1), (4, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1235 : List ℕ := [5388, 80798, 154729, 10321, 120108, 157557, 176770, 91956, 17058, 60058, 56555, 211033, 138126, 34325, 100902, 85219, 198157, 42837, 87860, 124164, 189106, 211482, 219201, 103724, 68643, 121153, 209602, 202252, 206937, 117282, 175121, 146537, 189828, 180914, 47770, 134030, 72606, 166931, 157237, 172720, 6798, 19555, 18186, 80414, 52459, 81121, 10005, 141133, 85027, 55124, 56363, 10913, 165254, 11473, 135286, 21900, 34645, 201928, 107168, 197827, 137038, 165251, 142569, 197315, 27530, 169492, 104512, 87924, 98949, 115522, 197891]

def B1235 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1235 : coverage (radices P1235.kinds) P1235.rules W1235 ||| exceptions B1235 = Slice.ones (radices P1235.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_0: 3 marks, 2 runs, 941192 normalized boundary assignments -/
def P1236 : Stencil := ⟨[], [(3, 0), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(3, 0), (1, 3), (5, 1)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(4, 1), (4, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1236 : List ℕ := [10321, 47770, 85219, 120108, 157557, 166406, 5900, 154729, 191410, 42837, 212185, 19106, 91956, 138126, 99845, 15457, 56555, 132941, 80798, 36051, 219201, 27274, 199683, 178722, 141721, 22609, 145769, 103724, 25868, 120692, 11361, 58074, 180914, 70860, 7252, 175120, 153969, 176770, 124164, 68518, 52435, 170654, 103948, 189106, 19082, 82227, 214536, 68835, 202840, 10913, 5908, 211033, 120068, 79086, 182674, 206937, 134030, 141173, 181776, 211481, 18186, 153457]

def B1236 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1236 : coverage (radices P1236.kinds) P1236.rules W1236 ||| exceptions B1236 = Slice.ones (radices P1236.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_0: 3 marks, 2 runs, 941192 normalized boundary assignments -/
def P1237 : Stencil := ⟨[], [(3, 0), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(3, 0), (1, 3), (3, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(4, 1), (4, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1237 : List ℕ := [10321, 120108, 157557, 211161, 5900, 166406, 189106, 19106, 154729, 80798, 85219, 42837, 189314, 5196, 199683, 211009, 26380, 138126, 56555, 120172, 15010, 181170, 17186, 99845, 11537, 211033, 58074, 10385, 11361, 176770, 132941, 91548, 87860, 70876, 68518, 103724, 23633, 153929, 22609, 11409, 5708, 191026, 141745, 50026, 19210, 210969, 87476, 12962, 60058, 119812, 100141, 141197, 5772, 146537, 47770, 180786, 219329, 25234, 17042]

def B1237 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1237 : coverage (radices P1237.kinds) P1237.rules W1237 ||| exceptions B1237 = Slice.ones (radices P1237.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_0: 3 marks, 2 runs, 941192 normalized boundary assignments -/
def P1238 : Stencil := ⟨[], [(3, 0), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(3, 0), (1, 3), (5, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(4, 1), (4, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1238 : List ℕ := [10321, 47770, 157557, 19106, 211033, 56555, 120108, 189106, 5900, 166406, 219201, 199683, 80806, 91956, 138126, 85219, 42837, 23633, 99845, 206937, 25996, 146537, 176770, 36051, 191410, 120684, 132941, 212185, 154729, 21772, 103724, 26380, 180914, 12962, 60058, 45786, 108069, 85027, 22865, 52435, 141173, 124164, 199747, 14417, 100101, 52122, 70876, 103980, 208065, 15457, 153961, 211993, 141641, 11361, 19082, 103264, 103268, 157237, 170678]

def B1238 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1238 : coverage (radices P1238.kinds) P1238.rules W1238 ||| exceptions B1238 = Slice.ones (radices P1238.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_0: 3 marks, 2 runs, 941192 normalized boundary assignments -/
def P1239 : Stencil := ⟨[], [(3, 0), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(3, 0), (5, 1), (3, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(4, 1), (4, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1239 : List ℕ := [10321, 154729, 211161, 5388, 91956, 120108, 157557, 42837, 19106, 166438, 47770, 189106, 138126, 120132, 80798, 199699, 85219, 56555, 103788, 132941, 189314, 211033, 11361, 181170, 176770, 99861, 124164, 141721, 219201, 5908, 19210, 70892, 207905, 212009, 60058, 87860, 199179, 197827, 68518, 50018, 11409, 5716, 45890, 206937, 153937, 135278, 145753, 36051, 176642, 103956, 173584, 170526, 19018, 22156, 207041, 27226, 13090, 103692, 166414, 169984, 23633]

def B1239 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1239 : coverage (radices P1239.kinds) P1239.rules W1239 ||| exceptions B1239 = Slice.ones (radices P1239.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_0: 3 marks, 2 runs, 941192 normalized boundary assignments -/
def P1240 : Stencil := ⟨[], [(3, 0), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(3, 0), (5, 1), (5, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(4, 1), (4, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1240 : List ℕ := [10321, 47770, 157557, 120108, 211033, 154729, 17058, 91956, 5388, 189106, 80806, 56555, 99853, 138126, 35859, 85219, 42837, 68518, 219201, 146537, 87860, 25868, 80798, 103724, 176770, 60058, 99861, 180914, 208097, 182794, 207889, 91524, 14417, 137742, 166438, 72606, 15585, 52459, 5972, 132981, 206937, 27530, 183202, 22617, 133774, 68494, 141633, 191002, 22865, 10913, 220201, 58034, 145753, 172720, 216099, 146665, 219457, 153001, 181632, 180530, 45794, 203288, 169344, 12569]

def B1240 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1240 : coverage (radices P1240.kinds) P1240.rules W1240 ||| exceptions B1240 = Slice.ones (radices P1240.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_0: 3 marks, 2 runs, 941192 normalized boundary assignments -/
def P1241 : Stencil := ⟨[], [(3, 0), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(3, 0), (3, 2), (5, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(4, 1), (4, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1241 : List ℕ := [10321, 120108, 157557, 211161, 5388, 189106, 80798, 17058, 120172, 211033, 56555, 91956, 138126, 68643, 85283, 42837, 133646, 34325, 189314, 176770, 219201, 85219, 10385, 146537, 42645, 60058, 181170, 34581, 5196, 137806, 11537, 132941, 210969, 19042, 68835, 17186, 92084, 5772, 59930, 87604, 154729, 211265, 134030, 5324, 11409, 19234, 36051, 207041, 87860, 123908, 206937, 85347, 56531, 68707, 210945, 146665, 15441, 12962, 11361, 27210, 68518, 180866]

def B1241 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1241 : coverage (radices P1241.kinds) P1241.rules W1241 ||| exceptions B1241 = Slice.ones (radices P1241.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_0: 2 marks, 2 runs, 67228 normalized boundary assignments -/
def P1242 : Stencil := ⟨[], [(3, 0), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(3, 0), (0, 4)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(4, 1), (5, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1242 : List ℕ := [176962, 132877, 103660, 207257, 26124, 35923, 68262, 85091, 181106, 56363, 120236, 42773, 80414, 137870, 157237, 185010, 141109, 124100, 142569, 52331, 34581, 11473, 219521, 164482, 52122]

def B1242 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1242 : coverage (radices P1242.kinds) P1242.rules W1242 ||| exceptions B1242 = Slice.ones (radices P1242.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_0: 2 marks, 2 runs, 67228 normalized boundary assignments -/
def P1243 : Stencil := ⟨[], [(3, 0), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(3, 0), (5, 0)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(4, 1), (5, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1243 : List ℕ := [176962, 26124, 68262, 207257, 103660, 52331, 141109, 15393, 42773, 154665, 189170, 19362, 47642, 201932, 156402, 219521, 215946, 80414, 5964, 35923, 132877, 11489, 52122, 157237, 79734, 210177, 184964]

def B1243 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1243 : coverage (radices P1243.kinds) P1243.rules W1243 ||| exceptions B1243 = Slice.ones (radices P1243.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_0: 2 marks, 2 runs, 67228 normalized boundary assignments -/
def P1244 : Stencil := ⟨[], [(3, 0), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(3, 0), (1, 3)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(4, 1), (5, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1244 : List ℕ := [207257, 14882, 103660, 181106, 35923, 141109, 72350, 22028, 52331, 137870, 91700, 154665, 47642, 42773, 68262, 132877, 115552, 155765, 56339, 216155, 80422, 201928, 17250, 220041, 142537, 91380, 9417]

def B1244 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1244 : coverage (radices P1244.kinds) P1244.rules W1244 ||| exceptions B1244 = Slice.ones (radices P1244.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_0: 2 marks, 2 runs, 67228 normalized boundary assignments -/
def P1245 : Stencil := ⟨[], [(3, 0), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(3, 0), (5, 1)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(4, 1), (5, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1245 : List ℕ := [207257, 52331, 124100, 132877, 23585, 176962, 72350, 137870, 189170, 208081, 157237, 181106, 85091, 47642, 42773, 219521, 80414, 17250, 104268, 183202, 141109, 212001, 80222, 174480]

def B1245 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1245 : coverage (radices P1245.kinds) P1245.rules W1245 ||| exceptions B1245 = Slice.ones (radices P1245.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_0: 2 marks, 2 runs, 67228 normalized boundary assignments -/
def P1246 : Stencil := ⟨[], [(3, 0), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(3, 0), (3, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(4, 1), (5, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1246 : List ℕ := [207257, 52331, 14882, 72350, 132917, 176962, 26124, 124100, 211289, 42773, 80414, 137870, 120236, 19362, 56363, 142569, 5324, 188978, 181106, 85347, 59994, 68707, 133710, 10641, 52122, 11537, 157237, 11473]

def B1246 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1246 : coverage (radices P1246.kinds) P1246.rules W1246 ||| exceptions B1246 = Slice.ones (radices P1246.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_0: 2 marks, 2 runs, 67228 normalized boundary assignments -/
def P1247 : Stencil := ⟨[], [(3, 0), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(3, 0), (4, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(4, 1), (5, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1247 : List ℕ := [23569, 52331, 207257, 132877, 124100, 181106, 68262, 11473, 211289, 137870, 154729, 72350, 35923, 120236, 19362, 14858, 56363, 52122, 17250, 211033, 103620, 91956]

def B1247 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1247 : coverage (radices P1247.kinds) P1247.rules W1247 ||| exceptions B1247 = Slice.ones (radices P1247.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_0: 3 marks, 2 runs, 941192 normalized boundary assignments -/
def P1248 : Stencil := ⟨[], [(3, 0), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(3, 0), (0, 4), (5, 0)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(4, 1), (5, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1248 : List ℕ := [176962, 207257, 103660, 27146, 132877, 68262, 52331, 22036, 141109, 72350, 124100, 181106, 85091, 47642, 91700, 154665, 42773, 137870, 201932, 174481, 219521, 56363, 115554, 35923, 5972, 215946, 80414, 80217, 11489, 14858, 111916, 157237, 156402, 165958, 117856, 1805, 71540, 174480, 123589, 2726, 54700, 164482, 214400, 178518, 218499, 103040, 223321, 1812, 38740, 80222, 76710, 77025, 88732, 26124, 206216, 156405, 197253, 60498, 197251, 41243, 14886, 66211, 201410]

def B1248 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1248 : coverage (radices P1248.kinds) P1248.rules W1248 ||| exceptions B1248 = Slice.ones (radices P1248.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_0: 3 marks, 2 runs, 941192 normalized boundary assignments -/
def P1249 : Stencil := ⟨[], [(3, 0), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(3, 0), (0, 4), (1, 3)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(4, 1), (5, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1249 : List ℕ := [22036, 52331, 141109, 72350, 124100, 132877, 181106, 207257, 26124, 103660, 35923, 219521, 137870, 189170, 80414, 17250, 85091, 211289, 56363, 10641, 68262, 176962, 157237, 5324, 42773, 120236, 44243, 111916, 52122, 154025, 108325, 45914, 19338, 91380, 164482, 5972, 14882, 215129, 103620, 132917, 53419, 174480, 59930, 117856, 155765, 78110, 82787, 68707, 39570, 178738, 133774, 149325, 124453, 26705, 185904, 74972, 97]

def B1249 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1249 : coverage (radices P1249.kinds) P1249.rules W1249 ||| exceptions B1249 = Slice.ones (radices P1249.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_0: 3 marks, 2 runs, 941192 normalized boundary assignments -/
def P1250 : Stencil := ⟨[], [(3, 0), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(3, 0), (0, 4), (5, 1)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(4, 1), (5, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1250 : List ℕ := [26124, 35923, 181106, 219521, 72350, 141109, 103660, 68262, 52331, 176962, 132877, 207257, 27170, 124100, 47642, 10641, 120236, 42773, 157237, 137870, 80414, 85091, 56363, 211289, 183202, 142569, 5324, 145753, 91700, 17250, 154665, 170638, 164482, 52323, 223321, 87468, 189170, 104268, 11473, 133774, 70860, 99588, 132917, 174480, 178518, 145729, 150414, 10004, 100421, 214411, 144905]

def B1250 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1250 : coverage (radices P1250.kinds) P1250.rules W1250 ||| exceptions B1250 = Slice.ones (radices P1250.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_0: 3 marks, 2 runs, 941192 normalized boundary assignments -/
def P1251 : Stencil := ⟨[], [(3, 0), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(3, 0), (0, 4), (3, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(4, 1), (5, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1251 : List ℕ := [124100, 132877, 72350, 52331, 22036, 207257, 181106, 14882, 141109, 211289, 5964, 68262, 11473, 35923, 19362, 189170, 154665, 91700, 176962, 137934, 219521, 42773, 120236, 85091, 52122, 56363, 103660, 164482, 111916, 198721, 157237, 137870, 80414, 71540, 47642, 11537, 42901, 87732, 59994, 201928, 27745, 77027, 78110, 53419, 82787, 25676, 10449, 1812, 47898, 38741, 215104, 215945, 170134, 9420, 5780, 76710, 178038, 188930]

def B1251 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1251 : coverage (radices P1251.kinds) P1251.rules W1251 ||| exceptions B1251 = Slice.ones (radices P1251.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_0: 3 marks, 2 runs, 941192 normalized boundary assignments -/
def P1252 : Stencil := ⟨[], [(3, 0), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(3, 0), (0, 4), (4, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(4, 1), (5, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1252 : List ℕ := [176962, 207257, 35923, 26124, 141109, 103660, 68262, 132877, 219521, 17250, 189170, 52331, 11473, 72350, 120236, 137037, 19362, 56363, 80414, 124100, 211033, 10641, 111916, 181106, 137870, 91956, 154729, 22036, 157237, 47770, 85219, 42773, 211289, 47642, 142569, 198721, 164482, 1292, 86195, 86707, 15393, 189250, 9484, 52122, 154665, 11297, 71540, 185026, 141173, 1420, 5388]

def B1252 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1252 : coverage (radices P1252.kinds) P1252.rules W1252 ||| exceptions B1252 = Slice.ones (radices P1252.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_0: 3 marks, 2 runs, 941192 normalized boundary assignments -/
def P1253 : Stencil := ⟨[], [(3, 0), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(3, 0), (5, 0), (1, 3)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(4, 1), (5, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1253 : List ℕ := [15393, 72350, 181106, 132877, 124100, 207257, 52331, 22036, 103660, 10641, 219521, 17250, 35923, 91700, 137870, 211289, 100101, 120236, 5324, 189170, 85091, 176962, 68262, 45914, 154665, 170646, 11473, 54700, 141109, 215946, 5964, 78110, 115552, 166534, 142569, 191026, 80217, 199747, 141101, 211265, 26124, 58066, 53419, 174480, 5326, 126189, 169812, 155765, 117666, 157773, 175313, 56363, 185732, 98981, 10005, 196699, 198725, 70372]

def B1253 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1253 : coverage (radices P1253.kinds) P1253.rules W1253 ||| exceptions B1253 = Slice.ones (radices P1253.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_0: 3 marks, 2 runs, 941192 normalized boundary assignments -/
def P1254 : Stencil := ⟨[], [(3, 0), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(3, 0), (5, 0), (5, 1)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(4, 1), (5, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1254 : List ℕ := [22036, 68262, 176962, 103660, 141109, 207257, 52331, 27146, 219521, 137870, 124100, 91700, 154665, 47642, 42773, 181106, 216163, 72350, 109793, 132877, 156402, 5964, 10641, 120236, 35923, 80217, 15393, 115554, 58098, 80414, 85091, 170638, 220203, 52130, 178718, 17250, 104268, 208081, 124469, 11473, 19338, 52122, 100117, 169844, 137886, 71500, 54700, 157237, 151721, 173840, 58050, 150410, 177682, 100421]

def B1254 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1254 : coverage (radices P1254.kinds) P1254.rules W1254 ||| exceptions B1254 = Slice.ones (radices P1254.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_0: 3 marks, 2 runs, 941192 normalized boundary assignments -/
def P1255 : Stencil := ⟨[], [(3, 0), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(3, 0), (5, 0), (3, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(4, 1), (5, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1255 : List ℕ := [176962, 26124, 68262, 207257, 52331, 103660, 141109, 15393, 47642, 19362, 11473, 154665, 137870, 91700, 54700, 71540, 35923, 17250, 219521, 189170, 211289, 132877, 124100, 142569, 42773, 215946, 5964, 85347, 72350, 120196, 68707, 59994, 181106, 80414, 165958, 197251, 157237, 146729, 56363, 222412, 113446, 156402, 174480, 5324, 98949, 38740, 100421, 70324, 189508, 113186, 175313, 53419, 197891, 60653, 168576, 201412, 113953, 197379, 86707, 107205, 209666, 184836, 100486, 136392]

def B1255 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1255 : coverage (radices P1255.kinds) P1255.rules W1255 ||| exceptions B1255 = Slice.ones (radices P1255.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_0: 3 marks, 2 runs, 941192 normalized boundary assignments -/
def P1256 : Stencil := ⟨[], [(3, 0), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(3, 0), (5, 0), (4, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(4, 1), (5, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1256 : List ℕ := [176962, 207257, 35923, 103660, 26124, 141109, 68262, 15393, 120236, 181106, 137870, 11473, 211289, 19362, 72350, 5964, 189170, 52331, 132877, 91956, 154729, 124100, 211353, 10005, 121897, 47770, 5324, 190004, 174481, 219521, 85091, 42837, 211482, 17250, 189298, 120004, 189058, 169812, 77025, 120108, 157237, 211009, 115554, 18954, 202252, 54572, 113697, 154857, 34581, 222018, 134030, 120897, 79961, 142441]

def B1256 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1256 : coverage (radices P1256.kinds) P1256.rules W1256 ||| exceptions B1256 = Slice.ones (radices P1256.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_0: 3 marks, 2 runs, 941192 normalized boundary assignments -/
def P1257 : Stencil := ⟨[], [(3, 0), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(3, 0), (1, 3), (5, 1)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(4, 1), (5, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1257 : List ℕ := [207257, 22036, 52331, 132877, 72350, 176962, 124100, 68262, 219521, 26124, 103660, 181106, 141109, 35923, 154665, 47642, 91700, 137870, 216163, 42773, 10641, 70860, 50018, 208081, 104268, 14882, 181090, 58098, 145753, 120236, 170638, 85091, 211993, 166534, 100101, 56363, 52122, 17250, 191026, 199747, 5324, 141713, 87468, 108333, 124108, 183186, 211289, 178714, 219529, 91380, 208073]

def B1257 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1257 : coverage (radices P1257.kinds) P1257.rules W1257 ||| exceptions B1257 = Slice.ones (radices P1257.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_0: 3 marks, 2 runs, 941192 normalized boundary assignments -/
def P1258 : Stencil := ⟨[], [(3, 0), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(3, 0), (1, 3), (3, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(4, 1), (5, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1258 : List ℕ := [207257, 14882, 52331, 141109, 72350, 176962, 26124, 103660, 68262, 181106, 11473, 154665, 85091, 189170, 132877, 47642, 91700, 219521, 35923, 137870, 17250, 211289, 124100, 71540, 80670, 10641, 120236, 5964, 142569, 100421, 53419, 176642, 216139, 190978, 209177, 42773, 66211, 60122, 117664, 5324, 22673, 108325, 157301, 11537, 207753, 215944, 182594, 201928, 103108, 34901, 120492, 80414, 32859, 85347, 87988, 182608, 13090, 51802, 103104, 103136, 19362, 49498]

def B1258 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1258 : coverage (radices P1258.kinds) P1258.rules W1258 ||| exceptions B1258 = Slice.ones (radices P1258.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_0: 3 marks, 2 runs, 941192 normalized boundary assignments -/
def P1259 : Stencil := ⟨[], [(3, 0), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(3, 0), (1, 3), (4, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(4, 1), (5, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1259 : List ℕ := [23569, 176962, 141109, 68262, 103660, 207257, 52331, 124100, 181106, 132877, 219521, 72350, 26132, 35923, 5964, 80414, 85091, 211289, 10641, 120236, 5324, 189170, 17250, 137870, 91956, 52122, 56363, 138126, 11473, 157237, 19362, 120108, 100101, 189298, 85219, 170646, 154729, 42773, 47642, 199747, 56555, 178690, 207233, 78110, 87476, 170320, 85019, 10321, 11297, 80798]

def B1259 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1259 : coverage (radices P1259.kinds) P1259.rules W1259 ||| exceptions B1259 = Slice.ones (radices P1259.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_0: 3 marks, 2 runs, 941192 normalized boundary assignments -/
def P1260 : Stencil := ⟨[], [(3, 0), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(3, 0), (5, 1), (3, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(4, 1), (5, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1260 : List ℕ := [207257, 52331, 132877, 23569, 124100, 72350, 176962, 27146, 85091, 141109, 120236, 47642, 137870, 91700, 103660, 154665, 42773, 181106, 219521, 208081, 183202, 35923, 72334, 210969, 19042, 104268, 58098, 188978, 11537, 5772, 68262, 157301, 80670, 119852, 170638, 146793, 108309, 132885, 35939, 56491, 199779, 211289, 15649, 52122, 10641, 85347, 14882, 208105, 19018, 133918, 27170, 11473, 219537]

def B1260 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1260 : coverage (radices P1260.kinds) P1260.rules W1260 ||| exceptions B1260 = Slice.ones (radices P1260.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_0: 3 marks, 2 runs, 941192 normalized boundary assignments -/
def P1261 : Stencil := ⟨[], [(3, 0), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(3, 0), (5, 1), (4, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(4, 1), (5, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1261 : List ℕ := [219521, 72350, 181106, 35923, 15393, 124100, 132877, 207257, 52331, 23569, 176962, 141109, 91700, 103660, 85091, 5964, 120236, 42837, 58098, 68262, 47642, 19362, 11473, 154665, 52122, 170638, 142569, 42773, 71540, 27146, 211289, 80414, 189298, 56363, 207249, 103628, 145753, 56427, 132885, 19338, 189170, 137870, 141697, 219217, 85219, 103812, 12962, 120108, 206929]

def B1261 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1261 : coverage (radices P1261.kinds) P1261.rules W1261 ||| exceptions B1261 = Slice.ones (radices P1261.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_0: 3 marks, 2 runs, 941192 normalized boundary assignments -/
def P1262 : Stencil := ⟨[], [(3, 0), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(3, 0), (3, 2), (4, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(4, 1), (5, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1262 : List ℕ := [23569, 176962, 141109, 103660, 68262, 52331, 207257, 27146, 35923, 132877, 189170, 19362, 11473, 5964, 120236, 211033, 72350, 181106, 146729, 124100, 42901, 91700, 219521, 47642, 85347, 137934, 17058, 154665, 5388, 91956, 157301, 189106, 211289, 19042, 80798, 42837, 146473, 5324, 189250, 47770, 119852, 176642, 56403, 52563, 11345, 22292, 80670, 142569, 12962, 206913, 42517, 10321, 52459, 5908, 11361]

def B1262 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1262 : coverage (radices P1262.kinds) P1262.rules W1262 ||| exceptions B1262 = Slice.ones (radices P1262.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_0: 2 marks, 2 runs, 67228 normalized boundary assignments -/
def P1263 : Stencil := ⟨[], [(3, 0), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(0, 4), (4, 1)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(5, 1), (3, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1263 : List ℕ := [142753, 213619, 71380, 52042, 108829, 169134, 10497, 89491, 59085, 146278, 157765, 123397, 53891, 79110, 124957, 177198, 139697, 69852, 217603]

def B1263 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1263 : coverage (radices P1263.kinds) P1263.rules W1263 ||| exceptions B1263 = Slice.ones (radices P1263.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_0: 3 marks, 2 runs, 941192 normalized boundary assignments -/
def P1264 : Stencil := ⟨[], [(3, 0), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(3, 0), (5, 0), (4, 1)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(5, 1), (3, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1264 : List ℕ := [25154, 71380, 146278, 52042, 142753, 14593, 59085, 89491, 169132, 213618, 108825, 21636, 212009, 120372, 191002, 132685, 166566, 35987, 206581, 183723, 105310, 15649, 76057, 154001, 27210, 100117, 217139, 144750, 25676, 188930, 170654, 68390, 45922, 42741, 39774, 125466, 91340, 144745, 199779, 107296, 181170, 122908, 201960, 34445, 223754, 87988, 59613, 71894, 183178, 217651, 120340, 104308, 41701, 113697]

def B1264 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1264 : coverage (radices P1264.kinds) P1264.rules W1264 ||| exceptions B1264 = Slice.ones (radices P1264.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_0: 3 marks, 2 runs, 941192 normalized boundary assignments -/
def P1265 : Stencil := ⟨[], [(3, 0), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(3, 0), (4, 1), (4, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(5, 1), (3, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1265 : List ℕ := [14593, 71380, 146278, 89491, 59085, 25154, 142753, 52042, 21636, 141721, 120372, 216171, 169128, 168110, 180914, 10521, 122908, 68883, 105304, 132685, 178722, 50034, 212009, 25676, 68390, 219201, 35987, 13090, 170654, 87988, 124428, 91372, 220177, 19082, 71412, 146793, 124164, 166566, 42741, 45890, 120068, 125468, 219137, 22673, 123908, 199779, 22801, 70892, 104276, 132981, 154009, 207577, 22657]

def B1265 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1265 : coverage (radices P1265.kinds) P1265.rules W1265 ||| exceptions B1265 = Slice.ones (radices P1265.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_0: 3 marks, 2 runs, 941192 normalized boundary assignments -/
def P1266 : Stencil := ⟨[], [(3, 0), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(3, 0), (4, 1), (5, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(5, 1), (3, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1266 : List ℕ := [142753, 25154, 52042, 71380, 146278, 89491, 59085, 14593, 21636, 212009, 181170, 108341, 207065, 122908, 169128, 34445, 125468, 168110, 68883, 213616, 217137, 133734, 13090, 176642, 68390, 104792, 106781, 70892, 27210, 132685, 181672, 35987, 219137, 22164, 216171, 123908, 170134, 146793, 87988, 56339, 124428, 60122, 214091, 50034, 205552, 22673, 176898, 15713, 166558, 154009, 45938, 109344, 211985, 206017, 155025]

def B1266 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1266 : coverage (radices P1266.kinds) P1266.rules W1266 ||| exceptions B1266 = Slice.ones (radices P1266.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_0: 2 marks, 2 runs, 67228 normalized boundary assignments -/
def P1267 : Stencil := ⟨[], [(3, 0), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(3, 0), (4, 1)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(5, 1), (4, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1267 : List ℕ := [14401, 89299, 134054, 51850, 146342, 191386, 103724, 22609, 60042, 176770, 99853, 49906, 68819, 12962, 216171, 157517, 5908, 87828, 80806, 166414, 25218, 180914, 120372, 104792, 70388, 211465, 51866, 201456, 218305]

def B1267 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1267 : coverage (radices P1267.kinds) P1267.rules W1267 ||| exceptions B1267 = Slice.ones (radices P1267.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_0: 3 marks, 2 runs, 941192 normalized boundary assignments -/
def P1268 : Stencil := ⟨[], [(3, 0), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(3, 0), (5, 0), (4, 1)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(5, 1), (4, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1268 : List ℕ := [99853, 91524, 146342, 120692, 71444, 60042, 12930, 153937, 216171, 134054, 199699, 59213, 39582, 212193, 191386, 100117, 22593, 141173, 45794, 89299, 19082, 166438, 25860, 206937, 120660, 180914, 91532, 146537, 166414, 212201, 75573, 183178, 5420, 170654, 178722, 11361, 124164, 219217, 21764, 132941, 124172, 68835, 103724, 219225, 45890, 142433, 198165, 182810, 189058, 45810, 87828, 218676, 104990, 38124, 12962, 218636]

def B1268 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1268 : coverage (radices P1268.kinds) P1268.rules W1268 ||| exceptions B1268 = Slice.ones (radices P1268.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_0: 3 marks, 2 runs, 941192 normalized boundary assignments -/
def P1269 : Stencil := ⟨[], [(3, 0), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(3, 0), (1, 3), (4, 1)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(5, 1), (4, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1269 : List ℕ := [14401, 89299, 134054, 51850, 212201, 120692, 12962, 59213, 25218, 71444, 191386, 99853, 22609, 146342, 206937, 166414, 146529, 91532, 180914, 85227, 21764, 124164, 176770, 199699, 42869, 166438, 219201, 103724, 138142, 87828, 25868, 142433, 68819, 34637, 205552, 41117, 71084, 153937, 104792, 60042, 213107, 181672, 99861, 125980, 45794, 208097, 176298, 204913, 199715, 183178, 68494, 104276, 102684, 166558, 53939, 214576, 13609, 153945, 45810, 116584, 49322, 107784, 23633]

def B1269 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1269 : coverage (radices P1269.kinds) P1269.rules W1269 ||| exceptions B1269 = Slice.ones (radices P1269.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_0: 3 marks, 2 runs, 941192 normalized boundary assignments -/
def P1270 : Stencil := ⟨[], [(3, 0), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(3, 0), (4, 1), (3, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(5, 1), (4, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1270 : List ℕ := [14401, 89299, 166438, 51850, 191386, 142433, 91532, 153921, 212201, 87828, 199699, 70892, 12962, 22593, 124428, 50034, 108341, 99861, 212193, 153937, 207065, 191370, 25860, 59213, 100109, 170654, 71444, 120372, 60058, 189314, 45922, 206937, 85291, 166414, 166566, 120340, 135278, 181672, 191002, 45794, 199779, 45890, 120692, 138142, 103788, 42677, 21764, 199715, 85203, 5228, 211137, 178850, 34453, 42829, 27234, 202816, 8369]

def B1270 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1270 : coverage (radices P1270.kinds) P1270.rules W1270 ||| exceptions B1270 = Slice.ones (radices P1270.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_0: 3 marks, 2 runs, 941192 normalized boundary assignments -/
def P1271 : Stencil := ⟨[], [(3, 0), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(3, 0), (4, 1), (5, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(5, 1), (4, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1271 : List ℕ := [14401, 51850, 89299, 166438, 191386, 146342, 120692, 60042, 71444, 99853, 25860, 52459, 12962, 199699, 134054, 191370, 153937, 206937, 170654, 153921, 212193, 22609, 108341, 59213, 212009, 87860, 104276, 142433, 45794, 21764, 50034, 138142, 219201, 91532, 166414, 120340, 68819, 146537, 103852, 166566, 183178, 205552, 12930, 8369, 141657, 191002, 100117, 70892, 124428, 108301, 45746, 80806, 35875, 142377, 169488]

def B1271 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1271 : coverage (radices P1271.kinds) P1271.rules W1271 ||| exceptions B1271 = Slice.ones (radices P1271.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_0: 3 marks, 2 runs, 941192 normalized boundary assignments -/
def P1272 : Stencil := ⟨[], [(3, 0), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(3, 0), (1, 3), (4, 1)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(5, 1), (5, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1272 : List ℕ := [207257, 14882, 124100, 141109, 68262, 176962, 35923, 22036, 124108, 72350, 132877, 52331, 219569, 177002, 181106, 21892, 58893, 89107, 103660, 52106, 145958, 124124, 154001, 27146, 34573, 199763, 208097, 176994, 219521, 91340, 45922, 133798, 120372, 212009, 104276, 15393, 219537, 68691, 25282, 27162, 177010, 182120, 182122, 145729, 71508, 191010, 142561, 211969, 103256, 103260]

def B1272 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1272 : coverage (radices P1272.kinds) P1272.rules W1272 ||| exceptions B1272 = Slice.ones (radices P1272.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_0: 3 marks, 2 runs, 941192 normalized boundary assignments -/
def P1273 : Stencil := ⟨[], [(3, 0), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(3, 0), (4, 1), (3, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(5, 1), (5, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1273 : List ℕ := [207257, 14882, 124100, 132877, 35923, 72350, 26124, 176962, 68262, 141109, 23569, 52106, 103660, 52331, 142561, 181106, 212001, 71508, 21892, 100109, 166566, 120372, 25282, 199763, 190986, 146785, 59994, 146729, 219537, 87732, 120340, 13122, 60106, 166542, 199779, 100117, 25604, 11553, 146214, 189122, 14337, 87988, 177010, 216171, 34445, 120332, 142625, 80398, 154001, 208097]

def B1273 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1273 : coverage (radices P1273.kinds) P1273.rules W1273 ||| exceptions B1273 = Slice.ones (radices P1273.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_0: 3 marks, 2 runs, 941192 normalized boundary assignments -/
def P1274 : Stencil := ⟨[], [(3, 0), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(3, 0), (4, 1), (4, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(5, 1), (5, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1274 : List ℕ := [219521, 181106, 27146, 35923, 72350, 103660, 132877, 68262, 23569, 176962, 142561, 141109, 207257, 124100, 15393, 52106, 176994, 52331, 71508, 219537, 124108, 146465, 59914, 89107, 22593, 34573, 137894, 68691, 14657, 181672, 191002, 91340, 213107, 176426, 205552, 56339, 21124, 146537, 166542, 5908, 120372, 35939, 120340, 154001, 19082, 217779, 220177, 177454, 214443, 27162, 212001, 85075, 20657, 208105]

def B1274 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1274 : coverage (radices P1274.kinds) P1274.rules W1274 ||| exceptions B1274 = Slice.ones (radices P1274.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_0: 3 marks, 2 runs, 941192 normalized boundary assignments -/
def P1275 : Stencil := ⟨[], [(3, 0), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(3, 0), (1, 3), (4, 1)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(3, 2), (4, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1275 : List ℕ := [22801, 11425, 12898, 157581, 60250, 34517, 206937, 87796, 19210, 146857, 219201, 103724, 180914, 25740, 5716, 56659, 176642, 119812, 124164, 68518, 133966, 12962, 189314, 52459, 141173, 210945, 35987, 132685, 72606, 5780, 211137, 206873, 180786, 69027, 120132, 25868, 103468, 196619, 14609, 11553, 72414, 157517, 173232, 142761, 25186, 166454, 7252, 34645, 214088, 107040, 49514, 56531, 106533, 19018, 202776, 22156, 71412, 118056, 78070, 22673, 79606, 98349, 59757, 214219, 44189, 15625, 35675, 10849, 8481]

def B1275 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1275 : coverage (radices P1275.kinds) P1275.rules W1275 ||| exceptions B1275 = Slice.ones (radices P1275.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_0: 3 marks, 2 runs, 941192 normalized boundary assignments -/
def P1276 : Stencil := ⟨[], [(3, 0), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(3, 0), (4, 1), (5, 1)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(3, 2), (4, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1276 : List ℕ := [11425, 22801, 60250, 34517, 69027, 87796, 12898, 19210, 133966, 146857, 25740, 5716, 206937, 180914, 124164, 219201, 103724, 176770, 52587, 141237, 119812, 210945, 188930, 72414, 56467, 26380, 211137, 80806, 60058, 157517, 19018, 85291, 5780, 120132, 212193, 134030, 87860, 142761, 146537, 99861, 10521, 155025, 91332, 56659, 14609, 137822, 34645, 108341, 25186, 180786, 219161, 170128, 170134, 91524, 153937, 206873, 216299, 15649, 120068, 109320, 82227]

def B1276 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1276 : coverage (radices P1276.kinds) P1276.rules W1276 ||| exceptions B1276 = Slice.ones (radices P1276.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_0: 3 marks, 2 runs, 941192 normalized boundary assignments -/
def P1277 : Stencil := ⟨[], [(3, 0), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(3, 0), (1, 3), (4, 1)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(3, 2), (5, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1277 : List ℕ := [207257, 14882, 176962, 124100, 132877, 72350, 35923, 22036, 141045, 25612, 80742, 220545, 22673, 25676, 180850, 103596, 56723, 211201, 13090, 68771, 59994, 145705, 26316, 87988, 12834, 189122, 133902, 211265, 15649, 181106, 103660, 22545, 146729, 219521, 68262, 52587, 23953, 119940, 60122, 104300, 176642, 207065, 49770, 15202, 19274, 52331, 151985, 169680, 142729, 214408, 23697, 5844, 211977, 124612]

def B1277 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1277 : coverage (radices P1277.kinds) P1277.rules W1277 ||| exceptions B1277 = Slice.ones (radices P1277.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_0: 3 marks, 2 runs, 941192 normalized boundary assignments -/
def P1278 : Stencil := ⟨[], [(3, 0), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(3, 0), (4, 1), (5, 1)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(3, 2), (5, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1278 : List ℕ := [207257, 124100, 15393, 132877, 52331, 176962, 68262, 22036, 219521, 72542, 141045, 35923, 27146, 103596, 180850, 141593, 56723, 15138, 87988, 183114, 211201, 60122, 87172, 26188, 146793, 103660, 188930, 22673, 170846, 208289, 87732, 119812, 210945, 146729, 104148, 70828, 103788, 59994, 207065, 108277, 72350, 145681, 85419, 211265, 22028, 25676, 179042, 22545, 58965, 181170, 109320, 8433, 140489]

def B1278 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1278 : coverage (radices P1278.kinds) P1278.rules W1278 ||| exceptions B1278 = Slice.ones (radices P1278.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_0: 3 marks, 2 runs, 941192 normalized boundary assignments -/
def P1279 : Stencil := ⟨[], [(3, 0), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(3, 0), (1, 3), (4, 1)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(4, 2), (5, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1279 : List ℕ := [23569, 103660, 176962, 68262, 219521, 52331, 157453, 181106, 35923, 72350, 124100, 15393, 25996, 87924, 132877, 60314, 22865, 219457, 207257, 13026, 176770, 27146, 141109, 146665, 124292, 80550, 5908, 34325, 132621, 68134, 22609, 176834, 56531, 104300, 133774, 211009, 13154, 219209, 189058, 22292, 170384, 170390, 11361, 45930, 219201, 211329, 208065, 49322, 117096, 116800, 13513, 171008]

def B1279 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1279 : coverage (radices P1279.kinds) P1279.rules W1279 ||| exceptions B1279 = Slice.ones (radices P1279.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_0: 3 marks, 2 runs, 941192 normalized boundary assignments -/
def P1280 : Stencil := ⟨[], [(3, 0), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(3, 0), (4, 1), (5, 1)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(4, 2), (5, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1280 : List ℕ := [219521, 181106, 27146, 35923, 72350, 141109, 124100, 176962, 23569, 68262, 146665, 103660, 52331, 132877, 15393, 60314, 80550, 207257, 87924, 56403, 157453, 22865, 15585, 27530, 219457, 68643, 124332, 132621, 176834, 35859, 82227, 202840, 5908, 208097, 212009, 60058, 19338, 120068, 157517, 15457, 141401, 82675, 183178, 124164, 21772, 27274, 206913, 103956, 103852, 189250, 13042, 91524, 210185, 22873, 172672]

def B1280 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1280 : coverage (radices P1280.kinds) P1280.rules W1280 ||| exceptions B1280 = Slice.ones (radices P1280.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_0: 1 marks, 3 runs, 235298 normalized boundary assignments -/
def P1281 : Stencil := ⟨[], [(3, 0), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(1, 3)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(3, 0), (5, 0), (4, 1)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1281 : List ℕ := [44241, 137036, 84898, 198723, 115555, 174485, 47449, 90868, 153004, 211482, 53417, 99589, 190004, 113710, 201934, 10001, 223757, 199750, 185009, 6796, 185875, 58602, 19554, 678, 100099, 88476, 223772, 215131, 2701, 186756, 91378, 51539, 142261, 113697, 113190]

def B1281 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1281 : coverage (radices P1281.kinds) P1281.rules W1281 ||| exceptions B1281 = Slice.ones (radices P1281.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_0: 2 marks, 3 runs, 3294172 normalized boundary assignments -/
def P1282 : Stencil := ⟨[], [(3, 0), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(1, 3), (5, 1)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(3, 0), (5, 0), (4, 1)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1282 : List ℕ := [44241, 137036, 84898, 201934, 90866, 115555, 174485, 47449, 153004, 198723, 53417, 190004, 78106, 99589, 19554, 211486, 10001, 155764, 164486, 121899, 6796, 185009, 223773, 113702, 199750, 185875, 111425, 91354, 110890, 221276, 53929, 150410, 51059, 26708, 77025, 2725, 173493, 137580, 223754, 38740, 13578, 185729, 113710, 218635, 168630, 111918, 142237, 678, 185907, 223300, 83370, 148339, 100099, 198739, 14089, 191029, 76189, 203990, 675, 112962, 117075, 3158, 87428, 113697, 53419, 107821, 41689, 152969, 213099, 178714, 185876, 198747, 186755, 166533, 47442, 208073, 16458, 133206, 91380, 157764, 90818]

def B1282 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1282 : coverage (radices P1282.kinds) P1282.rules W1282 ||| exceptions B1282 = Slice.ones (radices P1282.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_0: 2 marks, 3 runs, 3294172 normalized boundary assignments -/
def P1283 : Stencil := ⟨[], [(3, 0), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(1, 3), (3, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(3, 0), (5, 0), (4, 1)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1283 : List ℕ := [44241, 137036, 84898, 90866, 201934, 153004, 99589, 174485, 47449, 115555, 198723, 53417, 78106, 190004, 6796, 164486, 223773, 19554, 10001, 155764, 113710, 185907, 185009, 113697, 111914, 222402, 223324, 186756, 70374, 142221, 111425, 51539, 223754, 38740, 77025, 148874, 218635, 179222, 111918, 203998, 91378, 121899, 41689, 166533, 209926, 100099, 53929, 168630, 110890, 184497, 175029, 76189, 199758, 13578, 2133, 154508, 221276, 58605, 100131, 22676, 98605, 211486, 140681, 76701, 190469, 90868, 2725, 148338, 107821, 121891, 83, 3174, 157772, 211482, 93410, 37020, 41681, 186932, 157261, 143729, 210945, 187393, 3158, 119297, 223770]

def B1283 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1283 : coverage (radices P1283.kinds) P1283.rules W1283 ||| exceptions B1283 = Slice.ones (radices P1283.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_0: 2 marks, 3 runs, 3294172 normalized boundary assignments -/
def P1284 : Stencil := ⟨[], [(3, 0), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(1, 3), (4, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(3, 0), (5, 0), (4, 1)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1284 : List ℕ := [44241, 137036, 90866, 115555, 201934, 153004, 78106, 19554, 47449, 174485, 198723, 53417, 99589, 190004, 10001, 211486, 84898, 6796, 164486, 155764, 121899, 223773, 185907, 111425, 113710, 185009, 223324, 111914, 223754, 3174, 107821, 166533, 18514, 111878, 113186, 140685, 184963, 121897, 152969, 70374, 34643, 215131, 14089, 41681, 222402, 222732, 223301, 185876, 150410, 186771, 140713, 39260, 90852, 100099, 214539, 187409, 168630, 49323, 37036, 173445, 90418, 196699, 139381, 50410, 27730, 89012, 72934, 117059, 675, 4774, 222413, 190005, 201414, 86769, 2123, 41693, 35157, 86324, 125477, 134254, 109089, 134219, 141169, 120364]

def B1284 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1284 : coverage (radices P1284.kinds) P1284.rules W1284 ||| exceptions B1284 = Slice.ones (radices P1284.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_0: 2 marks, 3 runs, 3294172 normalized boundary assignments -/
def P1285 : Stencil := ⟨[], [(3, 0), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(1, 3), (5, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(3, 0), (5, 0), (4, 1)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1285 : List ℕ := [44241, 137036, 115555, 90866, 201934, 84898, 174485, 47449, 153004, 198723, 6796, 78106, 164486, 155764, 121897, 10001, 185907, 19554, 99589, 223773, 53417, 113710, 211482, 190004, 223324, 185009, 111914, 72934, 154028, 45913, 91378, 223757, 185875, 157772, 2131, 66854, 166533, 111430, 1293, 51027, 113697, 53929, 120363, 136052, 101029, 222402, 47450, 174997, 41681, 173493, 150634, 208089, 74033, 113186, 111878, 100099, 678, 117099, 144241, 93402, 37020, 183218, 199750, 104300, 39252, 190533, 1294, 19555, 223325, 42217, 185860, 221892, 211998, 76185, 166998, 147530, 113154, 218635, 184499, 92724, 131181, 131765, 58090, 210434]

def B1285 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1285 : coverage (radices P1285.kinds) P1285.rules W1285 ||| exceptions B1285 = Slice.ones (radices P1285.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_0: 1 marks, 3 runs, 235298 normalized boundary assignments -/
def P1286 : Stencil := ⟨[], [(3, 0), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(0, 4)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(3, 0), (1, 3), (4, 1)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1286 : List ℕ := [121388, 84387, 4748, 191538, 42197, 210457, 47450, 99589, 10001, 19554, 153001, 198723, 6794, 90868, 98565, 150641, 13578, 76196, 205529, 21137, 104300, 26708, 178690, 181682, 6796, 53419, 148302, 72926, 3153, 191026, 163974, 93428, 2148, 168598, 125477, 148873, 186774, 178706, 218649, 113700, 112165]

def B1286 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1286 : coverage (radices P1286.kinds) P1286.rules W1286 ||| exceptions B1286 = Slice.ones (radices P1286.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_0: 1 marks, 3 runs, 235298 normalized boundary assignments -/
def P1287 : Stencil := ⟨[], [(3, 0), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(5, 0)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(3, 0), (1, 3), (4, 1)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1287 : List ℕ := [210457, 18530, 191538, 42197, 121388, 4748, 198723, 153001, 164486, 10001, 211482, 90868, 6796, 99589, 72934, 141749, 144201, 181650, 124420, 220161, 70878, 84387, 51051, 142261, 163974, 21129, 208089, 53915, 124452, 12578, 20625, 50026, 178706, 58578, 113706, 32923, 79142, 215131, 211977, 108333, 120356]

def B1287 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1287 : coverage (radices P1287.kinds) P1287.rules W1287 ||| exceptions B1287 = Slice.ones (radices P1287.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_0: 1 marks, 3 runs, 235298 normalized boundary assignments -/
def P1288 : Stencil := ⟨[], [(3, 0), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(4, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(3, 0), (1, 3), (4, 1)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1288 : List ℕ := [9489, 136014, 191538, 210457, 84387, 121388, 99589, 47450, 19554, 90868, 196675, 198723, 104300, 6796, 21137, 153001, 42197, 18530, 208089, 178690, 124420, 183218, 13578, 26708, 220161, 205529, 67363, 4748, 98565, 178706, 50026, 88484, 9993, 52458, 142261, 10001, 152969, 145777]

def B1288 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1288 : coverage (radices P1288.kinds) P1288.rules W1288 ||| exceptions B1288 = Slice.ones (radices P1288.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

end Seven.GateG1
