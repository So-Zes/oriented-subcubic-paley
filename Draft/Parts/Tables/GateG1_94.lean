module

public import Draft.Parts.Kernel.RowSplit

@[expose] public section

/-!
# Gate tables of the single clusters, part 94

For each stencil `P i` the words `W i` (colourings of the core, three bits per vertex) cover every normalized
boundary assignment except the indices `B i` (`T i`); `S i` gives a directed request for every sign pattern of the
ports that allows an exceptional index (`plan i`).  Large tables are checked in slices of their leading digits
(`N i_t…`, see `Parts.Kernel.RowSplit`).
-/
namespace Seven.GateG1
open Seven.GateMirror
local notation "ℕ" => Nat
set_option Elab.async false
/-- K33_1: 0 marks, 4 runs, 823543 normalized boundary assignments -/
def P2101 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([] : List (ℕ × ℕ)) then .mark else if e ∈ ([(0, 3), (0, 4), (1, 3), (4, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W2101 : List ℕ := [17676, 55637, 8865, 189826, 202841, 209603, 156494, 43674, 2148, 166934, 80291, 83764, 46314, 152433, 165264, 138350, 198155, 54485, 93084, 100704, 10338, 150445, 121156, 7249, 77046, 17674, 105004, 210433, 38747, 172720, 187442, 14113, 158605, 649, 34005, 116012, 48362, 75548, 87859, 91550, 39578, 100901, 157774, 116588, 138345, 79142, 1298, 202840, 223297, 76188, 148297, 25226, 111428, 10916, 37587, 203992]

def B2101 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T2101 : coverage (radices P2101.kinds) P2101.rules W2101 ||| exceptions B2101 = Slice.ones (radices P2101.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 0 marks, 4 runs, 823543 normalized boundary assignments -/
def P2102 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([] : List (ℕ × ℕ)) then .mark else if e ∈ ([(0, 3), (0, 4), (1, 3), (5, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W2102 : List ℕ := [176966, 132365, 219523, 76196, 34899, 5329, 52330, 66214, 54677, 117676, 27146, 141105, 156366, 80227, 17228, 124101, 175346, 15393, 46635, 72348, 1298, 202585, 154165, 93214, 2148, 649, 140597, 107232, 170322, 86708, 150646, 59485, 214409, 26124, 121349, 15394, 39594, 170320, 79651, 116844, 207259, 165136, 223297, 22033, 154293, 104300, 70302, 137897, 5330, 191494, 35922, 173362, 148877, 150633, 58074, 103144, 141745, 206043]

def B2102 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T2102 : coverage (radices P2102.kinds) P2102.rules W2102 ||| exceptions B2102 = Slice.ones (radices P2102.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 0 marks, 4 runs, 823543 normalized boundary assignments -/
def P2103 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([] : List (ℕ × ℕ)) then .mark else if e ∈ ([(0, 3), (0, 4), (4, 1), (5, 1)] : List (ℕ × ℕ)) then .run else .direct⟩

def W2103 : List ℕ := [90870, 47451, 153005, 201929, 99584, 115556, 174482, 21121, 144230, 26692, 51019, 181672, 88467, 1282, 38093, 205553, 104796, 136033, 58570, 84372, 174480, 179242, 198723, 13569, 125469, 201928, 164480, 44242, 148321, 185014, 142245, 185770, 72918, 21124, 14089, 221936, 10001, 84380, 19554, 38122, 99597, 223323, 221937, 6796, 174488, 210481, 140685, 164486]

def B2103 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T2103 : coverage (radices P2103.kinds) P2103.rules W2103 ||| exceptions B2103 = Slice.ones (radices P2103.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 0 marks, 4 runs, 823543 normalized boundary assignments -/
def P2104 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([] : List (ℕ × ℕ)) then .mark else if e ∈ ([(0, 3), (0, 4), (4, 1), (3, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W2104 : List ℕ := [54445, 80155, 156278, 117604, 175506, 202441, 99589, 164486, 155049, 91892, 47962, 198720, 16996, 5257, 42707, 85414, 154509, 10513, 209411, 201928, 120836, 11042, 39773, 189442, 209409, 38739, 19554, 77030, 6796, 164992, 215128, 78630, 67379, 75508, 117605, 182658, 91891, 103236, 209921, 1609, 119852, 174480, 51546, 198747, 74486, 222729, 8993, 60626, 39578, 184886, 2132, 111360]

def B2104 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T2104 : coverage (radices P2104.kinds) P2104.rules W2104 ||| exceptions B2104 = Slice.ones (radices P2104.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 0 marks, 4 runs, 823543 normalized boundary assignments -/
def P2105 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([] : List (ℕ × ℕ)) then .mark else if e ∈ ([(0, 3), (0, 4), (4, 1), (5, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W2105 : List ℕ := [47451, 153005, 90870, 164480, 201929, 115556, 44242, 132365, 219523, 176966, 141105, 34899, 124101, 84900, 27146, 170320, 66214, 107757, 144681, 10642, 103660, 86708, 214408, 17249, 59482, 99584, 168822, 27148, 173442, 4769, 23569, 51291, 210443, 47642, 5964, 215107, 174480, 191574, 156406, 91700, 103264, 187410, 46611, 181634, 198723, 217729, 107780, 121509, 70372, 34898, 51283, 43421, 170306, 103040, 197248]

def B2105 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T2105 : coverage (radices P2105.kinds) P2105.rules W2105 ||| exceptions B2105 = Slice.ones (radices P2105.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 0 marks, 4 runs, 823543 normalized boundary assignments -/
def P2106 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([] : List (ℕ × ℕ)) then .mark else if e ∈ ([(0, 3), (0, 4), (5, 1), (3, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W2106 : List ℕ := [33933, 67859, 131686, 105308, 183722, 205553, 21634, 210947, 88468, 188934, 108829, 144225, 58570, 181672, 17996, 142758, 119813, 21121, 71379, 26692, 11042, 169130, 202449, 218675, 142753, 41714, 125469, 13570, 213617, 76060, 39259, 89494, 83372, 179246, 99104, 52042, 112900, 116596, 166032, 14593, 39250, 83340, 38125, 222923, 21636, 2324, 3169, 116077, 197216, 45891, 198217, 153989, 1098, 34443, 1610]

def B2106 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T2106 : coverage (radices P2106.kinds) P2106.rules W2106 ||| exceptions B2106 = Slice.ones (radices P2106.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 0 marks, 4 runs, 823543 normalized boundary assignments -/
def P2107 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([] : List (ℕ × ℕ)) then .mark else if e ∈ ([(0, 3), (0, 4), (5, 1), (4, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W2107 : List ℕ := [209603, 104796, 172722, 157070, 88467, 116012, 144225, 6225, 58573, 166934, 21121, 17674, 46314, 142245, 26692, 205552, 55637, 189826, 202843, 8865, 131942, 121156, 100901, 67347, 181672, 43674, 72918, 218673, 13570, 92572, 45795, 83764, 138345, 198736, 58570, 174490, 189062, 171054, 88468, 51019, 209601, 164512, 199179, 103720, 12929, 115572, 6236, 137561, 105516, 109084, 54133, 176806, 90822, 217792, 116232, 116013]

def B2107 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T2107 : coverage (radices P2107.kinds) P2107.rules W2107 ||| exceptions B2107 = Slice.ones (radices P2107.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 0 marks, 4 runs, 823543 normalized boundary assignments -/
def P2108 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([] : List (ℕ × ℕ)) then .mark else if e ∈ ([(0, 3), (0, 4), (3, 2), (4, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W2108 : List ℕ := [121157, 17676, 43674, 209603, 7249, 189830, 165904, 152433, 46314, 92572, 38061, 148086, 76059, 98848, 87796, 119813, 209473, 158605, 17546, 202840, 112900, 60250, 8865, 83700, 8994, 83763, 189570, 81126, 2324, 55123, 150953, 198345, 176642, 77222, 210947, 189062, 132493, 109412, 197640, 148557, 138665, 138606, 121156, 120133, 19210, 123396, 209411, 121093, 222921, 219137, 133709, 197641, 170384, 223427, 221760, 34643, 11554, 111424, 111104, 177282, 186370, 172726]

def B2108 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T2108 : coverage (radices P2108.kinds) P2108.rules W2108 ||| exceptions B2108 = Slice.ones (radices P2108.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 0 marks, 4 runs, 823543 normalized boundary assignments -/
def P2109 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([] : List (ℕ × ℕ)) then .mark else if e ∈ ([(0, 3), (0, 4), (3, 2), (5, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W2109 : List ℕ := [176966, 219523, 124101, 132365, 52330, 66214, 76060, 19276, 5841, 34899, 38058, 148081, 11682, 211267, 119941, 189126, 15393, 211203, 218497, 188998, 22036, 178498, 150958, 39773, 123588, 166160, 214408, 75507, 27146, 83828, 138473, 98912, 72348, 43930, 189446, 136361, 11490, 120837, 77222, 141105, 82548, 150349, 121220, 188930, 38611, 103656, 203609, 26185, 209411, 23698, 27148, 157390, 22033, 112960, 197768, 189634, 152245, 111941]

def B2109 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T2109 : coverage (radices P2109.kinds) P2109.rules W2109 ||| exceptions B2109 = Slice.ones (radices P2109.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 0 marks, 4 runs, 823543 normalized boundary assignments -/
def P2110 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([] : List (ℕ × ℕ)) then .mark else if e ∈ ([(0, 3), (0, 4), (4, 2), (5, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W2110 : List ℕ := [209603, 17676, 43674, 121157, 138345, 66214, 189830, 34899, 219523, 176962, 124101, 132365, 76444, 27146, 38995, 15393, 107232, 189254, 83764, 214408, 152433, 6228, 74406, 149257, 111300, 198153, 17674, 92572, 100901, 185152, 187410, 207259, 165968, 148749, 176966, 103656, 223617, 22036, 6225, 55701, 8865, 190530, 111424, 170322, 156941, 119428, 78566, 39251, 15394, 36053, 55379, 141110]

def B2110 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T2110 : coverage (radices P2110.kinds) P2110.rules W2110 ||| exceptions B2110 = Slice.ones (radices P2110.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 0 marks, 4 runs, 823543 normalized boundary assignments -/
def P2111 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([] : List (ℕ × ℕ)) then .mark else if e ∈ ([(0, 3), (5, 0), (1, 3), (4, 1)] : List (ℕ × ℕ)) then .run else .direct⟩

def W2111 : List ℕ := [201422, 117091, 173461, 93426, 46937, 154540, 198723, 164486, 84898, 137036, 44241, 99589, 211998, 53929, 79130, 191029, 157812, 120363, 18528, 4744, 9488, 222402, 111425, 186756, 113194, 187441, 148874, 222748, 74465, 39252, 70366, 201928, 134262, 2725, 211974, 174480, 51563, 21140, 26706, 91380, 19552, 120323, 4748, 157773, 120364, 125474, 79642, 112161, 651, 179250, 39272, 178689, 185907]

def B2111 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T2111 : coverage (radices P2111.kinds) P2111.rules W2111 ||| exceptions B2111 = Slice.ones (radices P2111.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 0 marks, 4 runs, 823543 normalized boundary assignments -/
def P2112 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([] : List (ℕ × ℕ)) then .mark else if e ∈ ([(0, 3), (5, 0), (1, 3), (5, 1)] : List (ℕ × ℕ)) then .run else .direct⟩

def W2112 : List ℕ := [178730, 133221, 70868, 33419, 220209, 124444, 21121, 88467, 144230, 58573, 117099, 218675, 26692, 203998, 58058, 173493, 145761, 70870, 125469, 13570, 46953, 84914, 170664, 654, 154036, 222410, 108312, 137068, 175029, 44249, 111457, 2147, 211974, 91354, 113698, 45929, 201438, 120339, 19568, 152980, 179246, 185873, 223756, 1301, 116587, 185859, 4760, 93402, 223749, 185876, 136046, 42205, 120372, 187409, 112129]

def B2112 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T2112 : coverage (radices P2112.kinds) P2112.rules W2112 ||| exceptions B2112 = Slice.ones (radices P2112.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 0 marks, 4 runs, 823543 normalized boundary assignments -/
def P2113 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([] : List (ℕ × ℕ)) then .mark else if e ∈ ([(0, 3), (5, 0), (1, 3), (4, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W2113 : List ℕ := [209606, 121155, 189829, 93082, 17672, 6228, 55121, 174773, 46314, 8864, 152436, 199694, 68003, 81122, 158604, 116523, 34005, 187441, 100707, 71452, 203870, 41625, 45929, 222748, 166934, 142449, 185748, 6224, 80290, 136046, 190853, 210113, 53905, 17034, 119620, 198155, 116008, 48361, 201950, 221898, 138350, 113697, 111874, 100901, 190850, 81126, 165269, 119619, 79074, 108897, 174517, 120324, 1806, 113670]

def B2113 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T2113 : coverage (radices P2113.kinds) P2113.rules W2113 ||| exceptions B2113 = Slice.ones (radices P2113.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 0 marks, 4 runs, 823543 normalized boundary assignments -/
def P2114 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([] : List (ℕ × ℕ)) then .mark else if e ∈ ([(0, 3), (5, 0), (1, 3), (5, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W2114 : List ℕ := [132365, 34899, 66214, 176966, 103660, 219523, 42777, 27146, 83378, 154036, 100451, 165141, 197262, 48169, 93402, 137900, 124101, 15393, 113194, 175029, 5328, 156364, 170320, 222748, 54673, 17224, 52330, 203998, 144686, 80226, 67683, 141105, 116587, 59485, 26124, 107233, 183410, 89137, 88756, 213832, 1827, 76701, 145962, 17800, 206617, 178498, 59933, 111430, 108960, 51563, 223322, 35925, 132878, 169174, 133197, 68259, 34579]

def B2114 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T2114 : coverage (radices P2114.kinds) P2114.rules W2114 ||| exceptions B2114 = Slice.ones (radices P2114.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 0 marks, 4 runs, 823543 normalized boundary assignments -/
def P2115 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([] : List (ℕ × ℕ)) then .mark else if e ∈ ([(0, 3), (5, 0), (4, 1), (5, 1)] : List (ℕ × ℕ)) then .run else .direct⟩

def W2115 : List ℕ := [90866, 201934, 144225, 2115, 174485, 153004, 47449, 115555, 1285, 88468, 58570, 205553, 164486, 104796, 181674, 646, 58573, 84898, 117083, 218675, 137036, 44241, 173485, 99589, 144230, 88467, 26692, 18512, 198723, 19552, 21121, 205552, 113178, 157789, 13577, 79150, 53937, 198747, 222772, 179218, 4736, 218633, 76184, 148338, 187433, 4768, 125476, 136048, 190004, 38124, 112145]

def B2115 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T2115 : coverage (radices P2115.kinds) P2115.rules W2115 ||| exceptions B2115 = Slice.ones (radices P2115.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 0 marks, 4 runs, 823543 normalized boundary assignments -/
def P2116 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([] : List (ℕ × ℕ)) then .mark else if e ∈ ([(0, 3), (5, 0), (4, 1), (3, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W2116 : List ℕ := [100611, 164997, 138060, 16992, 80154, 42705, 156276, 201934, 155049, 85410, 47962, 174485, 209414, 91892, 54441, 5256, 51547, 197190, 10512, 185875, 107821, 190469, 153004, 113697, 90866, 198723, 136054, 177158, 156749, 84898, 158285, 119812, 38740, 678, 119851, 18514, 210969, 77217, 171158, 99589, 117056, 223756, 44241, 60125, 217601, 103264, 13578, 88988, 114022, 175504, 117602, 215104, 1611, 86947]

def B2116 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T2116 : coverage (radices P2116.kinds) P2116.rules W2116 ||| exceptions B2116 = Slice.ones (radices P2116.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 0 marks, 4 runs, 823543 normalized boundary assignments -/
def P2117 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([] : List (ℕ × ℕ)) then .mark else if e ∈ ([(0, 3), (5, 0), (4, 1), (5, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W2117 : List ℕ := [201934, 34899, 84898, 153004, 176966, 99589, 44241, 90866, 219523, 132365, 47449, 115555, 26124, 174485, 107232, 137036, 70326, 185009, 15393, 198723, 124141, 66214, 52330, 207256, 144686, 19554, 165125, 80410, 10640, 190533, 156404, 5320, 197254, 182608, 59482, 98947, 121380, 206217, 51291, 5960, 88475, 123588, 178514, 72348, 27666, 210190, 68259, 60501, 181634, 211290, 144246, 59485, 176961, 107200, 201542, 119425]

def B2117 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T2117 : coverage (radices P2117.kinds) P2117.rules W2117 ||| exceptions B2117 = Slice.ones (radices P2117.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 0 marks, 4 runs, 823543 normalized boundary assignments -/
def P2118 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([] : List (ℕ × ℕ)) then .mark else if e ∈ ([(0, 3), (5, 0), (5, 1), (3, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W2118 : List ℕ := [33933, 67859, 131686, 105308, 206577, 181674, 21121, 14594, 71380, 213619, 142753, 179246, 108829, 52042, 21636, 142245, 72918, 51019, 169128, 209414, 120835, 157788, 79106, 41713, 150954, 45921, 17008, 137556, 222218, 175005, 218676, 166565, 10520, 111913, 83338, 75569, 111878, 176642, 203990, 156228, 25666, 11553, 112898, 1811, 38056, 171182, 74464, 223300, 111462, 219139, 120371, 170128, 43741, 2635, 76573, 100107, 2661]

def B2118 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T2118 : coverage (radices P2118.kinds) P2118.rules W2118 ||| exceptions B2118 = Slice.ones (radices P2118.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 0 marks, 4 runs, 823543 normalized boundary assignments -/
def P2119 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([] : List (ℕ × ℕ)) then .mark else if e ∈ ([(0, 3), (5, 0), (5, 1), (4, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W2119 : List ℕ := [209606, 189829, 121155, 83210, 137300, 41633, 104796, 181674, 205553, 17672, 144230, 88467, 58570, 158108, 6224, 54129, 79082, 8864, 125469, 21121, 166934, 51019, 137308, 13570, 172720, 218676, 142245, 45761, 116008, 198155, 91522, 72918, 157764, 202840, 99597, 22292, 70892, 166413, 141721, 174757, 212073, 49842, 33446, 157069, 171052, 82675, 53889, 17674, 99851, 190877, 120627, 45766, 124165, 12929]

def B2119 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T2119 : coverage (radices P2119.kinds) P2119.rules W2119 ||| exceptions B2119 = Slice.ones (radices P2119.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 0 marks, 4 runs, 823543 normalized boundary assignments -/
def P2120 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([] : List (ℕ × ℕ)) then .mark else if e ∈ ([(0, 3), (5, 0), (3, 2), (4, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W2120 : List ℕ := [209606, 121155, 189829, 17674, 6228, 8864, 46313, 92570, 43677, 152433, 166934, 81122, 158604, 83763, 217665, 100901, 153460, 209414, 71964, 50346, 139889, 189573, 112897, 113506, 138350, 222924, 55121, 121091, 34515, 17480, 189442, 60253, 170128, 146862, 138348, 69030, 214731, 43673, 120835, 83762, 98851, 209473, 138670, 185476, 2131, 38612, 146857, 43869, 119300, 178177, 219139, 180914, 111425, 222210, 52458, 176774, 185475, 186755]

def B2120 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T2120 : coverage (radices P2120.kinds) P2120.rules W2120 ||| exceptions B2120 = Slice.ones (radices P2120.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 0 marks, 4 runs, 823543 normalized boundary assignments -/
def P2121 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([] : List (ℕ × ℕ)) then .mark else if e ∈ ([(0, 3), (5, 0), (3, 2), (5, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W2121 : List ℕ := [176966, 219523, 124101, 132365, 34899, 66214, 157388, 23569, 80738, 56721, 214408, 120835, 107232, 136364, 614, 170320, 15138, 189445, 209414, 52330, 1165, 72348, 43289, 198219, 166165, 82546, 111874, 26316, 158220, 197774, 209409, 150346, 66339, 132174, 211206, 75505, 22035, 184961, 169812, 98915, 39772, 120963, 92188, 217985, 15398, 35925, 6480, 11680, 177154, 101157, 149320, 178498, 121220, 221890, 34963, 68774, 111106, 209665, 150954, 111937, 132747, 210950, 222213, 185473, 5776, 38614]

def B2121 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T2121 : coverage (radices P2121.kinds) P2121.rules W2121 ||| exceptions B2121 = Slice.ones (radices P2121.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 0 marks, 4 runs, 823543 normalized boundary assignments -/
def P2122 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([] : List (ℕ × ℕ)) then .mark else if e ∈ ([(0, 3), (5, 0), (4, 2), (5, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W2122 : List ℕ := [209606, 189829, 121155, 148746, 6224, 74401, 46313, 34899, 223620, 172720, 124101, 185153, 22036, 132365, 116010, 176966, 92570, 198155, 72348, 17672, 202844, 214410, 43677, 40022, 107233, 55121, 158220, 78562, 101414, 83763, 15393, 8864, 186692, 66214, 100899, 55699, 138350, 222405, 6228, 152436, 170064, 210310, 156876, 111233, 119491, 111873, 185603, 176962, 165651]

def B2122 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T2122 : coverage (radices P2122.kinds) P2122.rules W2122 ||| exceptions B2122 = Slice.ones (radices P2122.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 0 marks, 4 runs, 823543 normalized boundary assignments -/
def P2123 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([] : List (ℕ × ℕ)) then .mark else if e ∈ ([(0, 3), (1, 3), (4, 1), (4, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W2123 : List ℕ := [42197, 84387, 136014, 121156, 189874, 210457, 78566, 121388, 92572, 99589, 55635, 17674, 43677, 191538, 138350, 164486, 46314, 158645, 10001, 212185, 6244, 51882, 198723, 152433, 198155, 19554, 4748, 166934, 142449, 157069, 55131, 78558, 8865, 121188, 81142, 17682, 190978, 6228, 9993, 177554, 83739, 100869, 26380, 55979, 22609, 104772, 23180, 15457]

def B2123 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T2123 : coverage (radices P2123.kinds) P2123.rules W2123 ||| exceptions B2123 = Slice.ones (radices P2123.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 0 marks, 4 runs, 823543 normalized boundary assignments -/
def P2124 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([] : List (ℕ × ℕ)) then .mark else if e ∈ ([(0, 3), (1, 3), (4, 1), (5, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W2124 : List ℕ := [84387, 42197, 136014, 210457, 191538, 99589, 121388, 34899, 176966, 86708, 132365, 219523, 15393, 141105, 72348, 124141, 66214, 27146, 52330, 51291, 9489, 142253, 22036, 72950, 125028, 164486, 170320, 79646, 214408, 18786, 107757, 35501, 107232, 68726, 218497, 168822, 208089, 198723, 173328, 6796, 123588, 48154, 51051, 135886, 27730, 142221, 178546, 154673, 59946, 189634, 158965, 58074, 217731, 218521, 178006, 92708, 14089]

def B2124 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T2124 : coverage (radices P2124.kinds) P2124.rules W2124 ||| exceptions B2124 = Slice.ones (radices P2124.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 0 marks, 4 runs, 823543 normalized boundary assignments -/
def P2125 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([] : List (ℕ × ℕ)) then .mark else if e ∈ ([(0, 3), (1, 3), (5, 1), (4, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W2125 : List ℕ := [141729, 17674, 70870, 178730, 121156, 33419, 220209, 92572, 144230, 43677, 189826, 138350, 83763, 58058, 6228, 124444, 209601, 116008, 133221, 87444, 166934, 205553, 153457, 48362, 157069, 21121, 182954, 108896, 198155, 104796, 81126, 172720, 104220, 183208, 55635, 14401, 58565, 8865, 131918, 100877, 93084, 169366, 68003, 70932, 171054, 183346, 42205, 57994, 21764, 58570, 136046, 144809, 109616, 215600, 11361]

def B2125 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T2125 : coverage (radices P2125.kinds) P2125.rules W2125 ||| exceptions B2125 = Slice.ones (radices P2125.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 0 marks, 4 runs, 823543 normalized boundary assignments -/
def P2126 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([] : List (ℕ × ℕ)) then .mark else if e ∈ ([(0, 3), (1, 3), (5, 1), (5, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W2126 : List ℕ := [33419, 220209, 124101, 183210, 66838, 145761, 104284, 34899, 132365, 66214, 26692, 176966, 15394, 215475, 72348, 179246, 141105, 58058, 107741, 206256, 133221, 22033, 52330, 108312, 27146, 168814, 87444, 219523, 132373, 103132, 13570, 68259, 170344, 51059, 21121, 142237, 34915, 208112, 107232, 218497, 124444, 131726, 103148, 178530, 43933, 165142, 88452, 133797, 169832, 86708, 27148, 4820, 67683]

def B2126 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T2126 : coverage (radices P2126.kinds) P2126.rules W2126 ||| exceptions B2126 = Slice.ones (radices P2126.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 0 marks, 4 runs, 823543 normalized boundary assignments -/
def P2127 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([] : List (ℕ × ℕ)) then .mark else if e ∈ ([(0, 3), (4, 1), (5, 1), (4, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W2127 : List ℕ := [21121, 104796, 46314, 157069, 205553, 198723, 83731, 19554, 144230, 88468, 164486, 189866, 43677, 218673, 17674, 6212, 174480, 33997, 55635, 92572, 78582, 138342, 10001, 100893, 58570, 121180, 116008, 8865, 198195, 211033, 81110, 124468, 181674, 93092, 168630, 220201, 179242, 115968, 201928, 55115, 152417, 84371, 58034, 212001, 47450, 82659, 13570, 166958, 21153, 107328, 152433, 170504, 125468]

def B2127 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T2127 : coverage (radices P2127.kinds) P2127.rules W2127 ||| exceptions B2127 = Slice.ones (radices P2127.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 0 marks, 4 runs, 823543 normalized boundary assignments -/
def P2128 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([] : List (ℕ × ℕ)) then .mark else if e ∈ ([(0, 3), (4, 1), (5, 1), (5, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W2128 : List ℕ := [205553, 164486, 88467, 132365, 104796, 19554, 58570, 34883, 144230, 181674, 66214, 141073, 124101, 51291, 218673, 21121, 179246, 207248, 86708, 132357, 103628, 14874, 177014, 23593, 72918, 218537, 125469, 176962, 34899, 107821, 140685, 72348, 168822, 212001, 123636, 26164, 50019, 215131, 52322, 115568, 219547, 166998, 141721, 218505, 13578, 51282, 173480, 115552, 48170, 190530, 19562, 174480, 213875, 183202, 47626, 140001, 201408]

def B2128 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T2128 : coverage (radices P2128.kinds) P2128.rules W2128 ||| exceptions B2128 = Slice.ones (radices P2128.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 0 marks, 4 runs, 823543 normalized boundary assignments -/
def P2129 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([] : List (ℕ × ℕ)) then .mark else if e ∈ ([(0, 3), (4, 1), (3, 2), (4, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W2129 : List ℕ := [10513, 91892, 197187, 17674, 55635, 5260, 78566, 47962, 155049, 42157, 198659, 157069, 135798, 16994, 99333, 84251, 164486, 6228, 209409, 92572, 81190, 153457, 43677, 48362, 198155, 19234, 214731, 105316, 188978, 189570, 22804, 171414, 154729, 206016, 100613, 11409, 82723, 210969, 54443, 5708, 210113, 175504, 158541, 179218, 198723, 140681, 124932, 123909, 172720, 88988, 43221, 23697, 50899, 158829]

def B2129 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T2129 : coverage (radices P2129.kinds) P2129.rules W2129 ||| exceptions B2129 = Slice.ones (radices P2129.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 0 marks, 4 runs, 823543 normalized boundary assignments -/
def P2130 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([] : List (ℕ × ℕ)) then .mark else if e ∈ ([(0, 3), (4, 1), (3, 2), (5, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W2130 : List ℕ := [10513, 66214, 47962, 124101, 155049, 197187, 91892, 5260, 219523, 34899, 176966, 132365, 16994, 170320, 14882, 214408, 100613, 107757, 72348, 26124, 164998, 141105, 70326, 117600, 175504, 23569, 51291, 103140, 202440, 11665, 52330, 168822, 43285, 124932, 19298, 211225, 54443, 177154, 164486, 82547, 206208, 27148, 60650, 189042, 215387, 5836, 70502, 140489, 120236, 88091, 177478, 133901, 125124, 118176, 60525, 48170, 27730, 140585, 144905, 23697, 173776]

def B2130 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T2130 : coverage (radices P2130.kinds) P2130.rules W2130 ||| exceptions B2130 = Slice.ones (radices P2130.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 0 marks, 4 runs, 823543 normalized boundary assignments -/
def P2131 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([] : List (ℕ × ℕ)) then .mark else if e ∈ ([(0, 3), (4, 1), (4, 2), (5, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W2131 : List ℕ := [8865, 219523, 132365, 6228, 124101, 176966, 92572, 55635, 19490, 164486, 46314, 141105, 70326, 34899, 120044, 157069, 51291, 5644, 152433, 116008, 78566, 11281, 198723, 202120, 189298, 47770, 115552, 100901, 152873, 199043, 138350, 172720, 90804, 182594, 174480, 83763, 47194, 197315, 202840, 182610, 107757, 211353, 78502, 17674, 23569, 103108, 172912, 154665, 209601, 205632, 27858, 11345, 115328, 177718, 103680]

def B2131 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T2131 : coverage (radices P2131.kinds) P2131.rules W2131 ||| exceptions B2131 = Slice.ones (radices P2131.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 0 marks, 4 runs, 823543 normalized boundary assignments -/
def P2132 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([] : List (ℕ × ℕ)) then .mark else if e ∈ ([(0, 3), (5, 1), (3, 2), (4, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W2132 : List ℕ := [67859, 33933, 131686, 206577, 189826, 104796, 78566, 21057, 183722, 108829, 6228, 152433, 46314, 179246, 17674, 142753, 125468, 55635, 158605, 13442, 169134, 52042, 213619, 100901, 209601, 92572, 71380, 218675, 12865, 133989, 116008, 172720, 22788, 11425, 50891, 120660, 206937, 73110, 198347, 81318, 218113, 142177, 72084, 43677, 125789, 8865, 69014, 121156, 49842, 26884, 13089, 108568]

def B2132 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T2132 : coverage (radices P2132.kinds) P2132.rules W2132 ||| exceptions B2132 = Slice.ones (radices P2132.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 0 marks, 4 runs, 823543 normalized boundary assignments -/
def P2133 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([] : List (ℕ × ℕ)) then .mark else if e ∈ ([(0, 3), (5, 1), (3, 2), (5, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W2133 : List ℕ := [67859, 33933, 131686, 105308, 206577, 181674, 176966, 22532, 66214, 108829, 142753, 13570, 52330, 213619, 25610, 169128, 71380, 219523, 52042, 109277, 141105, 170320, 12801, 220561, 124620, 179246, 133925, 86708, 68758, 144681, 26690, 33379, 144230, 212001, 172976, 214408, 22660, 179042, 120340, 33869, 138414, 72348, 107232, 15394, 216488, 91332, 198739, 141233, 71022, 158301, 34963]

def B2133 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T2133 : coverage (radices P2133.kinds) P2133.rules W2133 ||| exceptions B2133 = Slice.ones (radices P2133.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 0 marks, 4 runs, 823543 normalized boundary assignments -/
def P2134 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([] : List (ℕ × ℕ)) then .mark else if e ∈ ([(0, 3), (5, 1), (4, 2), (5, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W2134 : List ℕ := [8865, 88467, 132365, 104796, 46314, 217969, 26692, 181674, 66214, 34899, 214835, 124101, 176966, 125468, 50442, 209601, 171118, 139937, 181546, 22033, 58765, 207256, 103660, 68630, 133669, 86708, 144102, 35341, 141105, 25994, 21313, 202840, 205488, 78694, 119428, 177390, 71764, 55635, 198155, 116136, 144681, 22916, 181106, 176774, 6228, 214216, 166998, 207384, 181512, 104528, 105512]

def B2134 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T2134 : coverage (radices P2134.kinds) P2134.rules W2134 ||| exceptions B2134 = Slice.ones (radices P2134.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

end Seven.GateG1
