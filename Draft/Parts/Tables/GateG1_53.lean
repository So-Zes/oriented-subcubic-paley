module

public import Draft.Parts.Kernel.RowSplit

@[expose] public section

/-!
# Gate tables of the single clusters, part 53

For each stencil `P i` the words `W i` (colourings of the core, three bits per vertex) cover every normalized
boundary assignment except the indices `B i` (`T i`); `S i` gives a directed request for every sign pattern of the
ports that allows an exceptional index (`plan i`).  Large tables are checked in slices of their leading digits
(`N i_t…`, see `Parts.Kernel.RowSplit`).
-/
namespace Seven.GateG1
open Seven.GateMirror
local notation "ℕ" => Nat
set_option Elab.async false
/-- K33_0: 1 marks, 3 runs, 235298 normalized boundary assignments -/
def P1433 : Stencil := ⟨[], [(3, 0), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(1, 3)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(5, 0), (4, 1), (3, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1433 : List ℕ := [208921, 54443, 90866, 137036, 112897, 155049, 16994, 44241, 188466, 76061, 150346, 164485, 38612, 84898, 157300, 185476, 10513, 39582, 77217, 118828, 201934, 116075, 5260, 75509, 118115, 100613, 221762, 211482, 74009, 3155, 43217]

def B1433 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1433 : coverage (radices P1433.kinds) P1433.rules W1433 ||| exceptions B1433 = Slice.ones (radices P1433.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_0: 2 marks, 3 runs, 3294172 normalized boundary assignments -/
def P1434 : Stencil := ⟨[], [(3, 0), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(3, 0), (1, 3)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(5, 0), (4, 1), (3, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1434 : List ℕ := [211486, 85411, 10513, 137036, 90866, 121899, 5260, 42709, 47449, 16994, 190005, 153004, 138062, 44241, 84898, 221762, 91892, 185476, 112897, 47962, 155049, 199246, 165525, 101667, 208926, 113510, 202446, 188469, 175509, 55441, 99075, 118827, 156748, 16992, 164485, 117602, 78626, 198725, 99587, 187795, 5256, 198726, 222925, 174480, 222404, 80666, 157300, 19539, 54441, 113705, 6822, 38062, 80153, 166021, 106797, 223770, 156274, 115552, 11536, 200910, 173973, 123394, 215128, 147571, 179217, 186385, 3235, 72414, 218636, 2662, 156277, 76061, 188437, 54444, 111622, 188978, 13074, 78110, 123948, 190485]

def B1434 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1434 : coverage (radices P1434.kinds) P1434.rules W1434 ||| exceptions B1434 = Slice.ones (radices P1434.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_0: 1 marks, 3 runs, 235298 normalized boundary assignments -/
def P1435 : Stencil := ⟨[], [(3, 0), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(5, 1)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(5, 0), (4, 1), (3, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1435 : List ℕ := [208921, 155049, 10513, 91892, 5260, 16994, 137036, 185476, 188466, 47449, 44241, 84898, 53417, 221762, 112897, 148083, 78106, 121897, 174485, 150346, 35486, 201934, 5780, 223754, 77217, 153004, 102764, 71902, 132171, 41177, 207041]

def B1435 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1435 : coverage (radices P1435.kinds) P1435.rules W1435 ||| exceptions B1435 = Slice.ones (radices P1435.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_0: 2 marks, 3 runs, 3294172 normalized boundary assignments -/
def P1436 : Stencil := ⟨[], [(3, 0), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(3, 0), (5, 1)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(5, 0), (4, 1), (3, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1436 : List ℕ := [211486, 155049, 10513, 137036, 90866, 16994, 85411, 5260, 42709, 121899, 47449, 190005, 153004, 138062, 185476, 199246, 101667, 80666, 91892, 44241, 165525, 84898, 221762, 112897, 47962, 157300, 56489, 207065, 55441, 181170, 78626, 173973, 203470, 118115, 156748, 103788, 198726, 16992, 142737, 71372, 52066, 164485, 166021, 99075, 3219, 99587, 1613, 15142, 197702, 76057, 187795, 75573, 82866, 222925, 19018, 5780, 38060, 208926, 113510, 176642, 141721, 210945, 222212, 184371, 9480, 6296, 157261, 211466, 41177, 189965, 176690, 219161, 131187]

def B1436 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1436 : coverage (radices P1436.kinds) P1436.rules W1436 ||| exceptions B1436 = Slice.ones (radices P1436.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_0: 1 marks, 3 runs, 235298 normalized boundary assignments -/
def P1437 : Stencil := ⟨[], [(3, 0), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(4, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(5, 0), (4, 1), (3, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1437 : List ℕ := [208921, 54443, 90866, 137036, 84898, 10513, 188466, 47962, 164485, 5260, 155049, 44241, 221762, 112897, 16994, 118828, 75573, 38612, 115555, 77217, 198726, 148083, 150346, 39582, 185732, 80153, 82354, 211482, 57562, 131699, 53401]

def B1437 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1437 : coverage (radices P1437.kinds) P1437.rules W1437 ||| exceptions B1437 = Slice.ones (radices P1437.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_0: 2 marks, 3 runs, 3294172 normalized boundary assignments -/
def P1438 : Stencil := ⟨[], [(3, 0), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(3, 0), (4, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(5, 0), (4, 1), (3, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1438 : List ℕ := [5260, 84898, 211486, 155049, 42709, 190005, 90866, 121899, 47449, 16994, 138062, 10513, 85411, 153004, 101667, 185476, 221762, 202444, 44241, 47962, 112897, 91892, 165525, 199246, 137036, 175505, 117602, 39582, 113510, 75573, 222925, 80153, 54444, 156274, 187795, 150635, 100613, 208926, 184371, 164998, 99587, 197187, 223770, 80794, 56553, 157556, 164485, 78626, 156748, 55441, 185908, 113705, 150346, 197189, 38612, 118123, 222212, 203486, 35987, 141169, 172976, 2326, 10512, 1163, 6792, 176642, 72606, 22801, 198726, 13906, 5908, 213698, 53417, 141237, 123394, 108544]

def B1438 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1438 : coverage (radices P1438.kinds) P1438.rules W1438 ||| exceptions B1438 = Slice.ones (radices P1438.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_0: 1 marks, 3 runs, 235298 normalized boundary assignments -/
def P1439 : Stencil := ⟨[], [(3, 0), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(5, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(5, 0), (4, 1), (3, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1439 : List ℕ := [208921, 16994, 91892, 5260, 118828, 10513, 84898, 47962, 155764, 185476, 137036, 44241, 155049, 221762, 112897, 76061, 53417, 190004, 201934, 116075, 77217, 134251, 47449, 148339, 38612, 198726, 99107, 45097, 23697]

def B1439 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1439 : coverage (radices P1439.kinds) P1439.rules W1439 ||| exceptions B1439 = Slice.ones (radices P1439.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_0: 2 marks, 3 runs, 3294172 normalized boundary assignments -/
def P1440 : Stencil := ⟨[], [(3, 0), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(3, 0), (5, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(5, 0), (4, 1), (3, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1440 : List ℕ := [5260, 84898, 42709, 121899, 10513, 90866, 211486, 155049, 137036, 16994, 47449, 190005, 113510, 156748, 187795, 56489, 101667, 80666, 199246, 164998, 164485, 203470, 91892, 115554, 175505, 112897, 221762, 157300, 153004, 44241, 85411, 47962, 76057, 165525, 198726, 198725, 138062, 99587, 100613, 55441, 202444, 185476, 222925, 75573, 148082, 223770, 118828, 113705, 19298, 118187, 16992, 39582, 13090, 173973, 3155, 5780, 22673, 136396, 136364, 188466, 115816, 2134, 221213, 2702, 211742, 92698, 184963, 211206, 186369, 132685, 165126, 166021, 132174]

def B1440 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1440 : coverage (radices P1440.kinds) P1440.rules W1440 ||| exceptions B1440 = Slice.ones (radices P1440.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_0: 1 marks, 3 runs, 235298 normalized boundary assignments -/
def P1441 : Stencil := ⟨[], [(3, 0), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(1, 3)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(5, 0), (4, 1), (4, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1441 : List ℕ := [41113, 153004, 90866, 135276, 47449, 82226, 101411, 198726, 158602, 55633, 78562, 164485, 44241, 202846, 211482, 116011, 137036, 190853, 121897, 153460, 84898, 38124, 76209, 155764, 22292, 43345, 199182, 77025, 132941, 173589, 48337, 8465, 219201, 8353, 145521]

def B1441 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1441 : coverage (radices P1441.kinds) P1441.rules W1441 ||| exceptions B1441 = Slice.ones (radices P1441.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_0: 2 marks, 3 runs, 3294172 normalized boundary assignments -/
def P1442 : Stencil := ⟨[], [(3, 0), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(3, 0), (1, 3)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(5, 0), (4, 1), (4, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1442 : List ℕ := [101411, 93082, 44241, 153460, 211486, 84898, 48361, 137036, 190005, 121899, 55633, 157068, 78562, 165397, 6798, 10321, 166534, 42837, 199747, 18184, 114987, 189106, 5388, 120108, 199182, 211033, 17058, 85219, 100101, 200798, 7248, 172213, 10912, 124164, 55641, 78578, 176770, 153004, 157517, 219201, 72606, 132941, 117795, 68518, 91380, 52459, 43345, 136588, 15457, 82658, 56531, 154025, 112961, 157100, 19082, 10913, 36051, 108333, 173589, 170678, 166406, 5908, 185732, 91956, 215562, 121153, 10888, 189058, 47770, 199707, 111426, 26381, 201934, 99587, 198726, 120676, 203294, 221258, 113190, 181810, 214216, 199883]

def B1442 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1442 : coverage (radices P1442.kinds) P1442.rules W1442 ||| exceptions B1442 = Slice.ones (radices P1442.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_0: 1 marks, 3 runs, 235298 normalized boundary assignments -/
def P1443 : Stencil := ⟨[], [(3, 0), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(5, 1)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(5, 0), (4, 1), (4, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1443 : List ℕ := [41113, 78562, 155764, 55633, 99587, 137036, 93082, 116011, 153004, 48361, 84898, 165397, 172725, 201934, 198726, 44241, 82226, 211482, 53417, 153460, 189828, 101411, 135276, 141717, 164485, 209602, 35158, 203278, 147562, 4212, 50018, 139377, 99139]

def B1443 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1443 : coverage (radices P1443.kinds) P1443.rules W1443 ||| exceptions B1443 = Slice.ones (radices P1443.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_0: 2 marks, 3 runs, 3294172 normalized boundary assignments -/
def P1444 : Stencil := ⟨[], [(3, 0), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(3, 0), (5, 1)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(5, 0), (4, 1), (4, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1444 : List ℕ := [165397, 48361, 137036, 84898, 121899, 93082, 44241, 153460, 211486, 190005, 199182, 78562, 55633, 17058, 157068, 5388, 90866, 47449, 153004, 10321, 101411, 52459, 198726, 72606, 198725, 120068, 141173, 17672, 189828, 209602, 164485, 91956, 154729, 164483, 108309, 170638, 85219, 47770, 206937, 6224, 99587, 203278, 103724, 173589, 211033, 117795, 8864, 180914, 10913, 189106, 56555, 18186, 146537, 157556, 100109, 7252, 55641, 60058, 80798, 70860, 223770, 216299, 176770, 178854, 100117, 132941, 165429, 124164, 22609, 221890, 84890, 222733, 32947, 39582, 197349, 165389, 173621, 10320]

def B1444 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1444 : coverage (radices P1444.kinds) P1444.rules W1444 ||| exceptions B1444 = Slice.ones (radices P1444.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_0: 1 marks, 3 runs, 235298 normalized boundary assignments -/
def P1445 : Stencil := ⟨[], [(3, 0), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(3, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(5, 0), (4, 1), (4, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1445 : List ℕ := [41113, 90866, 135276, 153004, 78106, 101411, 84898, 55633, 164485, 44241, 158602, 210118, 137036, 99587, 82226, 211482, 198726, 53417, 78562, 174485, 5900, 43345, 151660, 153460, 5196, 93082, 136588, 17675, 74009, 11345, 135284]

def B1445 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1445 : coverage (radices P1445.kinds) P1445.rules W1445 ||| exceptions B1445 = Slice.ones (radices P1445.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_0: 2 marks, 3 runs, 3294172 normalized boundary assignments -/
def P1446 : Stencil := ⟨[], [(3, 0), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(3, 0), (3, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(5, 0), (4, 1), (4, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1446 : List ℕ := [137036, 78562, 165397, 44241, 93082, 121899, 211486, 55633, 118051, 157068, 203342, 153460, 173717, 48361, 84898, 90866, 190005, 5388, 101411, 153004, 211033, 17058, 10321, 199182, 120108, 189106, 47449, 18184, 99587, 7248, 166278, 10912, 154729, 47770, 91956, 99141, 99139, 197827, 201934, 200798, 174485, 41113, 118123, 18186, 157557, 82866, 2726, 56555, 136556, 174005, 219201, 189314, 35486, 141173, 117795, 7252, 103724, 1805, 222404, 138126, 27274, 176818, 5780, 173589, 52435, 106797, 206413, 180864, 223770, 111918, 120172, 43153, 80606, 119620, 223301, 116035]

def B1446 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1446 : coverage (radices P1446.kinds) P1446.rules W1446 ||| exceptions B1446 = Slice.ones (radices P1446.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_0: 1 marks, 3 runs, 235298 normalized boundary assignments -/
def P1447 : Stencil := ⟨[], [(3, 0), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(5, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(5, 0), (4, 1), (4, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1447 : List ℕ := [41113, 153004, 82226, 47449, 155764, 101411, 201934, 93082, 78562, 135276, 164485, 55633, 174485, 137036, 116011, 211482, 44241, 198726, 53417, 157068, 71774, 17058, 121897, 165429, 90866, 35859, 22292, 99139, 134187, 209602, 139441, 165397, 188530]

def B1447 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1447 : coverage (radices P1447.kinds) P1447.rules W1447 ||| exceptions B1447 = Slice.ones (radices P1447.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_0: 2 marks, 3 runs, 3294172 normalized boundary assignments -/
def P1448 : Stencil := ⟨[], [(3, 0), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(3, 0), (5, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(5, 0), (4, 1), (4, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1448 : List ℕ := [157068, 121899, 44241, 211486, 90866, 165397, 55633, 84898, 5388, 153460, 78562, 190005, 17058, 48361, 198726, 6224, 120108, 101411, 174481, 39582, 150635, 47449, 199182, 189106, 137036, 91956, 17672, 172213, 93082, 138126, 121153, 47770, 19555, 198725, 99587, 8864, 185732, 201932, 154729, 42837, 7252, 85219, 18186, 164483, 157100, 209602, 10005, 56555, 103724, 206937, 78110, 172720, 2702, 111426, 200798, 222404, 101483, 53419, 202840, 155765, 79670, 116008, 153004, 10913, 157557, 68518, 182034, 67381, 119619, 214219, 3155, 180914, 80798, 173845, 107173, 103720, 119427, 149320, 207496, 42517, 99141]

def B1448 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1448 : coverage (radices P1448.kinds) P1448.rules W1448 ||| exceptions B1448 = Slice.ones (radices P1448.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_0: 1 marks, 3 runs, 235298 normalized boundary assignments -/
def P1449 : Stencil := ⟨[], [(3, 0), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(3, 0)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(5, 0), (4, 1), (5, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1449 : List ℕ := [137036, 211486, 44241, 84898, 121899, 190005, 132877, 72350, 176962, 52331, 207257, 23569, 124100, 117859, 153004, 90866, 173845, 47449, 26124, 203406, 141109, 82802, 3155, 87604, 5324, 156908, 215946, 43409, 165126, 198726, 186753, 169812, 165123, 144242, 164483, 201344]

def B1449 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1449 : coverage (radices P1449.kinds) P1449.rules W1449 ||| exceptions B1449 = Slice.ones (radices P1449.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_0: 1 marks, 3 runs, 235298 normalized boundary assignments -/
def P1450 : Stencil := ⟨[], [(3, 0), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(0, 4)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(5, 0), (4, 1), (5, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1450 : List ℕ := [115555, 201934, 174485, 86707, 144686, 59485, 190005, 44241, 84898, 121899, 137036, 211486, 123589, 218499, 178502, 69788, 49258, 139569, 17250, 5324, 10641, 26125, 14886, 23571, 181106, 103620, 207233, 156405, 54699, 80222, 150635, 148338, 74033, 37020, 65650, 103106]

def B1450 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1450 : coverage (radices P1450.kinds) P1450.rules W1450 ||| exceptions B1450 = Slice.ones (radices P1450.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_0: 2 marks, 3 runs, 3294172 normalized boundary assignments -/
def P1451 : Stencil := ⟨[], [(3, 0), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(3, 0), (0, 4)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(5, 0), (4, 1), (5, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1451 : List ℕ := [137036, 211486, 90866, 121899, 44241, 84898, 190005, 219521, 35923, 132877, 68262, 176962, 153004, 124100, 47449, 203406, 173845, 117859, 26124, 23569, 141109, 72350, 52331, 17250, 207257, 103660, 181106, 14858, 10000, 86706, 85091, 99587, 56361, 42773, 146473, 5324, 43409, 215950, 169812, 39578, 199326, 78706, 132916, 14886, 6792, 80410, 155764, 115552, 164485, 68250, 55705, 10641, 78110, 26125, 91700, 211265, 23571, 137870, 109793, 157236, 165957, 169845, 115554, 156876, 214411, 68707, 111918, 143662, 189170, 136428, 165653, 157237, 206216, 37035, 98979, 5964, 124140, 55697, 173252, 206211, 1812, 197251, 84313, 6798, 56363, 201931]

def B1451 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1451 : coverage (radices P1451.kinds) P1451.rules W1451 ||| exceptions B1451 = Slice.ones (radices P1451.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_0: 2 marks, 3 runs, 3294172 normalized boundary assignments -/
def P1452 : Stencil := ⟨[], [(3, 0), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(3, 0), (1, 3)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(5, 0), (4, 1), (5, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1452 : List ℕ := [211486, 137036, 44241, 190005, 84898, 121899, 124100, 176962, 141109, 35923, 72350, 219521, 15393, 153004, 90866, 173845, 47449, 203406, 17250, 5324, 117859, 52331, 10641, 68262, 136396, 132877, 181106, 207257, 103660, 22036, 82786, 166534, 43409, 199747, 100101, 27146, 146473, 87604, 59930, 7376, 26124, 11168, 198726, 80410, 137870, 173877, 156908, 157236, 107237, 23569, 18248, 34581, 19539, 54697, 78690, 170326, 148338, 113186, 85091, 5348, 83826, 187409, 17800, 113190, 117867, 14882, 9997, 214856, 170320, 214411, 201934, 142569, 203422, 57452, 82787, 145737, 189170, 86193, 38740, 191700, 48169, 2134, 52306, 155725, 43413, 6798, 140552]

def B1452 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1452 : coverage (radices P1452.kinds) P1452.rules W1452 ||| exceptions B1452 = Slice.ones (radices P1452.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_0: 2 marks, 3 runs, 3294172 normalized boundary assignments -/
def P1453 : Stencil := ⟨[], [(3, 0), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(3, 0), (5, 1)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(5, 0), (4, 1), (5, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1453 : List ℕ := [190005, 44241, 153004, 211486, 84898, 137036, 121899, 72350, 52331, 141109, 176962, 124100, 23569, 47449, 203406, 117859, 27146, 173845, 90866, 219521, 68262, 103660, 5324, 14882, 207257, 181106, 132877, 35923, 10641, 157236, 136428, 43417, 17250, 56361, 80410, 82802, 14886, 99587, 10000, 203422, 215946, 109793, 165957, 164485, 80217, 169812, 156402, 85091, 222412, 100421, 198726, 165126, 52130, 78690, 154665, 5964, 137870, 218540, 59930, 55697, 145729, 44265, 87468, 208081, 169844, 166542, 82786, 3171, 57461, 216171, 15401, 87428, 35949, 191002, 145950, 42773, 68251, 101030, 107205, 112178, 24669, 98947, 199779, 22028]

def B1453 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1453 : coverage (radices P1453.kinds) P1453.rules W1453 ||| exceptions B1453 = Slice.ones (radices P1453.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_0: 1 marks, 3 runs, 235298 normalized boundary assignments -/
def P1454 : Stencil := ⟨[], [(3, 0), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(3, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(5, 0), (4, 1), (5, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1454 : List ℕ := [53417, 176962, 90866, 207257, 137036, 35923, 99587, 14882, 84898, 139569, 47449, 103660, 198726, 153004, 44241, 72350, 26124, 173845, 155764, 80410, 98979, 86193, 117859, 143658, 181106, 203406, 34910, 56361, 78106, 186292, 147890, 82034, 39582, 134251, 69852, 72358]

def B1454 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1454 : coverage (radices P1454.kinds) P1454.rules W1454 ||| exceptions B1454 = Slice.ones (radices P1454.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_0: 2 marks, 3 runs, 3294172 normalized boundary assignments -/
def P1455 : Stencil := ⟨[], [(3, 0), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(3, 0), (3, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(5, 0), (4, 1), (5, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1455 : List ℕ := [137036, 211486, 84898, 44241, 121899, 190005, 176962, 68262, 153004, 52331, 207257, 132877, 124100, 90866, 47449, 173845, 117859, 23569, 203406, 27146, 87732, 146729, 59994, 5324, 215946, 136428, 10641, 35923, 141109, 169812, 14886, 17250, 56489, 99587, 82802, 100421, 68707, 72350, 198726, 133774, 98947, 55697, 80410, 26125, 23587, 157236, 34581, 109793, 197894, 156876, 164485, 181104, 47642, 78690, 91700, 154665, 215128, 43217, 218499, 220059, 172469, 5768, 203470, 85347, 103660, 106797, 152244, 165957, 1685, 186369, 3347, 214400, 187537, 116139, 57437, 5964, 43409, 19336, 51290, 4768, 13090, 222797, 131190, 168644, 59930, 107776, 186292, 168688]

def B1455 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1455 : coverage (radices P1455.kinds) P1455.rules W1455 ||| exceptions B1455 = Slice.ones (radices P1455.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_0: 1 marks, 3 runs, 235298 normalized boundary assignments -/
def P1456 : Stencil := ⟨[], [(3, 0), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(4, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(5, 0), (4, 1), (5, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1456 : List ℕ := [53417, 176962, 207257, 155764, 78106, 103660, 35923, 153004, 26124, 181106, 99587, 90866, 66213, 44241, 198726, 137036, 15393, 173845, 49258, 86193, 190004, 117859, 19362, 56361, 72350, 143658, 55697, 113705, 141069, 156876, 174485, 57436, 118892, 90290, 677]

def B1456 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1456 : coverage (radices P1456.kinds) P1456.rules W1456 ||| exceptions B1456 = Slice.ones (radices P1456.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_0: 2 marks, 3 runs, 3294172 normalized boundary assignments -/
def P1457 : Stencil := ⟨[], [(3, 0), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(3, 0), (4, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(5, 0), (4, 1), (5, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1457 : List ℕ := [137036, 211486, 90866, 44241, 121899, 190005, 84898, 52331, 173845, 72350, 219521, 26124, 132877, 176962, 153004, 101475, 103660, 15393, 203406, 47449, 141109, 207257, 68262, 35923, 17250, 82802, 136396, 124100, 43409, 80538, 22036, 117859, 173941, 56425, 157492, 19082, 203678, 10321, 56361, 5388, 80410, 157236, 117995, 1813, 17058, 187411, 10640, 197891, 109793, 47642, 150635, 82786, 56553, 3171, 113190, 197894, 186753, 198726, 18954, 92826, 211614, 42773, 80798, 11472, 137870, 99587, 180914, 136492, 222733, 87604, 99590, 78130, 164483, 164485, 214400, 106797, 215688, 107205]

def B1457 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1457 : coverage (radices P1457.kinds) P1457.rules W1457 ||| exceptions B1457 = Slice.ones (radices P1457.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_0: 1 marks, 3 runs, 235298 normalized boundary assignments -/
def P1458 : Stencil := ⟨[], [(3, 0), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(4, 1)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(5, 0), (5, 1), (3, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1458 : List ℕ := [217137, 25154, 71380, 108825, 33934, 146274, 150955, 169132, 122908, 89489, 59084, 39774, 112961, 131683, 67861, 185908, 223754, 74033, 21636, 213618, 180650, 15649, 221890, 150410, 74469, 44265, 143721, 219137, 172981, 177158, 43225, 16474, 115571]

def B1458 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1458 : coverage (radices P1458.kinds) P1458.rules W1458 ||| exceptions B1458 = Slice.ones (radices P1458.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_0: 1 marks, 3 runs, 235298 normalized boundary assignments -/
def P1459 : Stencil := ⟨[], [(3, 0), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(4, 1)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(5, 0), (5, 1), (4, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1459 : List ℕ := [41113, 153460, 78562, 189828, 135276, 88465, 199182, 116011, 58572, 102684, 176298, 93082, 213106, 55617, 134243, 8369, 113697, 53425, 165397, 14401, 153428, 148875, 25218, 124428, 48361, 76185, 168108, 21764, 202838, 74469, 82226, 123164, 140133, 74033, 172201, 4188, 85203]

def B1459 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1459 : coverage (radices P1459.kinds) P1459.rules W1459 ||| exceptions B1459 = Slice.ones (radices P1459.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_0: 2 marks, 3 runs, 3294172 normalized boundary assignments -/
def P1460 : Stencil := ⟨[], [(3, 0), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(3, 0), (4, 1)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(5, 0), (5, 1), (4, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1460 : List ℕ := [165397, 157068, 78562, 55633, 199182, 101411, 48361, 153460, 93082, 22593, 12930, 108341, 216171, 51850, 25860, 169388, 71444, 142433, 220179, 43353, 178726, 82674, 104990, 100109, 189965, 25218, 212193, 21764, 199763, 218676, 89299, 166566, 125466, 14401, 136620, 170654, 59213, 146342, 17672, 114987, 120660, 179241, 202838, 172720, 206389, 68518, 60042, 153428, 183178, 206937, 124685, 172213, 116008, 6224, 34637, 101395, 190853, 10913, 68819, 100894, 211494, 3171, 153921, 50379, 93066, 200798, 202840, 176770, 198197, 104276, 58572, 181675, 186769, 49906, 146537, 18224, 41113, 39582, 82227, 217203, 5420, 207969, 14098, 223325, 169492, 183339, 82202, 103984]

def B1460 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1460 : coverage (radices P1460.kinds) P1460.rules W1460 ||| exceptions B1460 = Slice.ones (radices P1460.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_0: 1 marks, 3 runs, 235298 normalized boundary assignments -/
def P1461 : Stencil := ⟨[], [(3, 0), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(4, 1)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(5, 0), (3, 2), (4, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1461 : List ℕ := [41113, 153460, 93082, 48361, 221762, 82226, 185476, 101411, 135276, 112897, 75509, 150346, 165397, 77217, 38612, 199182, 55633, 157068, 71966, 148082, 110633, 38060, 184372, 39774, 150955, 6230, 92445, 221890, 113697, 169620, 221210, 19210, 78562, 132171, 73969, 15457]

def B1461 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1461 : coverage (radices P1461.kinds) P1461.rules W1461 ||| exceptions B1461 = Slice.ones (radices P1461.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_0: 1 marks, 3 runs, 235298 normalized boundary assignments -/
def P1462 : Stencil := ⟨[], [(3, 0), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(4, 1)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(5, 0), (3, 2), (5, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1462 : List ℕ := [219521, 181106, 124100, 143657, 38060, 77217, 184372, 39774, 207129, 35923, 26124, 75509, 150346, 185476, 221762, 66213, 57434, 109793, 205209, 15393, 76057, 181170, 112961, 132363, 5844, 80738, 43289, 150955, 199310, 153268, 189122, 147562, 74009, 176642, 86449]

def B1462 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1462 : coverage (radices P1462.kinds) P1462.rules W1462 ||| exceptions B1462 = Slice.ones (radices P1462.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_0: 1 marks, 3 runs, 235298 normalized boundary assignments -/
def P1463 : Stencil := ⟨[], [(3, 0), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(4, 1)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(5, 0), (4, 2), (5, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1463 : List ℕ := [73881, 186228, 38998, 124100, 219521, 147762, 224138, 78562, 15393, 55633, 165397, 150635, 41113, 75573, 202846, 93082, 23569, 143657, 103660, 116011, 157068, 66213, 48361, 172725, 19338, 153460, 221274, 215946, 68134, 204953, 36956]

def B1463 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1463 : coverage (radices P1463.kinds) P1463.rules W1463 ||| exceptions B1463 = Slice.ones (radices P1463.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_0: 1 marks, 3 runs, 235298 normalized boundary assignments -/
def P1464 : Stencil := ⟨[], [(3, 0), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(0, 4)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(1, 3), (4, 1), (3, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1464 : List ℕ := [10513, 71388, 89523, 16994, 146286, 5260, 42709, 156237, 80166, 54443, 163970, 176130, 85411, 156277, 138062, 54419, 80158, 142769, 124421, 52074, 220163, 223768, 208921, 214083, 107269, 180658, 124933, 74012, 16466, 76702, 4746, 19018, 1300, 20641, 9508, 41685]

def B1464 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1464 : coverage (radices P1464.kinds) P1464.rules W1464 ||| exceptions B1464 = Slice.ones (radices P1464.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_0: 2 marks, 3 runs, 3294172 normalized boundary assignments -/
def P1465 : Stencil := ⟨[], [(3, 0), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(3, 0), (0, 4)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(1, 3), (4, 1), (3, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1465 : List ℕ := [16970, 91892, 10513, 47978, 89523, 5260, 85411, 42717, 21652, 14625, 52074, 25162, 166534, 59101, 199747, 138062, 155049, 100101, 9492, 18529, 176134, 211993, 16994, 45914, 142769, 4746, 219137, 70876, 104300, 191026, 123908, 42709, 80670, 188930, 154033, 53419, 53931, 169104, 198721, 108832, 155765, 44243, 100133, 158837, 99588, 79132, 71388, 133710, 85427, 84902, 120324, 120364, 146286, 199771, 164482, 13090, 181170, 211969, 68899, 4748, 25676, 40171, 149365, 166582, 173456, 45906, 153001, 121384, 79134, 103748, 100141, 188434, 137077, 74980, 47962, 166550, 10529, 164998, 220163, 60122, 170118, 21644, 141237, 18001, 46941, 92916, 81]

def B1465 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1465 : coverage (radices P1465.kinds) P1465.rules W1465 ||| exceptions B1465 = Slice.ones (radices P1465.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_0: 1 marks, 3 runs, 235298 normalized boundary assignments -/
def P1466 : Stencil := ⟨[], [(3, 0), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(5, 0)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(1, 3), (4, 1), (3, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1466 : List ℕ := [142769, 118828, 169110, 100613, 47962, 91892, 213579, 108837, 208897, 155049, 91868, 47978, 164998, 155057, 197195, 153993, 45914, 188466, 91364, 100133, 188930, 52074, 103788, 199771, 45906, 120324, 181170, 58066, 190978, 71388, 177158, 145737, 180658, 8465, 111918]

def B1466 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1466 : coverage (radices P1466.kinds) P1466.rules W1466 ||| exceptions B1466 = Slice.ones (radices P1466.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_0: 2 marks, 3 runs, 3294172 normalized boundary assignments -/
def P1467 : Stencil := ⟨[], [(3, 0), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(3, 0), (5, 0)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(1, 3), (4, 1), (3, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1467 : List ℕ := [16970, 91892, 47978, 85411, 10513, 5260, 155057, 42717, 138094, 47962, 14625, 21652, 155049, 166534, 221770, 100101, 199747, 108833, 16994, 169108, 42709, 208921, 85427, 71388, 191026, 119852, 138062, 157813, 122884, 210457, 176642, 185476, 156277, 35987, 53931, 219137, 132685, 173456, 53419, 100613, 80158, 142769, 79134, 68390, 104300, 196675, 197187, 166550, 50026, 208089, 117088, 91356, 141237, 98565, 201416, 216139, 22673, 150442, 220161, 199771, 13090, 124421, 10529, 25676, 190978, 4748, 155051, 6796, 153001, 185876, 148082, 188466, 38100, 124460, 53915, 77216, 182706, 33427, 153993, 103788, 218116, 164022, 51024, 113697, 112961, 125444, 2702, 67357, 120324, 176146, 119812]

def B1467 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1467 : coverage (radices P1467.kinds) P1467.rules W1467 ||| exceptions B1467 = Slice.ones (radices P1467.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_0: 1 marks, 3 runs, 235298 normalized boundary assignments -/
def P1468 : Stencil := ⟨[], [(3, 0), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(4, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(1, 3), (4, 1), (3, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1468 : List ℕ := [54443, 156277, 80158, 117600, 175504, 197195, 5260, 206552, 183728, 100613, 16994, 47978, 202440, 33939, 10529, 119852, 188978, 210969, 137550, 91876, 217603, 155049, 174992, 177158, 202456, 214536, 53907, 79142, 72094, 116576, 133197, 33427, 25226]

def B1468 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1468 : coverage (radices P1468.kinds) P1468.rules W1468 ||| exceptions B1468 = Slice.ones (radices P1468.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_0: 2 marks, 3 runs, 3294172 normalized boundary assignments -/
def P1469 : Stencil := ⟨[], [(3, 0), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(3, 0), (4, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(1, 3), (4, 1), (3, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1469 : List ℕ := [10513, 71388, 47978, 85411, 25162, 5260, 89523, 42709, 16994, 14625, 21652, 52074, 91892, 166534, 142769, 100101, 138062, 199747, 208921, 120364, 123908, 45914, 154025, 211993, 188978, 16970, 10529, 5268, 118788, 91356, 210945, 173456, 42845, 56491, 191026, 197187, 85235, 80670, 196675, 117088, 45930, 201416, 141745, 35987, 120068, 68390, 133005, 68899, 138094, 25676, 190978, 98605, 176770, 87476, 59101, 34453, 70876, 146857, 120324, 219329, 25868, 142449, 145769, 70884, 133710, 188466, 120356, 157813, 17034, 132941, 170678, 26188, 176690, 123948, 13090, 59730, 165270, 52435, 41685, 8481, 53931, 25226, 124420, 216155, 4876, 206424, 10001]

def B1469 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1469 : coverage (radices P1469.kinds) P1469.rules W1469 ||| exceptions B1469 = Slice.ones (radices P1469.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_0: 1 marks, 3 runs, 235298 normalized boundary assignments -/
def P1470 : Stencil := ⟨[], [(3, 0), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(5, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(1, 3), (4, 1), (3, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1470 : List ℕ := [54443, 156277, 80158, 202440, 175504, 117600, 85427, 42717, 5268, 16970, 10529, 146286, 188978, 119852, 100613, 199755, 47954, 154025, 164998, 85411, 190994, 41685, 45914, 100133, 155057, 141745, 217603, 157773, 91892, 14601, 16994, 174976, 213579, 144758, 170640]

def B1470 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1470 : coverage (radices P1470.kinds) P1470.rules W1470 ||| exceptions B1470 = Slice.ones (radices P1470.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_0: 2 marks, 3 runs, 3294172 normalized boundary assignments -/
def P1471 : Stencil := ⟨[], [(3, 0), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(3, 0), (5, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(1, 3), (4, 1), (3, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1471 : List ℕ := [10513, 89523, 16994, 59101, 5260, 146286, 155049, 47962, 91892, 14625, 5268, 138062, 25162, 42709, 199747, 119852, 100101, 85411, 166534, 188978, 210969, 217089, 183218, 208089, 104300, 165014, 176898, 67878, 197195, 142769, 52074, 100645, 155765, 71388, 120196, 33939, 53931, 211969, 154025, 120364, 91356, 190978, 131661, 157813, 120324, 80670, 145769, 5324, 17250, 154033, 157301, 58074, 173456, 106797, 19042, 201416, 56491, 4748, 117088, 176130, 11537, 87476, 10641, 10529, 142577, 34453, 85427, 54419, 79134, 188994, 207049, 213083, 124933, 68899, 118828, 44245, 177158, 11489, 45930, 170128, 22673, 47658, 156237, 23953, 176658, 201864, 197771, 107296, 142217, 45594, 59946, 107776, 217113]

def B1471 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1471 : coverage (radices P1471.kinds) P1471.rules W1471 ||| exceptions B1471 = Slice.ones (radices P1471.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_0: 1 marks, 3 runs, 235298 normalized boundary assignments -/
def P1472 : Stencil := ⟨[], [(3, 0), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(3, 0)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(1, 3), (4, 1), (4, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1472 : List ℕ := [45786, 120684, 199683, 191410, 5396, 10337, 211993, 153961, 25868, 99845, 17034, 42837, 22609, 85235, 191362, 12962, 25226, 19106, 91548, 45802, 89331, 5900, 21780, 11345, 14433, 216075, 124420, 166534, 85219, 146350, 170550, 138158, 34653, 219201, 49898, 52435, 141681, 71068, 99885, 52459, 145769]

def B1472 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1472 : coverage (radices P1472.kinds) P1472.rules W1472 ||| exceptions B1472 = Slice.ones (radices P1472.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_0: 2 marks, 3 runs, 3294172 normalized boundary assignments -/
def P1473 : Stencil := ⟨[], [(3, 0), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(3, 0), (0, 4)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(1, 3), (4, 1), (4, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1473 : List ℕ := [45786, 120684, 99845, 91572, 85219, 166406, 10321, 191410, 17034, 153961, 5396, 211993, 45802, 42845, 220163, 138126, 14433, 25226, 59229, 19106, 5900, 21780, 146350, 25868, 199683, 89331, 22609, 10337, 12962, 155765, 158837, 9492, 34645, 55979, 135278, 178694, 141681, 71068, 199691, 212161, 108069, 120644, 116008, 191362, 78110, 99877, 174774, 202840, 44243, 18529, 170518, 154537, 79646, 82227, 91556, 41117, 50002, 201416, 172720, 166550, 124421, 7244, 100141, 42837, 91548, 68835, 49898, 153969, 215563, 180914, 208089, 166454, 18186, 103980, 47786, 45778, 60058, 68518, 44245, 9489, 149897, 170630, 117792, 80806, 91380, 219201, 145769, 18530, 182802, 68851, 100101, 23180, 109600, 103940, 211033, 6796, 74980, 7250, 48362, 207961, 37533, 87347, 12362]

def B1473 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1473 : coverage (radices P1473.kinds) P1473.rules W1473 ||| exceptions B1473 = Slice.ones (radices P1473.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_0: 1 marks, 3 runs, 235298 normalized boundary assignments -/
def P1474 : Stencil := ⟨[], [(3, 0), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(5, 0)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(1, 3), (4, 1), (4, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1474 : List ℕ := [153961, 191410, 99845, 212185, 213707, 169366, 166406, 120684, 108901, 91572, 176258, 99877, 206937, 197323, 217153, 180914, 91932, 45778, 103724, 190994, 216075, 119084, 125285, 123140, 153969, 142449, 47786, 51882, 71476, 99173, 217803, 216155, 178566, 189058, 45210, 166550, 143465, 175120, 175121, 49306, 17699, 117280, 203272, 8329]

def B1474 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1474 : coverage (radices P1474.kinds) P1474.rules W1474 ||| exceptions B1474 = Slice.ones (radices P1474.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_0: 2 marks, 3 runs, 3294172 normalized boundary assignments -/
def P1475 : Stencil := ⟨[], [(3, 0), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(3, 0), (5, 0)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(1, 3), (4, 1), (4, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1475 : List ℕ := [99845, 120684, 191410, 212185, 166406, 91572, 10321, 45786, 17058, 5388, 153961, 14433, 21780, 25226, 199683, 150643, 42845, 47786, 91932, 138126, 154737, 80806, 56531, 51882, 85219, 157517, 141745, 71452, 124164, 39598, 176770, 146350, 219201, 199691, 38100, 117088, 41109, 68518, 213706, 212161, 170518, 172720, 53419, 190978, 116008, 34645, 16650, 68835, 108325, 71068, 120644, 155765, 203848, 9489, 202840, 78110, 89331, 173456, 216091, 153929, 59229, 170550, 196675, 79646, 121897, 108897, 55979, 49898, 166454, 180914, 182674, 103232, 211033, 7244, 173584, 91556, 206937, 134030, 189106, 22609, 178710, 135278, 187443, 99877, 27730, 77041, 109088, 177670, 70372, 78118, 43349, 166534, 108069, 202816, 124461, 144202, 121388, 217179, 121860]

def B1475 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1475 : coverage (radices P1475.kinds) P1475.rules W1475 ||| exceptions B1475 = Slice.ones (radices P1475.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_0: 2 marks, 3 runs, 3294172 normalized boundary assignments -/
def P1476 : Stencil := ⟨[], [(3, 0), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(3, 0), (5, 1)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(1, 3), (4, 1), (4, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1476 : List ℕ := [153961, 191410, 45786, 99845, 42837, 212185, 17058, 199683, 5388, 120364, 10321, 91572, 25226, 14433, 166406, 154737, 47786, 85219, 21780, 91932, 138126, 42845, 17034, 85235, 5396, 80806, 157517, 10337, 138158, 56531, 120644, 166422, 211969, 99877, 191362, 199691, 157557, 50026, 41117, 172720, 202840, 135246, 120108, 45778, 80798, 56555, 116000, 135278, 173456, 132941, 124164, 163974, 201416, 82211, 219201, 141681, 70876, 120372, 68518, 116008, 9489, 146537, 176770, 18530, 211033, 59229, 7252, 183344, 173584, 206033, 18186, 109088, 215560, 93428, 117088, 10913, 203272, 4748, 36051, 168584, 154537, 158837, 55979, 196683, 124172, 8337, 87332, 104808, 177542, 206937, 45210, 217795, 60074, 180882, 199715, 105504, 174736, 182802, 87836, 211009, 48354, 156493, 172704, 153929, 104960, 12361, 10889]

def B1476 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1476 : coverage (radices P1476.kinds) P1476.rules W1476 ||| exceptions B1476 = Slice.ones (radices P1476.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_0: 1 marks, 3 runs, 235298 normalized boundary assignments -/
def P1477 : Stencil := ⟨[], [(3, 0), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(3, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(1, 3), (4, 1), (4, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1477 : List ℕ := [116512, 153961, 137294, 91572, 174736, 45786, 79078, 166422, 41629, 83251, 203976, 166278, 54099, 137326, 99877, 158093, 99141, 174992, 91380, 216136, 146350, 5204, 188978, 210969, 53931, 137550, 154025, 116576, 99077, 79134, 25876, 10401, 33491, 212161, 141681, 145801, 108032]

def B1477 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1477 : coverage (radices P1477.kinds) P1477.rules W1477 ||| exceptions B1477 = Slice.ones (radices P1477.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_0: 2 marks, 3 runs, 3294172 normalized boundary assignments -/
def P1478 : Stencil := ⟨[], [(3, 0), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(3, 0), (3, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(1, 3), (4, 1), (4, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1478 : List ℕ := [45786, 120684, 91572, 199683, 85283, 10337, 166406, 191410, 5396, 212185, 153961, 17162, 10385, 5708, 25226, 21780, 42653, 45802, 99845, 19106, 14433, 5196, 153969, 138158, 91548, 85235, 5900, 211993, 11345, 191026, 12962, 191362, 120364, 120644, 50002, 154025, 141705, 45914, 91380, 45778, 166422, 47786, 91556, 154737, 70876, 91932, 17034, 120132, 99877, 42837, 219201, 50026, 163974, 188930, 17186, 19018, 212161, 70884, 141745, 145769, 58066, 199755, 182672, 82227, 174768, 10913, 202840, 4180, 26380, 116008, 103232, 45930, 53419, 199707, 87964, 153929, 211137, 56555, 179074, 80670, 100101, 11553, 58090, 132941, 203840, 103268, 91444, 119844, 124460, 136622, 52459, 8265, 22665, 25354]

def B1478 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1478 : coverage (radices P1478.kinds) P1478.rules W1478 ||| exceptions B1478 = Slice.ones (radices P1478.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_0: 1 marks, 3 runs, 235298 normalized boundary assignments -/
def P1479 : Stencil := ⟨[], [(3, 0), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(5, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(1, 3), (4, 1), (4, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1479 : List ℕ := [116512, 153961, 137294, 91572, 174736, 45786, 79078, 166278, 203976, 41629, 166422, 83251, 99141, 54099, 137326, 158093, 99877, 91380, 211033, 154025, 174992, 83363, 50475, 79142, 189106, 41621, 116576, 190978, 71774, 137550, 80286, 53907, 108320, 216136, 141705, 116256]

def B1479 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1479 : coverage (radices P1479.kinds) P1479.rules W1479 ||| exceptions B1479 = Slice.ones (radices P1479.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_0: 2 marks, 3 runs, 3294172 normalized boundary assignments -/
def P1480 : Stencil := ⟨[], [(3, 0), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(3, 0), (5, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(1, 3), (4, 1), (4, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1480 : List ℕ := [153961, 191410, 45786, 99845, 5396, 120684, 11345, 166406, 91572, 17034, 14433, 212185, 25226, 47786, 199683, 42845, 22609, 85219, 91932, 138126, 21780, 142449, 51882, 153969, 12962, 157517, 191362, 71452, 45802, 191026, 212161, 211993, 120644, 120364, 108325, 166534, 25868, 85027, 135278, 173456, 154737, 100101, 10337, 41109, 137742, 146350, 59229, 89331, 172688, 199747, 84899, 82227, 41685, 201416, 71068, 45914, 166550, 5964, 117088, 52459, 219201, 68518, 91444, 56363, 9489, 50026, 135246, 191538, 172720, 85235, 170646, 21908, 41117, 215560, 58090, 176770, 68835, 169488, 87860, 207384, 145513, 99173, 153929, 10577, 216091, 70876, 18186, 19106, 116512, 25996, 72230, 91548, 109472, 116584]

def B1480 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1480 : coverage (radices P1480.kinds) P1480.rules W1480 ||| exceptions B1480 = Slice.ones (radices P1480.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_0: 1 marks, 3 runs, 235298 normalized boundary assignments -/
def P1481 : Stencil := ⟨[], [(3, 0), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(3, 0)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(1, 3), (4, 1), (5, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1481 : List ℕ := [207257, 52331, 14882, 181106, 132877, 72350, 103660, 22036, 199747, 166534, 100101, 27146, 85091, 176978, 142577, 191026, 42773, 154025, 5324, 45914, 17226, 211993, 52138, 124132, 10657, 91380, 219521, 68262, 120364, 72374, 189138, 145769, 170646, 117088, 154673, 124100, 78110, 52307, 141109, 220169, 178690, 139561, 201352]

def B1481 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1481 : coverage (radices P1481.kinds) P1481.rules W1481 ||| exceptions B1481 = Slice.ones (radices P1481.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_0: 1 marks, 3 runs, 235298 normalized boundary assignments -/
def P1482 : Stencil := ⟨[], [(3, 0), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(0, 4)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(1, 3), (4, 1), (5, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1482 : List ℕ := [139569, 103660, 72350, 218499, 52331, 170326, 123589, 86691, 10657, 17226, 79134, 157237, 11473, 156365, 46941, 210456, 137870, 89139, 54675, 102532, 19362, 108965, 53931, 59485, 178502, 196673, 181106, 121384, 79142, 59477, 80414, 216139, 42781, 5964, 83379, 80230, 141109, 217731, 202568, 4938, 2722, 18785]

def B1482 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1482 : coverage (radices P1482.kinds) P1482.rules W1482 ||| exceptions B1482 = Slice.ones (radices P1482.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_0: 2 marks, 3 runs, 3294172 normalized boundary assignments -/
def P1483 : Stencil := ⟨[], [(3, 0), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(3, 0), (0, 4)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(1, 3), (4, 1), (5, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1483 : List ℕ := [22036, 207257, 52331, 124100, 72350, 181106, 132877, 14882, 103660, 141109, 35923, 219521, 166534, 191026, 4746, 211993, 18529, 9492, 45914, 89139, 85091, 120236, 5964, 52138, 201416, 98565, 11473, 71516, 158833, 10641, 117088, 156365, 145966, 58909, 68262, 176962, 53419, 27146, 173456, 15393, 199747, 80230, 91676, 5332, 154542, 154673, 79646, 55978, 142577, 168086, 108325, 5324, 181074, 47658, 17226, 157237, 10657, 170646, 34581, 216139, 133774, 183170, 125029, 120324, 68707, 211265, 213067, 54675, 144686, 58090, 79644, 2722, 104260, 76702, 34901, 91700, 107748, 219545, 206016, 190978, 49242, 85107, 184978, 176386, 211969, 50026, 86195, 23204, 107232, 49259, 131765, 154126, 112172, 47642, 2129]

def B1483 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1483 : coverage (radices P1483.kinds) P1483.rules W1483 ||| exceptions B1483 = Slice.ones (radices P1483.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_0: 2 marks, 3 runs, 3294172 normalized boundary assignments -/
def P1484 : Stencil := ⟨[], [(3, 0), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(3, 0), (5, 0)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(1, 3), (4, 1), (5, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1484 : List ℕ := [15393, 103660, 141109, 219521, 35923, 181106, 72350, 22036, 27146, 100101, 166534, 207257, 52331, 91380, 45914, 132877, 10657, 124132, 17250, 199747, 211993, 137870, 120364, 176962, 5332, 154025, 68262, 191026, 42781, 221898, 185748, 85107, 112993, 52138, 71516, 120196, 10641, 201416, 216139, 53419, 169812, 154673, 91356, 55979, 155765, 11473, 45930, 5964, 19362, 166550, 108333, 58909, 89139, 52315, 145966, 42773, 124452, 158965, 148298, 219529, 196867, 109793, 54676, 113665, 100133, 124100, 190978, 190004, 25290, 178706, 21900, 211265, 87452, 70884, 13130, 156402, 72374, 213067, 173328, 163971, 186801, 142577, 68278, 56339, 17227, 35931, 214424, 9425, 104260, 210457, 178002, 220169, 103104, 23073, 211969, 211970, 51290]

def B1484 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1484 : coverage (radices P1484.kinds) P1484.rules W1484 ||| exceptions B1484 = Slice.ones (radices P1484.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_0: 2 marks, 3 runs, 3294172 normalized boundary assignments -/
def P1485 : Stencil := ⟨[], [(3, 0), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(3, 0), (5, 1)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(1, 3), (4, 1), (5, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1485 : List ℕ := [207257, 52331, 124100, 68262, 22036, 141109, 176962, 103660, 27146, 219521, 35923, 72350, 181106, 132877, 15393, 89139, 58909, 145966, 85091, 42773, 137870, 201416, 196675, 173456, 181090, 103636, 87468, 207265, 154673, 100101, 181066, 45914, 120364, 93428, 137902, 211993, 5324, 10641, 91356, 117088, 53419, 191026, 17250, 142577, 166534, 219537, 42781, 103628, 58098, 14890, 176978, 145769, 72334, 124132, 68723, 26140, 141077, 35931, 211969, 52138, 220073, 219529, 210457, 86707, 209177, 107792, 178714, 168086, 121516, 220169, 124468, 106789, 141713, 22945, 208081, 5332, 70860, 214408, 100133, 183202, 68238, 154025, 104268, 35939, 220201, 168592, 211465, 177946, 205504, 47658, 120228, 126068, 206217, 183408, 145257, 170320, 143617, 86187, 80230, 103080]

def B1485 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1485 : coverage (radices P1485.kinds) P1485.rules W1485 ||| exceptions B1485 = Slice.ones (radices P1485.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_0: 1 marks, 3 runs, 235298 normalized boundary assignments -/
def P1486 : Stencil := ⟨[], [(3, 0), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(3, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(1, 3), (4, 1), (5, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1486 : List ℕ := [207257, 144686, 86707, 116576, 26124, 103660, 41685, 181106, 34909, 132877, 203976, 154025, 174992, 68262, 197891, 45914, 26148, 178502, 188978, 216136, 21908, 34925, 54699, 91380, 98949, 17250, 59485, 15377, 120356, 137550, 219529, 165174, 5332, 190978, 105696, 220169, 19346, 203416, 105792, 109440]

def B1486 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1486 : coverage (radices P1486.kinds) P1486.rules W1486 ||| exceptions B1486 = Slice.ones (radices P1486.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_0: 2 marks, 3 runs, 3294172 normalized boundary assignments -/
def P1487 : Stencil := ⟨[], [(3, 0), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(3, 0), (3, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(1, 3), (4, 1), (5, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1487 : List ℕ := [207257, 52331, 14882, 141109, 124100, 72350, 22036, 181106, 35923, 132877, 166534, 25290, 120236, 85091, 191026, 5964, 219521, 211993, 103660, 176962, 10657, 142577, 42773, 52138, 91676, 98565, 117088, 137870, 154673, 45914, 201352, 56363, 9489, 71516, 173328, 189170, 196675, 5332, 80230, 116832, 53419, 19338, 211289, 17250, 56467, 201928, 146222, 211969, 68262, 174480, 220041, 4748, 42909, 17226, 91380, 100101, 154665, 155765, 45906, 158837, 137966, 47658, 109792, 79134, 69788, 182130, 66211, 124132, 11473, 27146, 58909, 210201, 89139, 34389, 121772, 107237, 170320, 212249, 23569, 157197, 22689, 190978, 141745, 199747, 219529, 53931, 78110, 105664, 166550, 178038, 15369, 154537, 190578, 120324, 15138, 14345, 104608, 107200, 206217, 107264, 13585]

def B1487 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1487 : coverage (radices P1487.kinds) P1487.rules W1487 ||| exceptions B1487 = Slice.ones (radices P1487.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_0: 1 marks, 3 runs, 235298 normalized boundary assignments -/
def P1488 : Stencil := ⟨[], [(3, 0), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(4, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(1, 3), (4, 1), (5, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1488 : List ℕ := [207257, 86707, 144686, 59485, 116576, 26124, 41685, 199755, 176962, 103660, 66211, 91380, 137550, 165142, 14882, 154025, 34909, 181106, 174992, 98949, 203976, 214411, 108320, 132398, 170640, 211289, 83363, 165958, 120108, 52307, 66867, 14866, 107237, 219521, 14689, 136502, 23561, 17034, 117288, 183184]

def B1488 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1488 : coverage (radices P1488.kinds) P1488.rules W1488 ||| exceptions B1488 = Slice.ones (radices P1488.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_0: 2 marks, 3 runs, 3294172 normalized boundary assignments -/
def P1489 : Stencil := ⟨[], [(3, 0), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(3, 0), (4, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(1, 3), (4, 1), (5, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1489 : List ℕ := [23569, 68262, 181106, 124100, 52331, 207257, 132877, 27146, 103660, 141109, 176962, 72350, 219521, 15393, 35923, 10337, 120364, 5332, 211289, 17034, 191026, 71516, 10641, 91380, 17250, 47786, 138126, 85091, 98565, 173456, 154033, 91932, 142577, 5964, 52138, 211993, 201416, 120108, 163974, 21908, 58909, 42773, 124132, 145966, 72374, 199747, 5388, 117152, 80230, 89139, 58074, 45930, 120324, 54675, 10657, 165142, 91356, 42837, 216139, 137870, 19362, 211969, 142569, 47770, 181074, 120236, 190978, 25290, 14689, 131181, 124420, 211033, 70876, 175344, 170326, 215112, 180290, 177670, 154857, 11489, 141705, 86708, 103652, 86707, 170304, 143665, 124997, 106757, 35947, 121348, 51282, 100101, 14858, 59474, 177974, 107776]

def B1489 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1489 : coverage (radices P1489.kinds) P1489.rules W1489 ||| exceptions B1489 = Slice.ones (radices P1489.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_0: 2 marks, 3 runs, 3294172 normalized boundary assignments -/
def P1490 : Stencil := ⟨[], [(3, 0), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(3, 0), (4, 1)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(1, 3), (5, 1), (4, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1490 : List ℕ := [145761, 58058, 87444, 216179, 178730, 108317, 22593, 70868, 182954, 220209, 104284, 141729, 49994, 25218, 25860, 191386, 45794, 166414, 212161, 120692, 91532, 99861, 153937, 199715, 138158, 21764, 103724, 108061, 176770, 199763, 45802, 141173, 14433, 41117, 99853, 202840, 120660, 166438, 208113, 91932, 182826, 12938, 60042, 180914, 135278, 71452, 11361, 21780, 170542, 146537, 154033, 190978, 120324, 14401, 15010, 199699, 142449, 124188, 181672, 199755, 206937, 141665, 72606, 219217, 134054, 124740, 124172, 87476, 45890, 219233, 176786, 103964, 58202, 100709, 146350, 176818, 80774, 153921, 5932, 17074, 34645, 212009, 56515, 5908, 153689, 141681, 212001, 153425, 116248]

def B1490 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1490 : coverage (radices P1490.kinds) P1490.rules W1490 ||| exceptions B1490 = Slice.ones (radices P1490.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_0: 2 marks, 3 runs, 3294172 normalized boundary assignments -/
def P1491 : Stencil := ⟨[], [(3, 0), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(3, 0), (4, 1)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(1, 3), (5, 1), (5, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1491 : List ℕ := [208113, 178730, 87444, 108317, 145761, 58058, 219521, 35923, 132877, 27138, 181106, 68262, 124444, 52331, 15393, 70868, 176962, 141729, 170670, 26124, 216179, 72350, 22036, 124100, 49994, 207257, 141109, 15361, 103644, 177002, 220209, 103660, 22020, 52106, 71508, 142561, 10657, 145769, 58074, 20609, 68238, 5332, 87476, 219537, 124108, 176994, 42781, 137902, 216139, 100133, 85107, 166550, 153985, 91332, 27146, 35939, 132885, 183210, 211297, 53891, 191002, 25282, 182632, 183178, 182122, 145193, 72366, 14689, 120228, 121876, 80422, 14081, 52339, 173248, 174488, 140505]

def B1491 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1491 : coverage (radices P1491.kinds) P1491.rules W1491 ||| exceptions B1491 = Slice.ones (radices P1491.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_0: 1 marks, 3 runs, 235298 normalized boundary assignments -/
def P1492 : Stencil := ⟨[], [(3, 0), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(4, 1)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(1, 3), (3, 2), (4, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1492 : List ℕ := [10529, 33939, 25162, 183728, 202456, 47978, 79078, 54099, 99877, 137326, 158093, 54419, 199691, 14625, 175536, 16970, 117544, 41629, 5204, 91868, 17162, 219137, 123908, 133453, 108384, 86771, 191378, 50347, 105312, 211009, 197131, 100133, 25676, 217667, 105320, 202264]

def B1492 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1492 : coverage (radices P1492.kinds) P1492.rules W1492 ||| exceptions B1492 = Slice.ones (radices P1492.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_0: 2 marks, 3 runs, 3294172 normalized boundary assignments -/
def P1493 : Stencil := ⟨[], [(3, 0), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(3, 0), (4, 1)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(1, 3), (3, 2), (4, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1493 : List ℕ := [10529, 85427, 25162, 71388, 47978, 21652, 14625, 89523, 42653, 16970, 138094, 5268, 212161, 120644, 191362, 199691, 59101, 166422, 118788, 206937, 188930, 45802, 157581, 10401, 85299, 5716, 19210, 211009, 120068, 11425, 103724, 56659, 12962, 99877, 133966, 5204, 142761, 22609, 178690, 34517, 180914, 25868, 87796, 60058, 101413, 17162, 12898, 142449, 141681, 182834, 52395, 91548, 71452, 98341, 80614, 59229, 22801, 25740, 141237, 146030, 219137, 69027, 58074, 146857, 52074, 163862, 206040, 87860, 85235, 137838, 35157, 25354, 60250, 52058, 50026, 34477, 65843, 165398, 220185, 12938, 70900, 14417, 25676, 107264, 23825]

def B1493 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1493 : coverage (radices P1493.kinds) P1493.rules W1493 ||| exceptions B1493 = Slice.ones (radices P1493.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_0: 1 marks, 3 runs, 235298 normalized boundary assignments -/
def P1494 : Stencil := ⟨[], [(3, 0), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(4, 1)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(1, 3), (3, 2), (5, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1494 : List ℕ := [170832, 87219, 207257, 14625, 131661, 123589, 54419, 52074, 26124, 216456, 108256, 144686, 71388, 33363, 175536, 181106, 133389, 14882, 66211, 59485, 103660, 108320, 217603, 22545, 66723, 25162, 105320, 34901, 66339, 183360, 169648]

def B1494 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1494 : coverage (radices P1494.kinds) P1494.rules W1494 ||| exceptions B1494 = Slice.ones (radices P1494.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_0: 2 marks, 3 runs, 3294172 normalized boundary assignments -/
def P1495 : Stencil := ⟨[], [(3, 0), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(3, 0), (4, 1)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(1, 3), (3, 2), (5, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1495 : List ℕ := [10529, 47978, 71388, 142769, 16970, 5268, 181106, 207257, 103660, 132877, 68262, 23569, 52331, 179010, 124612, 219521, 25098, 14369, 89523, 118788, 42717, 87220, 141617, 170838, 70812, 183218, 35923, 49770, 216459, 57946, 138094, 145705, 108261, 208089, 123908, 104300, 176962, 21908, 72350, 25612, 141109, 66211, 132366, 188418, 154673, 104172, 34901, 33875, 22036, 220545, 25290, 108960, 133710, 14689, 68771, 197899, 210433, 52138, 68899, 142577, 145966, 210945, 60122, 87732, 71516, 34067, 67750, 34389, 219651, 26188, 124100, 11681, 172784, 213832, 207129, 12321, 139697]

def B1495 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1495 : coverage (radices P1495.kinds) P1495.rules W1495 ||| exceptions B1495 = Slice.ones (radices P1495.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_0: 1 marks, 3 runs, 235298 normalized boundary assignments -/
def P1496 : Stencil := ⟨[], [(3, 0), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(4, 1)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(1, 3), (4, 2), (5, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1496 : List ℕ := [207257, 86707, 144686, 181106, 99877, 59485, 103660, 170326, 79078, 23569, 158093, 199691, 50475, 139957, 218499, 213707, 71774, 178502, 175152, 214411, 108320, 35923, 191378, 83251, 68262, 13026, 211969, 86771, 109088, 10593, 132877, 105536, 109216, 52331, 116224, 170640]

def B1496 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1496 : coverage (radices P1496.kinds) P1496.rules W1496 ||| exceptions B1496 = Slice.ones (radices P1496.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_0: 2 marks, 3 runs, 3294172 normalized boundary assignments -/
def P1497 : Stencil := ⟨[], [(3, 0), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(3, 0), (4, 1)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(1, 3), (4, 2), (5, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1497 : List ℕ := [23569, 103660, 176962, 68262, 141109, 52331, 91548, 132877, 15393, 181106, 219521, 27146, 124100, 35923, 72350, 45802, 10337, 153969, 146350, 91932, 21780, 34325, 89331, 207257, 25226, 120644, 191362, 80550, 212161, 5396, 183218, 199691, 157453, 104300, 166422, 202840, 217153, 42845, 22036, 142577, 51882, 14433, 68835, 86195, 107168, 133646, 17034, 189250, 60314, 116008, 146665, 107173, 214411, 170064, 143657, 176834, 87924, 135278, 86707, 21716, 219457, 154737, 211329, 71452, 142449, 100133, 124292, 47786, 214280, 57434, 174768, 68643, 180530, 132941, 170320, 25996, 13154, 10657, 100141, 170070, 214408, 205528, 142377, 120004, 132661, 115328]

def B1497 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1497 : coverage (radices P1497.kinds) P1497.rules W1497 ||| exceptions B1497 = Slice.ones (radices P1497.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_0: 1 marks, 3 runs, 235298 normalized boundary assignments -/
def P1498 : Stencil := ⟨[], [(3, 0), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(0, 4)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(4, 1), (5, 1), (3, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1498 : List ℕ := [10513, 52042, 156277, 169134, 85411, 71380, 108829, 146278, 59085, 54443, 213619, 89491, 178718, 104268, 4252, 220203, 1156, 122908, 10497, 124469, 16994, 5260, 137542, 177198, 213571, 59125, 220179, 16498, 79118, 142753, 49522, 187016]

def B1498 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1498 : coverage (radices P1498.kinds) P1498.rules W1498 ||| exceptions B1498 = Slice.ones (radices P1498.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_0: 2 marks, 3 runs, 3294172 normalized boundary assignments -/
def P1499 : Stencil := ⟨[], [(3, 0), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(3, 0), (0, 4)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(4, 1), (5, 1), (3, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1499 : List ℕ := [16994, 89491, 47962, 91892, 5260, 142753, 14593, 52042, 155049, 71380, 10513, 59085, 146278, 25154, 119852, 178718, 99588, 145753, 164482, 217137, 213616, 108309, 220203, 216163, 21636, 170638, 124469, 58098, 198721, 169128, 176170, 108824, 122908, 199763, 138086, 42701, 100109, 85411, 154001, 166566, 70892, 153985, 25202, 91332, 44243, 50034, 146270, 89515, 190986, 59125, 45922, 84902, 133710, 85395, 120372, 125468, 215129, 45890, 14617, 107820, 1284, 212009, 68899, 208081, 22196, 133734, 118812, 100117, 197187, 138062, 219153, 78110, 158817, 131182, 164998, 39562, 186000, 2113, 87427, 177686, 122909, 189440]

def B1499 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1499 : coverage (radices P1499.kinds) P1499.rules W1499 ||| exceptions B1499 = Slice.ones (radices P1499.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_0: 1 marks, 3 runs, 235298 normalized boundary assignments -/
def P1500 : Stencil := ⟨[], [(3, 0), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(5, 0)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(4, 1), (5, 1), (3, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1500 : List ℕ := [208921, 169134, 52042, 91892, 142753, 100613, 213619, 118828, 47962, 71380, 165006, 108829, 155025, 197187, 188466, 50018, 155049, 91340, 108309, 166566, 104268, 87428, 141713, 176642, 170142, 183202, 57586, 124468, 118812]

def B1500 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1500 : coverage (radices P1500.kinds) P1500.rules W1500 ||| exceptions B1500 = Slice.ones (radices P1500.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_0: 2 marks, 3 runs, 3294172 normalized boundary assignments -/
def P1501 : Stencil := ⟨[], [(3, 0), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(3, 0), (5, 0)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(4, 1), (5, 1), (3, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1501 : List ℕ := [16994, 71380, 47962, 155049, 14593, 59085, 5260, 146278, 221810, 89491, 185516, 142753, 112921, 52042, 91892, 42709, 10513, 220203, 25154, 85411, 170638, 124469, 178718, 21636, 216163, 108309, 138062, 176170, 197187, 217137, 66822, 122908, 183202, 104268, 208081, 133189, 131653, 33411, 54443, 169128, 80158, 105304, 148082, 218673, 141713, 75509, 123908, 76057, 35987, 50018, 67349, 166566, 38124, 179242, 219137, 216171, 50034, 186769, 150955, 206541, 111458, 6798, 91340, 10497, 70892, 125468, 197699, 23721, 169132, 119812, 67846, 3171, 214080, 76056, 4772, 131683]

def B1501 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1501 : coverage (radices P1501.kinds) P1501.rules W1501 ||| exceptions B1501 = Slice.ones (radices P1501.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_0: 1 marks, 3 runs, 235298 normalized boundary assignments -/
def P1502 : Stencil := ⟨[], [(3, 0), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(4, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(4, 1), (5, 1), (3, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1502 : List ℕ := [89491, 59085, 146278, 202480, 10513, 33931, 175528, 118828, 16994, 105304, 67862, 208921, 131685, 117592, 5260, 183720, 156277, 188466, 54443, 42709, 208096, 170134, 52042, 108336, 71380, 85411, 139697, 26188, 220177, 138062, 176802, 22673, 104264, 103952]

def B1502 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1502 : coverage (radices P1502.kinds) P1502.rules W1502 ||| exceptions B1502 = Slice.ones (radices P1502.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_0: 2 marks, 3 runs, 3294172 normalized boundary assignments -/
def P1503 : Stencil := ⟨[], [(3, 0), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(3, 0), (4, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(4, 1), (5, 1), (3, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1503 : List ℕ := [10513, 52042, 91892, 155049, 21636, 142753, 47962, 71380, 16994, 5260, 14593, 59085, 146278, 124468, 89491, 220201, 42709, 138062, 85411, 178714, 25154, 141721, 197187, 50034, 197699, 100117, 70892, 122908, 34445, 133734, 164998, 104268, 208081, 166022, 120108, 189106, 145753, 183202, 216171, 217137, 100613, 25202, 108341, 21676, 216163, 14617, 176170, 170638, 179242, 170654, 141713, 125468, 208097, 71372, 124164, 218673, 85395, 183178, 50018, 157557, 141401, 19018, 100109, 201928, 176802, 176642, 58098, 10497, 5252, 146334, 219137, 199763, 99077, 87988, 211009, 22681, 152641]

def B1503 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1503 : coverage (radices P1503.kinds) P1503.rules W1503 ||| exceptions B1503 = Slice.ones (radices P1503.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_0: 1 marks, 3 runs, 235298 normalized boundary assignments -/
def P1504 : Stencil := ⟨[], [(3, 0), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(5, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(4, 1), (5, 1), (3, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1504 : List ℕ := [89491, 59085, 105304, 16994, 10513, 146278, 175528, 54443, 118828, 206576, 5260, 67862, 208921, 33931, 156277, 71380, 52042, 155041, 108829, 183696, 188466, 131685, 117592, 216168, 107301, 8489, 169648, 216160, 47962, 26196, 170134, 141713, 144718]

def B1504 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1504 : coverage (radices P1504.kinds) P1504.rules W1504 ||| exceptions B1504 = Slice.ones (radices P1504.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_0: 2 marks, 3 runs, 3294172 normalized boundary assignments -/
def P1505 : Stencil := ⟨[], [(3, 0), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(3, 0), (5, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(4, 1), (5, 1), (3, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1505 : List ℕ := [10513, 59085, 155049, 16994, 138062, 21636, 89491, 47962, 124468, 71380, 146278, 5260, 178714, 142753, 197187, 217137, 108309, 14593, 56491, 181170, 207065, 85411, 25154, 170638, 91892, 104268, 122908, 169128, 52042, 58098, 68883, 183202, 210969, 197699, 100613, 176170, 34453, 157301, 208081, 218673, 87468, 145753, 105304, 166022, 42701, 133734, 216171, 141713, 108341, 123908, 179242, 50018, 68390, 216163, 168110, 174480, 119852, 132685, 188930, 103596, 201928, 131685, 53939, 124428, 80158, 177454, 116824, 209921, 219281, 205616, 197707, 87988, 207105, 209201, 125468, 173808, 170142, 104768, 182154, 105112, 207057, 9473]

def B1505 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1505 : coverage (radices P1505.kinds) P1505.rules W1505 ||| exceptions B1505 = Slice.ones (radices P1505.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_0: 1 marks, 3 runs, 235298 normalized boundary assignments -/
def P1506 : Stencil := ⟨[], [(3, 0), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(3, 0)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(4, 1), (5, 1), (4, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1506 : List ℕ := [14401, 87468, 142433, 47770, 191370, 99853, 71444, 124468, 17058, 220201, 208081, 80798, 138126, 120660, 58098, 21764, 85219, 170510, 91524, 211033, 23657, 141713, 68819, 42829, 182818, 180914, 5388, 34637, 91564, 146342, 216171, 191002, 21804, 120372, 25218, 12978, 108053, 206929, 103988, 153937, 45762, 153921, 11369, 153985]

def B1506 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1506 : coverage (radices P1506.kinds) P1506.rules W1506 ||| exceptions B1506 = Slice.ones (radices P1506.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_0: 2 marks, 3 runs, 3294172 normalized boundary assignments -/
def P1507 : Stencil := ⟨[], [(3, 0), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(3, 0), (0, 4)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(4, 1), (5, 1), (4, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1507 : List ℕ := [124468, 51850, 10321, 47770, 212193, 220203, 166438, 191370, 71444, 85219, 191386, 104268, 153937, 80798, 642, 25860, 87468, 150438, 166414, 211033, 153921, 42837, 99853, 70860, 45762, 199699, 87860, 23657, 58098, 208097, 178726, 170638, 108053, 216171, 134054, 17058, 91564, 89299, 108341, 157557, 135278, 202840, 2113, 124685, 45810, 116008, 82227, 1284, 172720, 41117, 120660, 91524, 100117, 207889, 25266, 216099, 212201, 141657, 49890, 178718, 72606, 45922, 21804, 4188, 141649, 91340, 214576, 170510, 75540, 204913, 182818, 201928, 199715, 103956, 153945, 15465, 71052, 199889, 120692, 44259, 174750, 173480, 24692, 124725, 22593, 16682, 12930, 157789, 6812, 49906, 145753, 71084, 53419, 17026, 39562, 196723, 99852, 58082, 182794, 108040, 150625, 5908, 59717, 33458, 177718, 12378]

def B1507 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1507 : coverage (radices P1507.kinds) P1507.rules W1507 ||| exceptions B1507 = Slice.ones (radices P1507.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_0: 1 marks, 3 runs, 235298 normalized boundary assignments -/
def P1508 : Stencil := ⟨[], [(3, 0), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(5, 0)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(4, 1), (5, 1), (4, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1508 : List ℕ := [204913, 50018, 176298, 124468, 165254, 120660, 208985, 70860, 191370, 99853, 183202, 208081, 151657, 99141, 108893, 58098, 212193, 87828, 90396, 197315, 141713, 45210, 177582, 216163, 102700, 60042, 176770, 217201, 169390, 166414, 38728, 38732, 99861, 217843, 151665, 45698, 139353, 90420, 58082, 107381]

def B1508 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1508 : coverage (radices P1508.kinds) P1508.rules W1508 ||| exceptions B1508 = Slice.ones (radices P1508.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_0: 2 marks, 3 runs, 3294172 normalized boundary assignments -/
def P1509 : Stencil := ⟨[], [(3, 0), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(3, 0), (5, 0)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(4, 1), (5, 1), (4, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1509 : List ℕ := [99853, 85219, 170638, 191386, 120692, 141713, 47770, 14401, 220201, 68819, 17058, 208081, 134054, 91956, 120660, 39566, 187435, 157557, 80798, 146529, 22593, 104268, 108309, 25218, 216171, 70860, 199699, 191370, 211033, 87468, 176770, 142433, 146342, 21804, 209650, 103724, 113182, 121177, 34637, 25860, 180914, 60042, 150635, 216099, 189868, 5908, 56555, 222773, 45762, 22324, 141133, 72606, 166438, 153681, 10321, 113705, 153921, 41117, 172720, 50018, 75541, 103956, 5388, 91332, 183202, 68835, 125466, 89299, 146537, 18186, 116528, 206937, 212201, 115976, 50379, 222772, 42829, 68510, 58098, 183178, 189972, 219201, 135278, 201928, 190004, 115570, 113177, 181768, 208986, 200820]

def B1509 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1509 : coverage (radices P1509.kinds) P1509.rules W1509 ||| exceptions B1509 = Slice.ones (radices P1509.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_0: 2 marks, 3 runs, 3294172 normalized boundary assignments -/
def P1510 : Stencil := ⟨[], [(3, 0), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(3, 0), (1, 3)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(4, 1), (5, 1), (4, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1510 : List ℕ := [10321, 59213, 47770, 199715, 154729, 14401, 183202, 42837, 120692, 68819, 191386, 170638, 212201, 34637, 91956, 21764, 5388, 50018, 89299, 25218, 141721, 58098, 99845, 216163, 166438, 87468, 145753, 207889, 12930, 124164, 87828, 22593, 103724, 71052, 180914, 142433, 104268, 12962, 166406, 14425, 80798, 60042, 216171, 141649, 100109, 104276, 134054, 183178, 25266, 199683, 109080, 41133, 157557, 106781, 138150, 218673, 171048, 219217, 16682, 213107, 124204, 56555, 45810, 115976, 180898, 135262, 85203, 146342, 26388, 168110, 42829, 219225, 22324, 181672, 146529, 27290, 170526, 174480, 154721, 153937, 19082, 70852, 85227, 108053, 206913, 15465, 191026, 199195, 19106, 212185, 70860, 123740, 91940, 218353, 141713, 104792, 21772, 176770, 169480, 178602, 21804, 175144, 216083, 135286, 105512, 173480, 143457, 20593, 22609]

def B1510 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1510 : coverage (radices P1510.kinds) P1510.rules W1510 ||| exceptions B1510 = Slice.ones (radices P1510.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_0: 1 marks, 3 runs, 235298 normalized boundary assignments -/
def P1511 : Stencil := ⟨[], [(3, 0), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(3, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(4, 1), (5, 1), (4, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1511 : List ℕ := [153937, 212193, 191370, 102684, 45794, 183200, 206384, 120660, 91532, 51850, 203856, 104984, 183336, 189106, 8361, 146529, 87828, 204913, 45210, 124428, 82659, 90420, 208104, 120172, 137302, 16666, 170648, 131941, 68819, 59213, 140133, 117528, 220201, 202288, 16490, 109584, 33995, 220193, 211033, 116552, 60042, 108336, 214536, 57586]

def B1511 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1511 : coverage (radices P1511.kinds) P1511.rules W1511 ||| exceptions B1511 = Slice.ones (radices P1511.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_0: 2 marks, 3 runs, 3294172 normalized boundary assignments -/
def P1512 : Stencil := ⟨[], [(3, 0), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(3, 0), (3, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(4, 1), (5, 1), (4, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1512 : List ℕ := [10321, 178714, 120692, 50018, 99853, 170638, 25860, 68819, 183202, 211161, 56555, 42837, 189106, 216163, 87828, 70860, 153921, 91956, 220201, 47770, 166438, 91524, 146537, 51850, 104268, 45762, 141721, 71444, 208081, 189362, 80798, 22593, 120108, 157557, 42637, 137830, 154729, 199715, 108053, 12930, 60058, 166414, 142433, 103788, 211033, 141713, 17186, 5196, 45794, 213107, 218673, 91532, 99861, 212193, 170654, 191370, 85267, 181672, 168110, 120172, 132949, 22324, 58050, 104792, 102684, 68518, 145793, 220177, 124428, 146529, 17154, 205552, 199699, 5188, 19210, 108373, 208097, 34445, 41141, 183328, 207913, 19234, 104276, 14417, 5772, 115568, 182682, 66758, 169000, 152905, 83211]

def B1512 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1512 : coverage (radices P1512.kinds) P1512.rules W1512 ||| exceptions B1512 = Slice.ones (radices P1512.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_0: 1 marks, 3 runs, 235298 normalized boundary assignments -/
def P1513 : Stencil := ⟨[], [(3, 0), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(5, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(4, 1), (5, 1), (4, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1513 : List ℕ := [153937, 212193, 191370, 102684, 45794, 117272, 60042, 180394, 120660, 202288, 10321, 91532, 175144, 146529, 87828, 204913, 104264, 146342, 178714, 8369, 203856, 116488, 124468, 42837, 85091, 138150, 220201, 68819, 183200, 34637, 104304, 41653, 4212, 206384, 8361, 89299, 49306, 105512, 183336, 156533, 183400, 220393, 20777, 70924, 109216]

def B1513 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1513 : coverage (radices P1513.kinds) P1513.rules W1513 ||| exceptions B1513 = Slice.ones (radices P1513.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_0: 2 marks, 3 runs, 3294172 normalized boundary assignments -/
def P1514 : Stencil := ⟨[], [(3, 0), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(3, 0), (5, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(4, 1), (5, 1), (4, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1514 : List ℕ := [14401, 87468, 142433, 47770, 157557, 208081, 99853, 17058, 170638, 191386, 21764, 85219, 120660, 91956, 220201, 70860, 146342, 71444, 34637, 166438, 104268, 25218, 211033, 141713, 23657, 183178, 199699, 108341, 45762, 189106, 153921, 108309, 216099, 216171, 146537, 80798, 134054, 25860, 87860, 60042, 70892, 183202, 56555, 190986, 21804, 22593, 50034, 208097, 71188, 108053, 138142, 51850, 12978, 60314, 170526, 5388, 146465, 120692, 52435, 27274, 212201, 71508, 10329, 68627, 135278, 181672, 153945, 47754, 68843, 58098, 87428, 180914, 124204, 199779, 10577, 145497, 15002, 12994, 219225, 22873, 213107, 104536, 146665, 42869, 201392, 66819, 142569, 173312, 57986]

def B1514 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1514 : coverage (radices P1514.kinds) P1514.rules W1514 ||| exceptions B1514 = Slice.ones (radices P1514.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

end Seven.GateG1
