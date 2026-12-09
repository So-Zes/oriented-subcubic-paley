module

public import Draft.Core.GateRowsData.Suffix011112
public import Draft.Core.GateRowsData.Suffix011121
public import Draft.Core.GateRowsData.Suffix011211
public import Draft.Core.GateRowsData.Suffix01211
public import Draft.Core.GateRowsData.Suffix012111
public import Draft.Core.GateRowsData.Suffix01212
public import Draft.Core.GateRowsData.Suffix01221
public import Draft.Core.GateRowsData.Suffix021111
public import Draft.Core.GateRowsData.Suffix02112
public import Draft.Core.GateRowsData.Suffix02121
public import Draft.Core.GateRowsData.Suffix111111
public import Draft.Core.GateRowsData.cubeModes
public import Draft.Core.GateBlockSpan

@[expose] public section

/-! # Checked boundary blocks for the cube elementary gate -/

namespace Seven.GateBits.cubeRows4

def input0 : Chunk := ⟨0,
      wordBlock 24 24 0x74081686dcb197639d976c8d989a6ea12cb1a12d30c09698c5b6a10528e10a43330a438a10946e1095542ed4132ed55459b82659b8e67408267408a597620d97638db80456cc020d⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified0 : cubeModes.m14148.check models[7]! input0 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix02112.fits (by decide +kernel)

def input1 : Chunk := ⟨0,
      wordBlock 24 23 0x4e382e534658534d4b620a6e869cb0869d5498e21da10466a10d33c08313c0869dcc32160518980518e60a23300a238d10c5532eb41659e8257458a197520bb86454cc330a⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified1 : cubeModes.m216648.check models[7]! input1 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix02121.fits (by decide +kernel)

def input2 : Chunk := ⟨0,
      wordBlock 24 24 0x35579c4e3d0a4e3d71534658534d4b62088d620a6e869ad6869cb097538498eaeaa10466a10d33b86425c08313cc32160518980a238d10c5532eb41659e8257458a197520bcc330a⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified2 : cubeModes.m41688.check models[7]! input2 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix02112.fits (by decide +kernel)

def input3 : Chunk := ⟨0,
      wordBlock 24 40 0x622a68622b28729a5676082e76088d86bd71875d4b94821694e21d94e39497221d97239d98821d9a9216a11cb0a11d30a32c8da34d0ba86d0ab83466b90433b91470c0c313c0c698c19666c436a1cc5213cc821dcc83130558e10a330a10e45410e5542ec4132ec5535998267468a597238db83456cc530b⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified3 : cubeModes.m197694.check models[7]! input3 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix021111.fits (by decide +kernel)

def input4 : Chunk := ⟨0,
      wordBlock 24 40 0x62288d622a68622b28706a5476082e76088d86bad686bd71875d4b94821697221d988a6e9a9ad69ab216a11cb0a34d0ba86d0aab4d0bb83466b90433b90466c0c313c0c658c0c698c1a6a5cc5213cc8216cc821dccc313ccc3180558e10a338a10e5542ec5535998e67468a597220d97238db83416cc530b⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified4 : cubeModes.m79596.check models[7]! input4 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix021111.fits (by decide +kernel)

def input5 : Chunk := ⟨0,
      wordBlock 24 25 0x29ab284e3d7153465853478a620a6e869cb0869d5497538497539c98eaeaa10466a10d33b86425cc32160518980518e60a23300a238d10c46810c5532eb41659e8257458a1b86454cc330a⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified5 : cubeModes.m40230.check models[7]! input5 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix02112.fits (by decide +kernel)

def input6 : Chunk := ⟨0,
      wordBlock 24 37 0x53579c622b28729a5674688d7628a886bd71872c8d875d4b94821694e21d988a6e988aee9a92169abad6a11466a11cb0a11d30a34d0bab4d0bb90433c1a6a5c456a1c5a6a5cc5213cc821d0558e10a330a0a338a10e5542ec4135998265998e67468257468a597238db83456cc530b⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified6 : cubeModes.m184572.check models[7]! input6 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix021111.fits (by decide +kernel)

def input7 : Chunk := ⟨0,
      wordBlock 24 37 0x4e0d3374688d76088d7628a886bad686bcb186bd7194821d94e21d97221d97239d98821d988a6e9a92169a9a56a11466a11cb0a32c8da34d0bab4d0bb83466b90433b90466b91470c0c313c0c698c19666c1a6a5c456a1cc5313cc821dcc8313ccc2130a338a2ec413b83416cc520b⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified7 : cubeModes.m27108.check models[7]! input7 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix021111.fits (by decide +kernel)

def input8 : Chunk := ⟨0,
      wordBlock 24 25 0x97238db83456cc520b06247008c8a81113182d5ae135057335a54135a5614e08ee4f48c2535d0b705b1386ba5694ed5498839d9a93949ab382a11426a3440ba86c8dc1922608e89d115333⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified8 : cubeModes.m8154.check models[7]! input8 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix02121.fits (by decide +kernel)

def input9 : Chunk := ⟨0,
      wordBlock 24 23 0x53478a620a6e74580b869cb097539c98ea54a10466a10d33b86425c0869dcc32160518980518e60a23300a238d10c46810c5532eb41659e8257458a197520bb86454cc330a⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified9 : cubeModes.m39744.check models[7]! input9 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix02112.fits (by decide +kernel)

def input10 : Chunk := ⟨0,
      wordBlock 24 60 0x990233991ae6999226999ae69abc569abcd69b5a5ca1aca5a3289da8358da8e0eaa8ed2aa9619daa30f1ab450bab48c2b83c66b8846eb91c26b91c66b91ce6ba042ebb1444bb5444c0c713c0c89dc1e302c29333c438d6c4e0eac55173c5a361c5a881c62171c636b1cc5754ccc12accc753cd0173cd9226cde225ce03333506b135a42e4e0d2a4f481d705a667291737468137601aa988a5c9a9233a86d13ab419db8340db900f1c4368dc5a0eecc5226cc815c ++
      wordBlock 24 5 0x96e23397278d972b9d974382988cee⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified10 : cubeModes.m87732.check models[7]! input10 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input11 : Chunk := ⟨1,
      wordBlock 24 60 0x9743829abc169abcd69ac2339b1a5c9b4a589b5a58a1ad28a3289da34058a85d13a863a5a8658da950f1aa31aaab4118ab450bb83816b91670b91c26ba30eeba346ec0ca58c116b0c22670c226b1c29330c438d6c43ae6c45ae1c4b0eec4e15cc55173c5a0a8c630eec6b6b0cc5361cc540bcc5813ccc753cccb18cde225cec23305589806254b08c8d60a333010e4681113a52d5b182ec5415998c25a3670622b0b62c88194eca8972384a11ca5c0c656c19302 ++
      wordBlock 24 3 0x95eca896c233972a1d⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified11 : cubeModes.m87732.check models[7]! input11 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input12 : Chunk := ⟨0,
      wordBlock 24 33 0x2d53332ec33335a3a535e22535e3a54f540b53554b59946e5a346e62965670678d72965672979474678d7626b176278d86b8d694e89d97281d97289d9a98169ab816a34b0ba83ae6ab4b0bb83a66b91a66c0cd2ac1aca5c45d53c5ad61cccd2acccd53⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified12 : cubeModes.m30870.check models[7]! input12 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011211.fits (by decide +kernel)

def input13 : Chunk := ⟨0,
      wordBlock 24 37 0x71119c71517374e19d74e81d85aae195a22595e22595e3a595eca5983a66983ae6991226991a66991ae6999a66a1aca5a8c0eaa8cd2aa8e19daa30eeba342eba346ec226b1c630eecd5233cec1730438d604554b0863a510554b1063a5619a6661a881a29444a2cd13aacd13c34302⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified13 : cubeModes.m125640.check models[7]! input13 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011112.fits (by decide +kernel)

def input14 : Chunk := ⟨0,
      wordBlock 24 60 0x999a669a9cd69a9d139ab2f19ab6569abc169b0acaa8358da86d53a8e0eaa8ed2aa9319da9619daa30f1ab44caab458db83ce6b91233b91ce6b9946eba046ebb0444c0c89dc19384c226b1c29333c29656c2c333c45226c45794c4d0eec55173c5a3a5c5a8c1c5d0eec63171c636b1c6b0f1cc5754ccc753cd0333cdc302cdd226ce02333506b135a42e4e0d2a4f481d705a667291737468137601aa9a9233a86d13ab419db8340db900f1c4368dcc5226cc815c ++
      wordBlock 24 7 0x96e23397278d972a9d972b9d988d54991ae6999226⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified14 : cubeModes.m68778.check models[7]! input14 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input15 : Chunk := ⟨1,
      wordBlock 24 57 0x95e3a595eca897278d972b189ab6709abc169abcd69b1aca9b3a58a34898a8ed28a9619daa3d2aab4118ab450bab478aab48c2b83816b83c66b83ce6b91c26b9946eba342ec0ca58c29330c43226c4a15cc5a3a5c5a544c5aae1c630eec6b6b0cc5361cc540bcc5813ccc1aacd5173cd5233cec23305589806254b08c8d60a333010e4681113a52d5b182ec5415998c25a3670622b0b62c88194eca8972384a11ca5a32444c0c656c19302⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified15 : cubeModes.m68778.check models[7]! input15 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input16 : Chunk := ⟨0,
      wordBlock 24 29 0x2ac3822ec33335e22535e3a54f540b4f554b51954459942e59946e5a342e6226b162965670678d72965686b8d68728c194e81d97289d9ab8169ab8d6a34b0ba83ae6ab4b0bb91a66c1aca5c45d53c5aca5cccd2acccd53⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified16 : cubeModes.m11916.check models[7]! input16 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011121.fits (by decide +kernel)

def input17 : Chunk := ⟨0,
      wordBlock 24 25 0xcf460bcf570b0438d606248d0863a508c91310554b1112662ab6d635a4814f490251eda5619a66705b4b75a881875b4b9a9244a2cd13a3248da86da5ba9444c34302c436d6c7268dcf4302⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified17 : cubeModes.m138276.check models[7]! input17 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix01212.fits (by decide +kernel)

def input18 : Chunk := ⟨0,
      wordBlock 24 12 0x2ab6d635a4814f490251eda562c913705b4b875b4b9a9244a3248da86da5c19266c436d6⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified18 : cubeModes.m66105.check models[7]! input18 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix01211.fits (by decide +kernel)

def input19 : Chunk := ⟨0,
      wordBlock 24 32 0x72999494ea9d94eb9d9722819abc16a83ce6ab44cab83c66b9105cb91c26b91ce6c0c12ac1906ec45753c5a2e1c5a361ccc12accc61306248d08c9131112662ab6d635a4814f490251eda562c913705b4b875b4b9a9244a3248da86da5c19266⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified19 : cubeModes.m243252.check models[7]! input19 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix012111.fits (by decide +kernel)

def input20 : Chunk := ⟨0,
      wordBlock 24 24 0xc29244c72341cf560bcf574b06248d0838d608c91310554b1063a51112662ab6d635a48151eda562c913705b4b719a6675a881875b4b9a9244a3248da86da5aacd13c436d6cf4302⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified20 : cubeModes.m125154.check models[7]! input20 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix01212.fits (by decide +kernel)

def input21 : Chunk := ⟨0,
      wordBlock 24 32 0x762a8d762b8d9a9c16ab44caab450bb83c26b91c26b91ce6c0c12ac1906ec432e6c5a2e1cc5613cc5713ccc12accc613ccc75306248d08c9131112662ab6d635a4814f490251eda562c913705b4b875b4b9a9244a3248da86da5c19266c436d6⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified21 : cubeModes.m85788.check models[7]! input21 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix012111.fits (by decide +kernel)

def input22 : Chunk := ⟨0,
      wordBlock 24 21 0x29bae62ab6d63526b14e4d2a51eda553678d624b0b62c913705b4b72d17386dd53875b4b989a5ca12ca5a3248da86da5ab619dc09656c19266c436d6c5b0ee⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified22 : cubeModes.m72666.check models[7]! input22 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix01221.fits (by decide +kernel)

def input23 : Chunk := ⟨0,
      wordBlock 24 35 0x62c1337299547620b1872a9d94ea1d94ea9d9a9c169abc56a1105ca3209dab44caab450bb91ce6c0c713c1906ec5a2a5c5a2e1c5a361ccc12accc61306248d08c9131112662ab6d635a4814f490251eda562c913705b4b875b4b9a9244a3248da86da5c19266c436d6⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified23 : cubeModes.m81414.check models[7]! input23 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix012111.fits (by decide +kernel)

def input24 : Chunk := ⟨0,
      wordBlock 24 32 0x5a3c6e706ba572985694ea1d9722819a9cd69abc56a3209dab44cab83c66b9105cc0c12ac1906ec45753c5a2a5c5a2e1c5a361ccc61306248d08c9131112662ab6d635a4814f490251eda562c913705b4b875b4b9a9244a86da5c19266c436d6⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified24 : cubeModes.m186390.check models[7]! input24 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix012111.fits (by decide +kernel)

def input25 : Chunk := ⟨0,
      wordBlock 24 35 0x746ba5762b8d94eb9d972281972a1d9abc16a3209da8658dab44caab458ab83c26b83ce6b9105cb91ce6c1906ec432e6c5a2e1c5a361cc5613cc5713ccc12a06248d08c9131112662ab6d635a4814f490251eda562c913705b4b875b4b9a9244a86da5c19266c436d6⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified25 : cubeModes.m68292.check models[7]! input25 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix012111.fits (by decide +kernel)

def input26 : Chunk := ⟨0,
      wordBlock 24 33 0xa34ee10e99d115373762b8d94ea9d972b9d9a9c169abcd6a1105cab44caab450bb83c26c432e6c5a2e1cc5613cc5713ccc12accc75306248d08c9131112662ab6d635a4814f490251eda562c913705b4b875b4b9a9244a3248da86da5c19266c436d6⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified26 : cubeModes.m28926.check models[7]! input26 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix012111.fits (by decide +kernel)

def input27 : Chunk := ⟨0,
      wordBlock 24 22 0x29bae62ab6d63526b135a4814e4d2a4f490251eda553678d624b0b62c913705b4b72d17386dd53875b4b9a9244a12ca5a3248da86da5ab619dc09656c19266c5b0ee⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified27 : cubeModes.m15804.check models[7]! input27 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix01212.fits (by decide +kernel)

def input28 : Chunk := ⟨0,
      wordBlock 24 25 0xc722c1cd5033cf560bcf574b06248d08c91310554b1112662ab6d635a4814f490251eda5705b4b719a6675a881875b4ba2cd13a86da5aacd13ba9444c19266c3268dc34302c436d6cf4302⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified28 : cubeModes.m119322.check models[7]! input28 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix01212.fits (by decide +kernel)

def input29 : Chunk := ⟨0,
      wordBlock 24 32 0x94eb9d972b9d9abc16ab450bab458ab83c26b83c66b83ce6b9105cb91ce6c0c713c1906ec432e6c5a2a5c5a2e1c5a361cc5613cc5753ccc61306248d08c9131112662ab6d635a4814f490251eda562c913705b4b875b4b9a9244a3248da86da5⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified29 : cubeModes.m66834.check models[7]! input29 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix012111.fits (by decide +kernel)

def groups : List ChunkGroup := [⟨cubeModes.m14148,[input0]⟩,⟨cubeModes.m216648,[input1]⟩,⟨cubeModes.m41688,[input2]⟩,⟨cubeModes.m197694,[input3]⟩,⟨cubeModes.m79596,[input4]⟩,⟨cubeModes.m40230,[input5]⟩,⟨cubeModes.m184572,[input6]⟩,⟨cubeModes.m27108,[input7]⟩,⟨cubeModes.m8154,[input8]⟩,⟨cubeModes.m39744,[input9]⟩,⟨cubeModes.m87732,[input10]⟩,⟨cubeModes.m87732,[input11]⟩,⟨cubeModes.m30870,[input12]⟩,⟨cubeModes.m125640,[input13]⟩,⟨cubeModes.m68778,[input14]⟩,⟨cubeModes.m68778,[input15]⟩,⟨cubeModes.m11916,[input16]⟩,⟨cubeModes.m138276,[input17]⟩,⟨cubeModes.m66105,[input18]⟩,⟨cubeModes.m243252,[input19]⟩,⟨cubeModes.m125154,[input20]⟩,⟨cubeModes.m85788,[input21]⟩,⟨cubeModes.m72666,[input22]⟩,⟨cubeModes.m81414,[input23]⟩,⟨cubeModes.m186390,[input24]⟩,⟨cubeModes.m68292,[input25]⟩,⟨cubeModes.m28926,[input26]⟩,⟨cubeModes.m15804,[input27]⟩,⟨cubeModes.m119322,[input28]⟩,⟨cubeModes.m66834,[input29]⟩]

theorem checked : groups.all (fun g => g.check models[7]!) = true := by
  simp [groups,ChunkGroup.check,verified0,verified1,verified2,verified3,verified4,verified5,verified6,verified7,verified8,verified9,verified10,verified11,verified12,verified13,verified14,verified15,verified16,verified17,verified18,verified19,verified20,verified21,verified22,verified23,verified24,verified25,verified26,verified27,verified28,verified29]

theorem span14148 : cubeModes.m14148.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input0 verified0)

theorem span216648 : cubeModes.m216648.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input1 verified1)

theorem span41688 : cubeModes.m41688.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input2 verified2)

theorem span197694 : cubeModes.m197694.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input3 verified3)

theorem span79596 : cubeModes.m79596.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input4 verified4)

theorem span40230 : cubeModes.m40230.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input5 verified5)

theorem span184572 : cubeModes.m184572.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input6 verified6)

theorem span27108 : cubeModes.m27108.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input7 verified7)

theorem span8154 : cubeModes.m8154.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input8 verified8)

theorem span39744 : cubeModes.m39744.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input9 verified9)

theorem span87732 : cubeModes.m87732.Span models[7]! 0 2 :=
  ((ModeRow.Span.leaf input10 verified10).append (ModeRow.Span.leaf input11 verified11))

theorem span30870 : cubeModes.m30870.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input12 verified12)

theorem span125640 : cubeModes.m125640.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input13 verified13)

theorem span68778 : cubeModes.m68778.Span models[7]! 0 2 :=
  ((ModeRow.Span.leaf input14 verified14).append (ModeRow.Span.leaf input15 verified15))

theorem span11916 : cubeModes.m11916.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input16 verified16)

theorem span138276 : cubeModes.m138276.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input17 verified17)

theorem span66105 : cubeModes.m66105.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input18 verified18)

theorem span243252 : cubeModes.m243252.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input19 verified19)

theorem span125154 : cubeModes.m125154.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input20 verified20)

theorem span85788 : cubeModes.m85788.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input21 verified21)

theorem span72666 : cubeModes.m72666.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input22 verified22)

theorem span81414 : cubeModes.m81414.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input23 verified23)

theorem span186390 : cubeModes.m186390.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input24 verified24)

theorem span68292 : cubeModes.m68292.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input25 verified25)

theorem span28926 : cubeModes.m28926.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input26 verified26)

theorem span15804 : cubeModes.m15804.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input27 verified27)

theorem span119322 : cubeModes.m119322.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input28 verified28)

theorem span66834 : cubeModes.m66834.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input29 verified29)

end Seven.GateBits.cubeRows4
