module

public import Draft.Core.GateRowsData.Suffix012111
public import Draft.Core.GateRowsData.Suffix01212
public import Draft.Core.GateRowsData.Suffix01221
public import Draft.Core.GateRowsData.Suffix02111
public import Draft.Core.GateRowsData.Suffix021111
public import Draft.Core.GateRowsData.Suffix02112
public import Draft.Core.GateRowsData.Suffix02121
public import Draft.Core.GateRowsData.Suffix02211
public import Draft.Core.GateRowsData.Suffix0222
public import Draft.Core.GateRowsData.cubeModes
public import Draft.Core.GateBlockSpan

@[expose] public section

/-! # Checked boundary blocks for the cube elementary gate -/

namespace Seven.GateBits.cubeRows26

def input0 : Chunk := ⟨0,
      wordBlock 24 18 0x9888d6b91a5cc0c654cccd2a06317311519d2ab33351e46e6296b162c65470578d706656a32b0aa34a5ca83b0bc19ca1c1ad2ac45ca5⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified0 : cubeModes.m10956.check models[7]! input0 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix01221.fits (by decide +kernel)

def input1 : Chunk := ⟨0,
      wordBlock 24 43 0x35eae64f578d634a5c7468d687568d972b0a9ab3339abd53a1ad2aa868d6b8354bb91ca1c4354bc63173cc53a5ccc65406254b1113a53506b14e0d2a622b0b729173988a5ca11ca5ab419dc0c656c5a0ee05589d08e8d60a333310e46e29eae653578d622b0a629881706a6686bd53a11ca1a34444a83d13c0c654c1a302c4568d⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified1 : cubeModes.m61986.check models[7]! input1 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix012111.fits (by decide +kernel)

def input2 : Chunk := ⟨0,
      wordBlock 24 50 0x9a92319ab233a86d26b910f1c0c694c43693cc81682296b122c44441988141ad2a6a3b0b71519d832302834a5c855ca5a45ca5a8e0eea9e0eeb1519dc43753c63173c6b173d0665606254b1113a53506b14e0d2a622b0b705a66729173988a5cab419dc5a0ee05589d06354b08e8d610e46e1153a529eae6622b0a629881706a6686bd53a11ca1a34444a83d13c0c654c1a302c4568d⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified2 : cubeModes.m236460.check models[7]! input2 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix012111.fits (by decide +kernel)

def input3 : Chunk := ⟨0,
      wordBlock 24 22 0x838d610554b1063a553578d622b0a719a6686bd53a11ca1a34444a83d13aacd13ba9444c0c654c4568dc7268d04354b0868d61053a561988171ea66a2c444c32302⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified3 : cubeModes.m118362.check models[7]! input3 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix01212.fits (by decide +kernel)

def input4 : Chunk := ⟨0,
      wordBlock 24 45 0x2abd1351ec6e62212a622d2a6290b162c85486b173875a9da110b1a116b1a3250aa3405ca868d6a8e0eec0c05cc0ca5cc192a1c1a12ac4354bc6317308c8d63506b14e0d2a62c881729173988a5ca11ca5a32444ab419dc0c656c5a0ee05589d0a333310e46e29eae653578d622b0a706a6686bd53a11ca1a34444a83d13c0c654c1a302c4568d⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified4 : cubeModes.m61500.check models[7]! input4 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix012111.fits (by decide +kernel)

def input5 : Chunk := ⟨0,
      wordBlock 24 39 0x6a3b0b7053a587568d8ab333a116b1a32d2aa45ca5a55ca5a868d6c0ca5cc4354bd06656d0e65606254b08c8d61113a53506b14e0d2a62c881729173988a5cab419dc5a0ee05589d06354b08e8d60a333310e46e29eae6622b0a629881706a6686bd53a11ca1a34444a83d13c0c654c1a302c4568d⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified5 : cubeModes.m179436.check models[7]! input5 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix012111.fits (by decide +kernel)

def input6 : Chunk := ⟨0,
      wordBlock 24 21 0xa333310e46e1153a52556b129eae649ed2a53578d622b0a6298816e017386bd5390ea5ca34444b46ca5b5019db50ca5c0c654c1a302c4568dd88656d990ee⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified6 : cubeModes.m354342.check models[7]! input6 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix01212.fits (by decide +kernel)

def input7 : Chunk := ⟨0,
      wordBlock 24 42 0x22c4442abb3341988151e66e634a5c6a3b0b832302875c9d8ab333a1ad2aa32d0aa45ca5a860e6c296b1c43153d0665606254b08c8d61113a53506b14e0d2a705a66729173988a5cab419dc5a0ee05589d06354b08e8d60a333310e46e1153a529eae6622b0a62988186bd53a11ca1a34444a83d13c0c654c1a302c4568d⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified7 : cubeModes.m236244.check models[7]! input7 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix012111.fits (by decide +kernel)

def input8 : Chunk := ⟨0,
      wordBlock 24 43 0x7053a5a32d02a55ca5a860e6a868d6b3519dc0ca5cc196a1c19881c43153c4354bd0e65606254b08c8d61113a53506b14e0d2a62c881729173988a5ca11ca5a32444ab419dc19302c5a0ee05589d06354b08e8d60a333310e46e1153a529eae653578d622b0a629881706a6686bd53a11ca1a34444a83d13c0c654c1a302c4568d⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified8 : cubeModes.m179382.check models[7]! input8 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix012111.fits (by decide +kernel)

def input9 : Chunk := ⟨0,
      wordBlock 24 27 0x28cb182ccb1834879634e6944d0d654d5d21511670591670862ca8962ca89a0acb9a3a4a28eb1c515671619a6661aa61719a6675e882863caaa29d14a2cd13aacd13bab441c3268dc3468ac7268dcf5304⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified9 : cubeModes.m301812.check models[7]! input9 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix02121.fits (by decide +kernel)

def input10 : Chunk := ⟨0,
      wordBlock 24 20 0x7601ae86bc96875adc948caea86d25b8344ab900f3b910dcc0c653c45694cc5321cc815d2d5b1c5a367162c882705a6194ecaaa32441a86d14c4368a⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified10 : cubeModes.m67803.check models[7]! input10 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix02111.fits (by decide +kernel)

def input11 : Chunk := ⟨0,
      wordBlock 24 37 0x8c8d30a33b110e46a1113a61153b129eb252ab7b12d0b252d5b212ec54251ed6a53564b5998c45a06735a364a622b0d6298946298967468947601ae7621b186bc96875adc948cae94ec94972381a11ca6a3444aa3444ba86d25b8344ab900f3c0c653c1a321c1a325cc5321cc815d⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified11 : cubeModes.m244950.check models[7]! input11 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix021111.fits (by decide +kernel)

def input12 : Chunk := ⟨0,
      wordBlock 24 30 0x2cc56a2ccb183487964d0d655916705918dc7191ae75a88175e1aa9623b1962ca89a0acbaac0f3ba9444bab0f1c7215dcf4302cf515c28eb1c51567161aa61719a6675e882863caaa29d14aacd13bab441c3468ac7268dcf5304⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified12 : cubeModes.m126852.check models[7]! input12 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix02112.fits (by decide +kernel)

def input13 : Chunk := ⟨0,
      wordBlock 24 35 0x2ab7b12d0b252ec54251ed6a53564b5a06735a364a622b0d629894705a4b706a4a7468947601ae7621b186bc96875acb875adc948cae94ec94972381a11ca6a3444aa83d21a86d25b8344ab900f3b910dcc1a321cc5321cc815dccc16a2d5b1c62c882a32441c19304⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified13 : cubeModes.m87486.check models[7]! input13 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix021111.fits (by decide +kernel)

def input14 : Chunk := ⟨0,
      wordBlock 24 24 0x62c882a32441a86d14c19304c4368a29bb213526b03527b14e4d284e4d6a53678a624b0a72d1b174089686dd54976382989a58a12d21ab60dcb8044bc0969405289d0a433310946e⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified14 : cubeModes.m192462.check models[7]! input14 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix02121.fits (by decide +kernel)

def input15 : Chunk := ⟨0,
      wordBlock 24 22 0xc19304c4368a3527b14e4d2853678a59b8c1624b0a72d1b174089686dd54976382989a58989adcab60dcc5b16acc032505289d0a433310946e624b0ba12ca5c09656⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified15 : cubeModes.m74364.check models[7]! input15 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix02121.fits (by decide +kernel)

def input16 : Chunk := ⟨0,
      wordBlock 24 24 0x729654ab4b0ac5aca129e3042d03332d533353544159946e5a046e62267162965672965674668a86b88287289d94889d94e89da11b1ca34b0bb83a61c0ccaac0cd13c5aca5cc5d13⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified16 : cubeModes.m188088.check models[7]! input16 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix02211.fits (by decide +kernel)

def input17 : Chunk := ⟨0,
      wordBlock 24 22 0x729654ab4b0ac5aca129e3042d53332ec33359946e5a046e62267172965674668a86b88294889d97289da11b1cab4b0bb83a61b83a66c0ccaac5aca5cc5d14cc8d13⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified17 : cubeModes.m69990.check models[7]! input17 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix02211.fits (by decide +kernel)

def input18 : Chunk := ⟨0,
      wordBlock 24 21 0x29e3042d53332ec33353544159946e5a346e62268d62965674668a76068d86b88294e89d97289da11b1ca34b0bb83a61b90a66c0cd13c1aca5cc5d14cc8d13⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified18 : cubeModes.m30624.check models[7]! input18 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix02211.fits (by decide +kernel)

def input19 : Chunk := ⟨0,
      wordBlock 24 15 0x53654a6246b086d8d49898dcc09d282ed3042ed33359b46e72d67174068d976882a12a61ab6b1cb80a66cc0d13⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified19 : cubeModes.m17502.check models[7]! input19 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix0222.fits (by decide +kernel)

def input20 : Chunk := ⟨0,
      wordBlock 24 29 0x4d0d654d5d215116705157b15916705918dc61ab257191ae71e1aa75a88175e1aa863cae9623b1962ca89a3a4aa29c96a2c442aab0f1c3464b28eb1c619a66719a6675e882863caaa2cd13bab441c3268dc7268dcf5304⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified20 : cubeModes.m125394.check models[7]! input20 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix02112.fits (by decide +kernel)

def input21 : Chunk := ⟨0,
      wordBlock 24 38 0x6356a08e8dc1153b129eb252ab7962ab7b151ed6551ed6a53564b622b0d629894706a4a7468947601ae7621b186bc96875acb875adca11ca6a3444aa86d25b8344ab900f3b910dcc0c653c1a321c45694cc5321cc815dccc16a2d5b1c5a367162c882705a6194ecaaa32441c19304c4368a⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified21 : cubeModes.m68532.check models[7]! input21 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix021111.fits (by decide +kernel)

def input22 : Chunk := ⟨0,
      wordBlock 24 24 0x3527b14e4d284e4d6a53664a53678a59b8c1624a4b624b0a72d1b174089686dc9486dd54976382989adca12ca1a12d25b8044bc09654c09696c5b16acc032505289d0a433310946e⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified22 : cubeModes.m16044.check models[7]! input22 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix02112.fits (by decide +kernel)

def input23 : Chunk := ⟨0,
      wordBlock 24 24 0x2ccb183487964d0d655916705918dc75a88175e1aa863d6a9623b1962ca89a0acbaac0f3bab0f1cf430228eb1c61aa61719a6675e882863caaaacd13bab441c3468ac7268dcf5304⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified23 : cubeModes.m124908.check models[7]! input23 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix02112.fits (by decide +kernel)

def input24 : Chunk := ⟨0,
      wordBlock 24 39 0x6254d08c8d30a333110e46a1113a61153b12ab7962ab7b12ec54251ed6551ed6a53564b5998c4622b0d6298946298967468947601ae86bc96875acb972381a3444aa86d25b900f3b910dcc0c653c1a321c1a325c45694cc815dccc16a2d5b1c5a3671705a6194ecaaa32441a86d14c19304c4368a⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified24 : cubeModes.m68046.check models[7]! input24 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix021111.fits (by decide +kernel)

def input25 : Chunk := ⟨0,
      wordBlock 24 25 0x3526b03526b14e4d2a53678a59b8c1624a4b72d1b174089686dc9486dd54976382989a58989a5ca12d21a12d25ab60dcb8044bc09694c09696c5b16acc032505289d0a433310946e624b0b⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified25 : cubeModes.m15558.check models[7]! input25 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix02112.fits (by decide +kernel)

def input26 : Chunk := ⟨0,
      wordBlock 24 18 0x53564b7601ae86bc96875acb875adc94ec94972381a11ca6b8344ab900f3cc5321cc815dccc16a2d5b1c5a367162c882a32441a86d14⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified26 : cubeModes.m236283.check models[7]! input26 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix02111.fits (by decide +kernel)

def input27 : Chunk := ⟨0,
      wordBlock 24 24 0xa32441c19304c4368a011330022331022468255adc26b69626b6b149ed2549ed2a4a37b14b478a6c5b2190ea5c90ed6a935a4bd8364a6c5b0b6e0b0bb46ca5b50ca5d83656d88656⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified27 : cubeModes.m413430.check models[7]! input27 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix02112.fits (by decide +kernel)

def input28 : Chunk := ⟨0,
      wordBlock 24 26 0x2ccb1834879634e6944d5d215156735918dc7191ae9623b19a0acbaab1b1aac0f3bab442c7215dcf530128eb1c619a6661aa61719a6675e882863caaa29d14a2cd13aacd13c3268dc3468acf5304⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified28 : cubeModes.m295332.check models[7]! input28 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix02121.fits (by decide +kernel)

def input29 : Chunk := ⟨0,
      wordBlock 24 37 0xc5a68dcd9304cec33306356a08e8dc2ab7962ab7b12ec54251ed6553564b5a064b6298967468947601ae7621b186bc96875acb948cae94ec94972381a11ca6a3444bb8344ab900f3b910dcc1a325cc5321cc815dccc16a2d5b1c62c882705a6194ecaaa32441a86d14c19304c4368a⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified29 : cubeModes.m255966.check models[7]! input29 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix021111.fits (by decide +kernel)

def groups : List ChunkGroup := [⟨cubeModes.m10956,[input0]⟩,⟨cubeModes.m61986,[input1]⟩,⟨cubeModes.m236460,[input2]⟩,⟨cubeModes.m118362,[input3]⟩,⟨cubeModes.m61500,[input4]⟩,⟨cubeModes.m179436,[input5]⟩,⟨cubeModes.m354342,[input6]⟩,⟨cubeModes.m236244,[input7]⟩,⟨cubeModes.m179382,[input8]⟩,⟨cubeModes.m301812,[input9]⟩,⟨cubeModes.m67803,[input10]⟩,⟨cubeModes.m244950,[input11]⟩,⟨cubeModes.m126852,[input12]⟩,⟨cubeModes.m87486,[input13]⟩,⟨cubeModes.m192462,[input14]⟩,⟨cubeModes.m74364,[input15]⟩,⟨cubeModes.m188088,[input16]⟩,⟨cubeModes.m69990,[input17]⟩,⟨cubeModes.m30624,[input18]⟩,⟨cubeModes.m17502,[input19]⟩,⟨cubeModes.m125394,[input20]⟩,⟨cubeModes.m68532,[input21]⟩,⟨cubeModes.m16044,[input22]⟩,⟨cubeModes.m124908,[input23]⟩,⟨cubeModes.m68046,[input24]⟩,⟨cubeModes.m15558,[input25]⟩,⟨cubeModes.m236283,[input26]⟩,⟨cubeModes.m413430,[input27]⟩,⟨cubeModes.m295332,[input28]⟩,⟨cubeModes.m255966,[input29]⟩]

theorem checked : groups.all (fun g => g.check models[7]!) = true := by
  simp [groups,ChunkGroup.check,verified0,verified1,verified2,verified3,verified4,verified5,verified6,verified7,verified8,verified9,verified10,verified11,verified12,verified13,verified14,verified15,verified16,verified17,verified18,verified19,verified20,verified21,verified22,verified23,verified24,verified25,verified26,verified27,verified28,verified29]

theorem span10956 : cubeModes.m10956.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input0 verified0)

theorem span61986 : cubeModes.m61986.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input1 verified1)

theorem span236460 : cubeModes.m236460.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input2 verified2)

theorem span118362 : cubeModes.m118362.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input3 verified3)

theorem span61500 : cubeModes.m61500.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input4 verified4)

theorem span179436 : cubeModes.m179436.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input5 verified5)

theorem span354342 : cubeModes.m354342.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input6 verified6)

theorem span236244 : cubeModes.m236244.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input7 verified7)

theorem span179382 : cubeModes.m179382.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input8 verified8)

theorem span301812 : cubeModes.m301812.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input9 verified9)

theorem span67803 : cubeModes.m67803.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input10 verified10)

theorem span244950 : cubeModes.m244950.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input11 verified11)

theorem span126852 : cubeModes.m126852.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input12 verified12)

theorem span87486 : cubeModes.m87486.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input13 verified13)

theorem span192462 : cubeModes.m192462.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input14 verified14)

theorem span74364 : cubeModes.m74364.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input15 verified15)

theorem span188088 : cubeModes.m188088.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input16 verified16)

theorem span69990 : cubeModes.m69990.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input17 verified17)

theorem span30624 : cubeModes.m30624.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input18 verified18)

theorem span17502 : cubeModes.m17502.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input19 verified19)

theorem span125394 : cubeModes.m125394.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input20 verified20)

theorem span68532 : cubeModes.m68532.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input21 verified21)

theorem span16044 : cubeModes.m16044.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input22 verified22)

theorem span124908 : cubeModes.m124908.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input23 verified23)

theorem span68046 : cubeModes.m68046.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input24 verified24)

theorem span15558 : cubeModes.m15558.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input25 verified25)

theorem span236283 : cubeModes.m236283.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input26 verified26)

theorem span413430 : cubeModes.m413430.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input27 verified27)

theorem span295332 : cubeModes.m295332.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input28 verified28)

theorem span255966 : cubeModes.m255966.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input29 verified29)

end Seven.GateBits.cubeRows26
