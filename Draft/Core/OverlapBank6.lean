module

public import Draft.Core.OverlapCodes6
public import Draft.Core.OverlapPlans6_0
public import Draft.Core.OverlapPlans6_1
public import Draft.Core.OverlapPlans6_2
public import Draft.Core.OverlapPlans6_3
public import Draft.Core.OverlapPlans6_4
public import Draft.Core.OverlapPlans6_5
public import Draft.Core.OverlapPlans6_6
public import Draft.Core.OverlapPlans6_7
public import Draft.Core.OverlapPlans6_8
public import Draft.Core.OverlapPlans6_9
public import Draft.Core.OverlapPlans6_10
public import Draft.Core.OverlapPlans6_11
public import Draft.Core.OverlapPlans6_12
public import Draft.Core.OverlapPlans6_13
public import Draft.Core.OverlapPlans6_14
public import Draft.Core.OverlapPlans6_15
public import Draft.Core.OverlapPlans6_16
public import Draft.Core.OverlapPlans6_17
public import Draft.Core.OverlapPlans6_18
public import Draft.Core.OverlapPlans6_19
public import Draft.Core.OverlapPlans6_20
public import Draft.Core.OverlapPlans6_21
public import Draft.Core.OverlapPlans6_22
public import Draft.Core.OverlapPlans6_23
public import Draft.Core.OverlapPlans6_24
public import Draft.Core.OverlapPlans6_25
public import Draft.Core.OverlapPlans6_26
public import Draft.Core.OverlapPlans6_27
public import Draft.Core.OverlapPlans6_28

@[expose] public section

/-! Select the checked strategy for the two limb orientations. -/

namespace Seven.PentagonUnion.Overlap.Slots6

def strategies : Array (Checked layout palette) := #[
    strategy0,strategy1,strategy2,strategy3,strategy4,strategy5,strategy6,strategy7,
    strategy8,strategy9,strategy10,strategy11,strategy12,strategy13,strategy14,strategy15,
    strategy16,strategy17,strategy18,strategy19,strategy20,strategy21,strategy22,strategy23,
    strategy24,strategy25,strategy26,strategy27,strategy28,strategy29,strategy30,strategy31,
    strategy32,strategy33,strategy34,strategy35,strategy36,strategy37,strategy38,strategy39,
    strategy40,strategy41,strategy42,strategy43,strategy44,strategy45,strategy46,strategy47,
    strategy48,strategy49,strategy50,strategy51,strategy52,strategy53,strategy54,strategy55,
    strategy56,strategy57,strategy58,strategy59,strategy60,strategy61,strategy62,strategy63,
    strategy64,strategy65,strategy66,strategy67,strategy68,strategy69,strategy70,strategy71,
    strategy72,strategy73,strategy74,strategy75,strategy76,strategy77,strategy78,strategy79,
    strategy80,strategy81,strategy82,strategy83,strategy84,strategy85,strategy86,strategy87,
    strategy88,strategy89,strategy90,strategy91,strategy92,strategy93,strategy94,strategy95,
    strategy96,strategy97,strategy98,strategy99,strategy100,strategy101,strategy102,strategy103,
    strategy104,strategy105,strategy106,strategy107,strategy108,strategy109,strategy110,strategy111,
    strategy112,strategy113,strategy114,strategy115,strategy116,strategy117,strategy118,strategy119,
    strategy120,strategy121,strategy122,strategy123,strategy124,strategy125,strategy126,strategy127,
    strategy128,strategy129,strategy130,strategy131,strategy132,strategy133,strategy134,strategy135,
    strategy136,strategy137,strategy138,strategy139,strategy140,strategy141,strategy142,strategy143,
    strategy144,strategy145,strategy146,strategy147,strategy148,strategy149,strategy150,strategy151,
    strategy152,strategy153,strategy154,strategy155,strategy156,strategy157,strategy158,strategy159,
    strategy160,strategy161,strategy162,strategy163,strategy164,strategy165,strategy166,strategy167,
    strategy168,strategy169,strategy170,strategy171,strategy172,strategy173,strategy174,strategy175,
    strategy176,strategy177,strategy178,strategy179,strategy180,strategy181,strategy182,strategy183,
    strategy184,strategy185,strategy186,strategy187,strategy188,strategy189,strategy190,strategy191,
    strategy192,strategy193,strategy194,strategy195,strategy196,strategy197,strategy198,strategy199,
    strategy200,strategy201,strategy202,strategy203,strategy204,strategy205,strategy206,strategy207,
    strategy208,strategy209,strategy210,strategy211,strategy212,strategy213,strategy214,strategy215,
    strategy216,strategy217,strategy218,strategy219,strategy220,strategy221,strategy222,strategy223,
    strategy224,strategy225,strategy226,strategy227,strategy228,strategy229,strategy230,strategy231,
    strategy232,strategy233,strategy234,strategy235,strategy236,strategy237,strategy238,strategy239,
    strategy240,strategy241,strategy242,strategy243,strategy244,strategy245,strategy246,strategy247,
    strategy248,strategy249,strategy250,strategy251,strategy252,strategy253,strategy254,strategy255,
    strategy256,strategy257,strategy258,strategy259,strategy260,strategy261,strategy262,strategy263,
    strategy264,strategy265,strategy266,strategy267,strategy268,strategy269,strategy270,strategy271,
    strategy272,strategy273,strategy274,strategy275,strategy276,strategy277,strategy278,strategy279,
    strategy280,strategy281,strategy282,strategy283,strategy284,strategy285,strategy286,strategy287,
    strategy288,strategy289,strategy290,strategy291,strategy292,strategy293,strategy294,strategy295,
    strategy296,strategy297,strategy298,strategy299,strategy300,strategy301,strategy302,strategy303,
    strategy304,strategy305,strategy306,strategy307,strategy308,strategy309,strategy310,strategy311,
    strategy312,strategy313,strategy314,strategy315,strategy316,strategy317,strategy318,strategy319,
    strategy320,strategy321,strategy322,strategy323,strategy324,strategy325,strategy326,strategy327,
    strategy328,strategy329,strategy330,strategy331,strategy332,strategy333,strategy334,strategy335,
    strategy336,strategy337,strategy338,strategy339,strategy340,strategy341,strategy342,strategy343,
    strategy344,strategy345,strategy346,strategy347,strategy348,strategy349,strategy350,strategy351,
    strategy352,strategy353,strategy354,strategy355,strategy356,strategy357,strategy358,strategy359,
    strategy360,strategy361,strategy362,strategy363,strategy364,strategy365,strategy366,strategy367,
    strategy368,strategy369,strategy370,strategy371,strategy372,strategy373,strategy374,strategy375,
    strategy376,strategy377,strategy378,strategy379,strategy380,strategy381,strategy382,strategy383,
    strategy384,strategy385,strategy386,strategy387,strategy388,strategy389,strategy390,strategy391,
    strategy392,strategy393,strategy394,strategy395,strategy396,strategy397,strategy398,strategy399,
    strategy400,strategy401,strategy402,strategy403,strategy404,strategy405,strategy406,strategy407,
    strategy408,strategy409,strategy410,strategy411,strategy412,strategy413,strategy414,strategy415,
    strategy416,strategy417,strategy418,strategy419,strategy420,strategy421,strategy422,strategy423,
    strategy424,strategy425,strategy426,strategy427,strategy428,strategy429,strategy430,strategy431,
    strategy432,strategy433,strategy434,strategy435,strategy436,strategy437,strategy438,strategy439,
    strategy440,strategy441,strategy442,strategy443,strategy444,strategy445,strategy446,strategy447,
    strategy448]

def chosen (s t : Fin 128) : Checked layout palette :=
  strategies[advice s t]?.getD strategy0

set_option maxRecDepth 12000 in
private theorem all_words : strategies.map (fun g => g.allowed) = codes := by
  apply Array.ext'
  rw [Array.toList_map]
  rfl

theorem chosen_word (s t : Fin 128) : (chosen s t).allowed = word s t := by
  unfold chosen word
  rw [← all_words,Array.getElem?_map]
  cases strategies[advice s t]? <;> rfl

end Seven.PentagonUnion.Overlap.Slots6
