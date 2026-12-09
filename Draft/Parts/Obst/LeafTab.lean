module

public import Draft.Parts.Obst.Search

@[expose] public section

/-!
# The leaf table

A leaf is a pair of vertices h, k with three common neighbours p₁, p₂, p₃, each with one more neighbour yᵢ.
Every one of the nine edges is an arc in one of the two senses or an inequality; a spoke type
`c = s₀ + 4 s₁ + 16 s₂` gives the types of the edges h pᵢ, k pᵢ, yᵢ pᵢ (`3` = no edge).

`leaf_table`: for every choice of the nine types, one edge can be deleted without changing the set of labels
of y₁, y₂, y₃ that extend to the leaf. The sets of labels are bit sets of 343 bits (`rs`).
-/
namespace Seven.Obst
open Seven

/-- the relation of an edge type on labels: an arc a → b, an arc b → a, different labels, nothing -/
def relB (s a b : ℕ) : Bool :=
  match s with
  | 0 => arcB paleyT a b
  | 1 => arcB paleyT b a
  | 2 => a != b
  | _ => true

/-- a spoke of type c with labels h, k at the two centres, p at the middle and y at the outer end -/
def spB (c h k p y : ℕ) : Bool := relB (c % 4) h p && relB (c / 4 % 4) k p && relB (c / 16) y p

def anyP (c h k y : ℕ) : Bool := (List.range 7).any fun p => spB c h k p y

/-- bit y of block 49 c + 7 h + k: the outer label y extends to the spoke -/
def ytab : ℕ :=
  162354681381815259645704900183855709902038861243610018951751807839995774289157578682939345929167753187934017025052053223425719667291150565232842460967689036057618960769625014177855716388820814953834014120551872879402796931264111670218580586320739692263069798722970520547428737673752213326114620733552342460301090095202416720330498056910207591159914363980789568922533837453538226164004740603180031761201826392870400729094893446259600190248344223589036296021166347876487947323580463546764960943473538705996422397106114925480764605087859504804287724747593596468072181551206534689220541203213339187296525053238633822385793016277536112979579239201670193072833508101923720301591516778287446396086005107290773474111823175297497527664289014333154421500792646028208939064829001232879369042873728195129715943556718708063699054630463709082984745679763641714684925054385217287150157472752750462806510926290312773973217870767288924322775297389220921447819509325228542745303550961483161050220811082599920423878743148091808098191132783443488432742686591074862854707836710507449020960863805243187590088252299874338169714922976888668041672939843653230108228014151476311052380906852890656002981192929618945648723278903398385247803354070444352826951067881370394081098598746039729343688794466321757629526091884264872015944733946599621972539512727999702286839523019393009880041756941649904711089072806625425917867408119246140819816933551902818510044398187857133663422905564141879155287715687565746835705234870539805491092690569312483296648036526173968925364748764600444878195129962400185228307528236269780251830626322338035575937866946593889458779078036009728752034513980843457748144839695094235215840770028513010372948100896551698233733946531777699806874600263292214011551651380925253355791443337800776233715595138126934028106923903809106238943644994692244963999280430907705550091213790748427038084898185839720787685829715346889199557846401893629452630800262105082998175782376973212269282120869371629413637462460529328843446395103415139831770818099746187295333277129270798621404362211334679185153801377959217358377202224159661829117394920898542024439690429730286634401408725970672721020920817508545325869850192201664275840134546588558084432906273412597591279130015908304079404875419354412079781325033807478064929071918124743495436015754536732397148748061809516566293933374298687770429546138410900802367044592455002631031778287234576577536103016495769339974015172085983152324801772006102226632277815982887300072303916717537439948134338024054266402356209859805199726577929930377861209096668728317161836312054156414280910367597912895437012532868389816323271426710022190499565483287226396466240729383812717641372912456294120005590954585399429042695228196068038948455790227078100645247421526848337506437935177553309332467758244871734211951957527476399262977931113466616005930595387045061525612239684844171530191724143059461641916682361714744180545534639118586223872318178259846581888416634318988911382153509819056940742634638145101509479043058250071284848080115532171876094058727615118329562733516434099319423389062275826933715687263493089506996332013070920014957749622299017347725590701012947844685887307735195481915943819890408911549029313878138058468913113770928238371609527831840406797469535505062831197047996559143970285502710685227629160211921750564030235190850176449816443151522182202521434817328454913525229447687903345579818311738793098210070719708232675247652035265226283711009626785229179632644628393776286512960182174162405237760195818640321392610908479327314993083076765816972465452276651043530659854548492613088030353234264135995569231231733438776697797130243473973778761942147192304263474405081307431682202677184542625967391201297873704858233741712125720336546425133624659236742232217798602366671376943913825501866211704336196837058201539710548217480059265905563043698056722709566037099935464363591727597361910553547914894745451271269460023372976694611732868827035618340251456344310354587344073743925747896126623683841532949284332226898019289722380832377198215238737376399417177870847796569740255158216094490903934449005838124839640075876532024228898118854901937421109778724135715848551316911064906457519615946170973195580332618205834303873640259430685741562917287132782057405819689022663936227140801282672207065339918793780019442773243451176457035411323401317455297036043272454062808962254231237667919417513711188115110334766936916497477237787681204835424875516784827524131243314280305159199798748748521689752711579023507554458849230490356226414827296424451320646954018229181241121642551569847395079328436739308128477625140978714653903702832813355570664244707816593110038183713281021297197749077640061843927335678389865452135439768387946838850207622824140599963665451959686435156398737652214303292307557761467417592639126918105656723803350998273701865086254509169479942957334630851074588179589397315259315059493316005763508055370589986289040753028605032757659255358679574445409874914602603762630844815398374159832851611989251751707337700305722521819736651467127457022446418545322120682743191787498241503146776042866851901041722513627263603375294709891005637740897972891691189677717986550138240102425935986737016745767996419212881138948699561198962357544676526692295958759647216344580410436431530973592549979132487225602363834132998602018537223618886052303778893189917557940492768938893047887617042451202892150610271236427186324823893801472744576119037963803340995097459355981872890691021443175210791230171692270458176318831014867174854681017924212116131891726127935663586948383496136631007625318708127673564636893305828159164458673106460802375786622203656143602364961213971798335625711665112633574269181978164830128612373679495111325855401228687982904432757328189177402674952719333015876916914639395004183510337316687211318884345154865866882376811573944265373534299091282527774903929335721167947219371387894435752078876726913265342767494105577912458265298315268859030500012599530894731527182449945428060265871360061703180523748741234767591096564248278559661373735729276311681705978888529276092105540883649409804534714853942528913004619207832553799135701593557234901867725943457209514531736332606759290450684839011152641708933233901996929656409677143487344593410492329909358750104692327397570066054930535564542364963193886218281415364688361803993748890959995999175075039531267331775197028999603896141816547016976549395539519707156091348325042692408185774743180769065189920121701244366237010778143406138974415489470986522438551425698773161164942490443353133099079344879580509603208558795681941616610245722292222022603263

def ym (c h k : ℕ) : ℕ := (ytab >>> (7 * (49 * c + 7 * h + k))) % 128

theorem ym_ok_0 : ∀ h < 7, ∀ k < 7, ∀ y < 7, (ym 0 h k).testBit y = anyP 0 h k y := by
  decide +kernel

theorem ym_ok_1 : ∀ h < 7, ∀ k < 7, ∀ y < 7, (ym 1 h k).testBit y = anyP 1 h k y := by
  decide +kernel

theorem ym_ok_2 : ∀ h < 7, ∀ k < 7, ∀ y < 7, (ym 2 h k).testBit y = anyP 2 h k y := by
  decide +kernel

theorem ym_ok_3 : ∀ h < 7, ∀ k < 7, ∀ y < 7, (ym 3 h k).testBit y = anyP 3 h k y := by
  decide +kernel

theorem ym_ok_4 : ∀ h < 7, ∀ k < 7, ∀ y < 7, (ym 4 h k).testBit y = anyP 4 h k y := by
  decide +kernel

theorem ym_ok_5 : ∀ h < 7, ∀ k < 7, ∀ y < 7, (ym 5 h k).testBit y = anyP 5 h k y := by
  decide +kernel

theorem ym_ok_6 : ∀ h < 7, ∀ k < 7, ∀ y < 7, (ym 6 h k).testBit y = anyP 6 h k y := by
  decide +kernel

theorem ym_ok_7 : ∀ h < 7, ∀ k < 7, ∀ y < 7, (ym 7 h k).testBit y = anyP 7 h k y := by
  decide +kernel

theorem ym_ok_8 : ∀ h < 7, ∀ k < 7, ∀ y < 7, (ym 8 h k).testBit y = anyP 8 h k y := by
  decide +kernel

theorem ym_ok_9 : ∀ h < 7, ∀ k < 7, ∀ y < 7, (ym 9 h k).testBit y = anyP 9 h k y := by
  decide +kernel

theorem ym_ok_10 : ∀ h < 7, ∀ k < 7, ∀ y < 7, (ym 10 h k).testBit y = anyP 10 h k y := by
  decide +kernel

theorem ym_ok_11 : ∀ h < 7, ∀ k < 7, ∀ y < 7, (ym 11 h k).testBit y = anyP 11 h k y := by
  decide +kernel

theorem ym_ok_12 : ∀ h < 7, ∀ k < 7, ∀ y < 7, (ym 12 h k).testBit y = anyP 12 h k y := by
  decide +kernel

theorem ym_ok_13 : ∀ h < 7, ∀ k < 7, ∀ y < 7, (ym 13 h k).testBit y = anyP 13 h k y := by
  decide +kernel

theorem ym_ok_14 : ∀ h < 7, ∀ k < 7, ∀ y < 7, (ym 14 h k).testBit y = anyP 14 h k y := by
  decide +kernel

theorem ym_ok_15 : ∀ h < 7, ∀ k < 7, ∀ y < 7, (ym 15 h k).testBit y = anyP 15 h k y := by
  decide +kernel

theorem ym_ok_16 : ∀ h < 7, ∀ k < 7, ∀ y < 7, (ym 16 h k).testBit y = anyP 16 h k y := by
  decide +kernel

theorem ym_ok_17 : ∀ h < 7, ∀ k < 7, ∀ y < 7, (ym 17 h k).testBit y = anyP 17 h k y := by
  decide +kernel

theorem ym_ok_18 : ∀ h < 7, ∀ k < 7, ∀ y < 7, (ym 18 h k).testBit y = anyP 18 h k y := by
  decide +kernel

theorem ym_ok_19 : ∀ h < 7, ∀ k < 7, ∀ y < 7, (ym 19 h k).testBit y = anyP 19 h k y := by
  decide +kernel

theorem ym_ok_20 : ∀ h < 7, ∀ k < 7, ∀ y < 7, (ym 20 h k).testBit y = anyP 20 h k y := by
  decide +kernel

theorem ym_ok_21 : ∀ h < 7, ∀ k < 7, ∀ y < 7, (ym 21 h k).testBit y = anyP 21 h k y := by
  decide +kernel

theorem ym_ok_22 : ∀ h < 7, ∀ k < 7, ∀ y < 7, (ym 22 h k).testBit y = anyP 22 h k y := by
  decide +kernel

theorem ym_ok_23 : ∀ h < 7, ∀ k < 7, ∀ y < 7, (ym 23 h k).testBit y = anyP 23 h k y := by
  decide +kernel

theorem ym_ok_24 : ∀ h < 7, ∀ k < 7, ∀ y < 7, (ym 24 h k).testBit y = anyP 24 h k y := by
  decide +kernel

theorem ym_ok_25 : ∀ h < 7, ∀ k < 7, ∀ y < 7, (ym 25 h k).testBit y = anyP 25 h k y := by
  decide +kernel

theorem ym_ok_26 : ∀ h < 7, ∀ k < 7, ∀ y < 7, (ym 26 h k).testBit y = anyP 26 h k y := by
  decide +kernel

theorem ym_ok_27 : ∀ h < 7, ∀ k < 7, ∀ y < 7, (ym 27 h k).testBit y = anyP 27 h k y := by
  decide +kernel

theorem ym_ok_28 : ∀ h < 7, ∀ k < 7, ∀ y < 7, (ym 28 h k).testBit y = anyP 28 h k y := by
  decide +kernel

theorem ym_ok_29 : ∀ h < 7, ∀ k < 7, ∀ y < 7, (ym 29 h k).testBit y = anyP 29 h k y := by
  decide +kernel

theorem ym_ok_30 : ∀ h < 7, ∀ k < 7, ∀ y < 7, (ym 30 h k).testBit y = anyP 30 h k y := by
  decide +kernel

theorem ym_ok_31 : ∀ h < 7, ∀ k < 7, ∀ y < 7, (ym 31 h k).testBit y = anyP 31 h k y := by
  decide +kernel

theorem ym_ok_32 : ∀ h < 7, ∀ k < 7, ∀ y < 7, (ym 32 h k).testBit y = anyP 32 h k y := by
  decide +kernel

theorem ym_ok_33 : ∀ h < 7, ∀ k < 7, ∀ y < 7, (ym 33 h k).testBit y = anyP 33 h k y := by
  decide +kernel

theorem ym_ok_34 : ∀ h < 7, ∀ k < 7, ∀ y < 7, (ym 34 h k).testBit y = anyP 34 h k y := by
  decide +kernel

theorem ym_ok_35 : ∀ h < 7, ∀ k < 7, ∀ y < 7, (ym 35 h k).testBit y = anyP 35 h k y := by
  decide +kernel

theorem ym_ok_36 : ∀ h < 7, ∀ k < 7, ∀ y < 7, (ym 36 h k).testBit y = anyP 36 h k y := by
  decide +kernel

theorem ym_ok_37 : ∀ h < 7, ∀ k < 7, ∀ y < 7, (ym 37 h k).testBit y = anyP 37 h k y := by
  decide +kernel

theorem ym_ok_38 : ∀ h < 7, ∀ k < 7, ∀ y < 7, (ym 38 h k).testBit y = anyP 38 h k y := by
  decide +kernel

theorem ym_ok_39 : ∀ h < 7, ∀ k < 7, ∀ y < 7, (ym 39 h k).testBit y = anyP 39 h k y := by
  decide +kernel

theorem ym_ok_40 : ∀ h < 7, ∀ k < 7, ∀ y < 7, (ym 40 h k).testBit y = anyP 40 h k y := by
  decide +kernel

theorem ym_ok_41 : ∀ h < 7, ∀ k < 7, ∀ y < 7, (ym 41 h k).testBit y = anyP 41 h k y := by
  decide +kernel

theorem ym_ok_42 : ∀ h < 7, ∀ k < 7, ∀ y < 7, (ym 42 h k).testBit y = anyP 42 h k y := by
  decide +kernel

theorem ym_ok_43 : ∀ h < 7, ∀ k < 7, ∀ y < 7, (ym 43 h k).testBit y = anyP 43 h k y := by
  decide +kernel

theorem ym_ok_44 : ∀ h < 7, ∀ k < 7, ∀ y < 7, (ym 44 h k).testBit y = anyP 44 h k y := by
  decide +kernel

theorem ym_ok_45 : ∀ h < 7, ∀ k < 7, ∀ y < 7, (ym 45 h k).testBit y = anyP 45 h k y := by
  decide +kernel

theorem ym_ok_46 : ∀ h < 7, ∀ k < 7, ∀ y < 7, (ym 46 h k).testBit y = anyP 46 h k y := by
  decide +kernel

theorem ym_ok_47 : ∀ h < 7, ∀ k < 7, ∀ y < 7, (ym 47 h k).testBit y = anyP 47 h k y := by
  decide +kernel

theorem ym_ok_48 : ∀ h < 7, ∀ k < 7, ∀ y < 7, (ym 48 h k).testBit y = anyP 48 h k y := by
  decide +kernel

theorem ym_ok_49 : ∀ h < 7, ∀ k < 7, ∀ y < 7, (ym 49 h k).testBit y = anyP 49 h k y := by
  decide +kernel

theorem ym_ok_50 : ∀ h < 7, ∀ k < 7, ∀ y < 7, (ym 50 h k).testBit y = anyP 50 h k y := by
  decide +kernel

theorem ym_ok_51 : ∀ h < 7, ∀ k < 7, ∀ y < 7, (ym 51 h k).testBit y = anyP 51 h k y := by
  decide +kernel

theorem ym_ok_52 : ∀ h < 7, ∀ k < 7, ∀ y < 7, (ym 52 h k).testBit y = anyP 52 h k y := by
  decide +kernel

theorem ym_ok_53 : ∀ h < 7, ∀ k < 7, ∀ y < 7, (ym 53 h k).testBit y = anyP 53 h k y := by
  decide +kernel

theorem ym_ok_54 : ∀ h < 7, ∀ k < 7, ∀ y < 7, (ym 54 h k).testBit y = anyP 54 h k y := by
  decide +kernel

theorem ym_ok_55 : ∀ h < 7, ∀ k < 7, ∀ y < 7, (ym 55 h k).testBit y = anyP 55 h k y := by
  decide +kernel

theorem ym_ok_56 : ∀ h < 7, ∀ k < 7, ∀ y < 7, (ym 56 h k).testBit y = anyP 56 h k y := by
  decide +kernel

theorem ym_ok_57 : ∀ h < 7, ∀ k < 7, ∀ y < 7, (ym 57 h k).testBit y = anyP 57 h k y := by
  decide +kernel

theorem ym_ok_58 : ∀ h < 7, ∀ k < 7, ∀ y < 7, (ym 58 h k).testBit y = anyP 58 h k y := by
  decide +kernel

theorem ym_ok_59 : ∀ h < 7, ∀ k < 7, ∀ y < 7, (ym 59 h k).testBit y = anyP 59 h k y := by
  decide +kernel

theorem ym_ok_60 : ∀ h < 7, ∀ k < 7, ∀ y < 7, (ym 60 h k).testBit y = anyP 60 h k y := by
  decide +kernel

theorem ym_ok_61 : ∀ h < 7, ∀ k < 7, ∀ y < 7, (ym 61 h k).testBit y = anyP 61 h k y := by
  decide +kernel

theorem ym_ok_62 : ∀ h < 7, ∀ k < 7, ∀ y < 7, (ym 62 h k).testBit y = anyP 62 h k y := by
  decide +kernel

theorem ym_ok_63 : ∀ h < 7, ∀ k < 7, ∀ y < 7, (ym 63 h k).testBit y = anyP 63 h k y := by
  decide +kernel

theorem ym_ok {c : ℕ} (hc : c < 64) : ∀ h < 7, ∀ k < 7, ∀ y < 7, (ym c h k).testBit y = anyP c h k y := by
  interval_cases c
  exacts [ym_ok_0, ym_ok_1, ym_ok_2, ym_ok_3, ym_ok_4, ym_ok_5, ym_ok_6, ym_ok_7, ym_ok_8, ym_ok_9, ym_ok_10, ym_ok_11, ym_ok_12, ym_ok_13, ym_ok_14, ym_ok_15, ym_ok_16, ym_ok_17, ym_ok_18, ym_ok_19, ym_ok_20, ym_ok_21, ym_ok_22, ym_ok_23, ym_ok_24, ym_ok_25, ym_ok_26, ym_ok_27, ym_ok_28, ym_ok_29, ym_ok_30, ym_ok_31, ym_ok_32, ym_ok_33, ym_ok_34, ym_ok_35, ym_ok_36, ym_ok_37, ym_ok_38, ym_ok_39, ym_ok_40, ym_ok_41, ym_ok_42, ym_ok_43, ym_ok_44, ym_ok_45, ym_ok_46, ym_ok_47, ym_ok_48, ym_ok_49, ym_ok_50, ym_ok_51, ym_ok_52, ym_ok_53, ym_ok_54, ym_ok_55, ym_ok_56, ym_ok_57, ym_ok_58, ym_ok_59, ym_ok_60, ym_ok_61, ym_ok_62, ym_ok_63]

/-- blocks of w bits -/
def blkF (w : ℕ) (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => 2 ^ (w * n) * f n + blkF w f n

/-- the product of three sets of labels, as a set of codes y₁ + 7 y₂ + 49 y₃ -/
def prodSet (ma mb mc : ℕ) : ℕ :=
  blkF 49 (fun j => if mc.testBit j then blkF 7 (fun i => if mb.testBit i then ma else 0) 7 else 0) 7

def rsAux (c1 c2 c3 : ℕ) : ℕ → ℕ
  | 0 => 0
  | m + 1 => rsAux c1 c2 c3 m |||
      prodSet (ym c1 (m / 7) (m % 7)) (ym c2 (m / 7) (m % 7)) (ym c3 (m / 7) (m % 7))

/-- the outer labels that extend to the leaf -/
def rs (c1 c2 c3 : ℕ) : ℕ := rsAux c1 c2 c3 49

/-- the spoke code of a type in 0 ... 26 (three digits in base three) -/
def code3 (t : ℕ) : ℕ := t % 3 + 4 * (t / 3 % 3) + 16 * (t / 9)

/-- delete edge j of a spoke -/
def dele (c j : ℕ) : ℕ :=
  match j with
  | 0 => 3 + 4 * (c / 4 % 4) + 16 * (c / 16)
  | 1 => c % 4 + 12 + 16 * (c / 16)
  | _ => c % 4 + 4 * (c / 4 % 4) + 48

def subB (ru rt : ℕ) : Bool := (ru ||| rt) == rt

def okWith (rt a b c : ℕ) : Bool :=
  subB (rs (dele a 0) b c) rt || subB (rs (dele a 1) b c) rt || subB (rs (dele a 2) b c) rt ||
  subB (rs a (dele b 0) c) rt || subB (rs a (dele b 1) c) rt || subB (rs a (dele b 2) c) rt ||
  subB (rs a b (dele c 0)) rt || subB (rs a b (dele c 1)) rt || subB (rs a b (dele c 2)) rt

def leafOK (a b c : ℕ) : Bool := okWith (rs a b c) a b c

theorem leaf_t_0 : ∀ b < 27, ∀ c < 27, 0 ≤ b → b ≤ c →
    leafOK (code3 0) (code3 b) (code3 c) = true := by
  decide +kernel

theorem leaf_t_1 : ∀ b < 27, ∀ c < 27, 1 ≤ b → b ≤ c →
    leafOK (code3 1) (code3 b) (code3 c) = true := by
  decide +kernel

theorem leaf_t_2 : ∀ b < 27, ∀ c < 27, 2 ≤ b → b ≤ c →
    leafOK (code3 2) (code3 b) (code3 c) = true := by
  decide +kernel

theorem leaf_t_3 : ∀ b < 27, ∀ c < 27, 3 ≤ b → b ≤ c →
    leafOK (code3 3) (code3 b) (code3 c) = true := by
  decide +kernel

theorem leaf_t_4 : ∀ b < 27, ∀ c < 27, 4 ≤ b → b ≤ c →
    leafOK (code3 4) (code3 b) (code3 c) = true := by
  decide +kernel

theorem leaf_t_5 : ∀ b < 27, ∀ c < 27, 5 ≤ b → b ≤ c →
    leafOK (code3 5) (code3 b) (code3 c) = true := by
  decide +kernel

theorem leaf_t_6 : ∀ b < 27, ∀ c < 27, 6 ≤ b → b ≤ c →
    leafOK (code3 6) (code3 b) (code3 c) = true := by
  decide +kernel

theorem leaf_t_7 : ∀ b < 27, ∀ c < 27, 7 ≤ b → b ≤ c →
    leafOK (code3 7) (code3 b) (code3 c) = true := by
  decide +kernel

theorem leaf_t_8 : ∀ b < 27, ∀ c < 27, 8 ≤ b → b ≤ c →
    leafOK (code3 8) (code3 b) (code3 c) = true := by
  decide +kernel

theorem leaf_t_9 : ∀ b < 27, ∀ c < 27, 9 ≤ b → b ≤ c →
    leafOK (code3 9) (code3 b) (code3 c) = true := by
  decide +kernel

theorem leaf_t_10 : ∀ b < 27, ∀ c < 27, 10 ≤ b → b ≤ c →
    leafOK (code3 10) (code3 b) (code3 c) = true := by
  decide +kernel

theorem leaf_t_11 : ∀ b < 27, ∀ c < 27, 11 ≤ b → b ≤ c →
    leafOK (code3 11) (code3 b) (code3 c) = true := by
  decide +kernel

theorem leaf_t_12 : ∀ b < 27, ∀ c < 27, 12 ≤ b → b ≤ c →
    leafOK (code3 12) (code3 b) (code3 c) = true := by
  decide +kernel

theorem leaf_t_13 : ∀ b < 27, ∀ c < 27, 13 ≤ b → b ≤ c →
    leafOK (code3 13) (code3 b) (code3 c) = true := by
  decide +kernel

theorem leaf_t_14 : ∀ b < 27, ∀ c < 27, 14 ≤ b → b ≤ c →
    leafOK (code3 14) (code3 b) (code3 c) = true := by
  decide +kernel

theorem leaf_t_15 : ∀ b < 27, ∀ c < 27, 15 ≤ b → b ≤ c →
    leafOK (code3 15) (code3 b) (code3 c) = true := by
  decide +kernel

theorem leaf_t_16 : ∀ b < 27, ∀ c < 27, 16 ≤ b → b ≤ c →
    leafOK (code3 16) (code3 b) (code3 c) = true := by
  decide +kernel

theorem leaf_t_17 : ∀ b < 27, ∀ c < 27, 17 ≤ b → b ≤ c →
    leafOK (code3 17) (code3 b) (code3 c) = true := by
  decide +kernel

theorem leaf_t_18 : ∀ b < 27, ∀ c < 27, 18 ≤ b → b ≤ c →
    leafOK (code3 18) (code3 b) (code3 c) = true := by
  decide +kernel

theorem leaf_t_19 : ∀ b < 27, ∀ c < 27, 19 ≤ b → b ≤ c →
    leafOK (code3 19) (code3 b) (code3 c) = true := by
  decide +kernel

theorem leaf_t_20 : ∀ b < 27, ∀ c < 27, 20 ≤ b → b ≤ c →
    leafOK (code3 20) (code3 b) (code3 c) = true := by
  decide +kernel

theorem leaf_t_21 : ∀ b < 27, ∀ c < 27, 21 ≤ b → b ≤ c →
    leafOK (code3 21) (code3 b) (code3 c) = true := by
  decide +kernel

theorem leaf_t_22 : ∀ b < 27, ∀ c < 27, 22 ≤ b → b ≤ c →
    leafOK (code3 22) (code3 b) (code3 c) = true := by
  decide +kernel

theorem leaf_t_23 : ∀ b < 27, ∀ c < 27, 23 ≤ b → b ≤ c →
    leafOK (code3 23) (code3 b) (code3 c) = true := by
  decide +kernel

theorem leaf_t_24 : ∀ b < 27, ∀ c < 27, 24 ≤ b → b ≤ c →
    leafOK (code3 24) (code3 b) (code3 c) = true := by
  decide +kernel

theorem leaf_t_25 : ∀ b < 27, ∀ c < 27, 25 ≤ b → b ≤ c →
    leafOK (code3 25) (code3 b) (code3 c) = true := by
  decide +kernel

theorem leaf_t_26 : ∀ b < 27, ∀ c < 27, 26 ≤ b → b ≤ c →
    leafOK (code3 26) (code3 b) (code3 c) = true := by
  decide +kernel

theorem leaf_table {a b c : ℕ} (ha : a < 27) (hb : b < 27) (hc : c < 27) (hab : a ≤ b) (hbc : b ≤ c) :
    leafOK (code3 a) (code3 b) (code3 c) = true := by
  interval_cases a
  exacts [leaf_t_0 b hb c hc hab hbc, leaf_t_1 b hb c hc hab hbc, leaf_t_2 b hb c hc hab hbc, leaf_t_3 b hb c hc hab hbc, leaf_t_4 b hb c hc hab hbc, leaf_t_5 b hb c hc hab hbc, leaf_t_6 b hb c hc hab hbc, leaf_t_7 b hb c hc hab hbc, leaf_t_8 b hb c hc hab hbc, leaf_t_9 b hb c hc hab hbc, leaf_t_10 b hb c hc hab hbc, leaf_t_11 b hb c hc hab hbc, leaf_t_12 b hb c hc hab hbc, leaf_t_13 b hb c hc hab hbc, leaf_t_14 b hb c hc hab hbc, leaf_t_15 b hb c hc hab hbc, leaf_t_16 b hb c hc hab hbc, leaf_t_17 b hb c hc hab hbc, leaf_t_18 b hb c hc hab hbc, leaf_t_19 b hb c hc hab hbc, leaf_t_20 b hb c hc hab hbc, leaf_t_21 b hb c hc hab hbc, leaf_t_22 b hb c hc hab hbc, leaf_t_23 b hb c hc hab hbc, leaf_t_24 b hb c hc hab hbc, leaf_t_25 b hb c hc hab hbc, leaf_t_26 b hb c hc hab hbc]

end Seven.Obst
