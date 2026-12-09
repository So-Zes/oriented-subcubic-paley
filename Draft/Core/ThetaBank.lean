module

public import Draft.Core.ThetaRegular
public import Draft.Core.ThetaPlans0
public import Draft.Core.ThetaPlans1
public import Draft.Core.ThetaPlans2
public import Draft.Core.ThetaPlans3
public import Draft.Core.ThetaPlans4
public import Draft.Core.ThetaPlans5
public import Draft.Core.ThetaPlans6
public import Draft.Core.ThetaPlans7
public import Draft.Core.ThetaPlans8
public import Draft.Core.ThetaPlans9
public import Draft.Core.ThetaPlans10
public import Draft.Core.ThetaPlans11
public import Draft.Core.ThetaPlans12
public import Draft.Core.ThetaPlans13

@[expose] public section

namespace Seven.Theta.FiveMasks
open NamedQuery

private def collection : Array CheckedPlan := #[
  item0, item1, item2, item3, item4, item5, item6, item7,
  item8, item9, item10, item11, item12, item13, item14, item15,
  item16, item17, item18, item19, item20, item21, item22, item23,
  item24, item25, item26, item27, item28, item29, item30, item31,
  item32, item33, item34, item35, item36, item37, item38, item39,
  item40, item41, item42, item43, item44, item45, item46, item47,
  item48, item49, item50, item51, item52, item53, item54, item55,
  item56, item57, item58, item59, item60, item61, item62, item63,
  item64, item65, item66, item67, item68, item69, item70, item71,
  item72, item73, item74, item75, item76, item77, item78, item79,
  item80, item81, item82, item83, item84, item85, item86, item87,
  item88, item89, item90, item91, item92, item93, item94, item95,
  item96, item97, item98, item99, item100, item101, item102, item103,
  item104, item105, item106, item107, item108, item109, item110, item111,
  item112, item113, item114, item115, item116, item117, item118, item119,
  item120, item121, item122, item123, item124, item125, item126, item127,
  item128, item129, item130, item131, item132, item133, item134, item135,
  item136, item137, item138, item139, item140, item141, item142, item143,
  item144, item145, item146, item147, item148, item149, item150, item151,
  item152, item153, item154, item155, item156, item157, item158, item159,
  item160, item161, item162, item163, item164, item165, item166, item167,
  item168, item169, item170, item171, item172, item173, item174, item175,
  item176, item177, item178, item179, item180, item181, item182, item183,
  item184, item185, item186, item187, item188, item189, item190, item191,
  item192, item193, item194, item195, item196, item197, item198, item199,
  item200, item201, item202, item203, item204, item205, item206, item207,
  item208, item209, item210, item211, item212, item213, item214, item215,
  item216, item217, item218, item219, item220, item221]

def chosen (i : Fin 222) : CheckedPlan := collection[i.val]?.getD item0
def strategy (i : Fin 222) := (chosen i).moves
def allowed (i : Fin 222) := (chosen i).allowed

theorem legal (i : Fin 222) : legalCheck ban 7 ∅ (strategy i) = true := (chosen i).legal
theorem spectra (i : Fin 222) : masks.plan (strategy i) = allowed i := (chosen i).spectrum_eq

set_option maxRecDepth 12000 in
private theorem all_words : collection.map (fun g => g.allowed) = codes := by
  apply Array.ext'
  rw [Array.toList_map]
  rfl

theorem allowed_word (s : Fin 8) (t u : Fin 32) : allowed (selected s t u) = word s t u := by
  unfold allowed chosen word
  rw [← all_words,Array.getElem?_map]
  cases collection[(selected s t u).val]? <;> rfl

private theorem simple_of_index : ∀ i : Fin 222,
    simpleIndex i = true → (chosen i).simple = true := by decide +kernel

theorem simple_regular (s : Fin 8) (t u : Fin 32) :
    exceptional s t u = true ∨ (chosen (selected s t u)).simple = true :=
  (regularIndex s t u).imp_right (simple_of_index _)

end Seven.Theta.FiveMasks
