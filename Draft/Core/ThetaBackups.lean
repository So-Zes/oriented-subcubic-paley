module

public import Draft.Core.ThetaBackupMasks
public import Draft.Core.LimbTable

@[expose] public section

/-! Single-pair strategies for the four exceptional orientations with a repeated port. -/

namespace Seven.Theta.FiveMasks
open NamedQuery

private def backup_0_1 : List (Query (Fin 5)) := [⟨some (0,1),[]⟩,⟨some (0,3),[]⟩,⟨some (0,4),[]⟩,⟨some (2,0),[]⟩,⟨some (1,3),[]⟩,⟨some (2,1),[]⟩]
private theorem backup_0_1_good : Backup 0 15 15 1 4 := by
  apply make_backup (lib := LimbMasks.library) backup_0_1
  · decide +kernel
  · decide +kernel
  · decide +kernel

private def backup_0_2 : List (Query (Fin 5)) := [⟨some (0,1),[]⟩,⟨some (0,2),[]⟩,⟨some (0,3),[]⟩,⟨some (4,0),[]⟩,⟨some (2,1),[]⟩]
private theorem backup_0_2_good : Backup 0 15 15 2 3 := by
  apply make_backup (lib := LimbMasks.library) backup_0_2
  · decide +kernel
  · decide +kernel
  · decide +kernel

private def backup_3_1 : List (Query (Fin 5)) := [⟨some (0,1),[]⟩,⟨some (0,2),[]⟩,⟨some (0,4),[]⟩,⟨some (3,0),[]⟩,⟨some (1,2),[]⟩]
private theorem backup_3_1_good : Backup 3 16 16 1 4 := by
  apply make_backup (lib := LimbMasks.library) backup_3_1
  · decide +kernel
  · decide +kernel
  · decide +kernel

private def backup_3_2 : List (Query (Fin 5)) := [⟨some (0,2),[]⟩,⟨some (0,3),[]⟩,⟨some (0,4),[]⟩,⟨some (1,0),[]⟩,⟨some (1,2),[]⟩]
private theorem backup_3_2_good : Backup 3 16 16 2 3 := by
  apply make_backup (lib := LimbMasks.library) backup_3_2
  · decide +kernel
  · decide +kernel
  · decide +kernel

private def backup_4_1 : List (Query (Fin 5)) := [⟨some (0,3),[]⟩,⟨some (1,0),[]⟩,⟨some (1,3),[]⟩,⟨some (2,0),[]⟩,⟨some (2,1),[]⟩]
private theorem backup_4_1_good : Backup 4 15 15 1 4 := by
  apply make_backup (lib := LimbMasks.library) backup_4_1
  · decide +kernel
  · decide +kernel
  · decide +kernel

private def backup_4_2 : List (Query (Fin 5)) := [⟨some (0,1),[]⟩,⟨some (2,0),[]⟩,⟨some (2,1),[]⟩]
private theorem backup_4_2_good : Backup 4 15 15 2 3 := by
  apply make_backup (lib := LimbMasks.library) backup_4_2
  · decide +kernel
  · decide +kernel
  · decide +kernel

private def backup_7_1 : List (Query (Fin 5)) := [⟨some (0,2),[]⟩,⟨some (1,0),[]⟩,⟨some (1,2),[]⟩]
private theorem backup_7_1_good : Backup 7 16 16 1 4 := by
  apply make_backup (lib := LimbMasks.library) backup_7_1
  · decide +kernel
  · decide +kernel
  · decide +kernel

private def backup_7_2 : List (Query (Fin 5)) := [⟨some (0,4),[]⟩,⟨some (1,0),[]⟩,⟨some (1,2),[]⟩]
private theorem backup_7_2_good : Backup 7 16 16 2 3 := by
  apply make_backup (lib := LimbMasks.library) backup_7_2
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem backup {s : Fin 8} {t u : Fin 32} (e : exceptional s t u = true) :
    Backup s t u 1 4 ∧ Backup s t u 2 3 := by
  rcases of_decide_eq_true e with h | h | h | h
  · obtain ⟨rfl,rfl,rfl⟩ := h
    exact ⟨backup_0_1_good,backup_0_2_good⟩
  · obtain ⟨rfl,rfl,rfl⟩ := h
    exact ⟨backup_4_1_good,backup_4_2_good⟩
  · obtain ⟨rfl,rfl,rfl⟩ := h
    exact ⟨backup_3_1_good,backup_3_2_good⟩
  · obtain ⟨rfl,rfl,rfl⟩ := h
    exact ⟨backup_7_1_good,backup_7_2_good⟩

end Seven.Theta.FiveMasks
