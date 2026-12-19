import Papers.Staircase

open Finset
noncomputable section
namespace RP
variable {I G : Type} [Fintype I] [Fintype G] (D : Data I G)

theorem singleton_bound (i : I) {e : ℝ} (he : e ≤ 1) :
    deletions D e ≤ Fintype.card I - 1 := by
  classical
  apply (deletion_le D _ e).mpr
  refine ⟨univ.erase i, ?_, ?_⟩
  · rw [card_erase_of_mem (mem_univ _), card_univ]
  · intro a b ha hb _ hl
    simp at ha hb
    rw [ha, hb, ratio_self] at hl
    exact hl.not_ge he

theorem critical_mono : Monotone (critical D) := by
  intro k l hkl
  apply (critical_lub D k).2
  rintro e ⟨_, he, s, hs, hp⟩
  exact fits_bound D he ⟨s, hs.trans hkl, hp⟩

theorem above_budget (k : ℕ) {e : ℝ} (he : e ≤ 1) :
    k < deletions D e ↔ critical D k < e ∨
      (critical D k = e ∧ ¬ Fits D k (critical D k)) := by
  rw [← not_le, sharp_frontier D k he]
  rcases lt_trichotomy e (critical D k) with hl | heq | hg
  · simp [hl, hl.ne', hl.not_gt]
  · simp [heq]
  · simp [hg, hg.ne', hg.not_gt]

variable {n : ℕ}

def canonical (n : ℕ) : Schedule n where
  t i := critical D (i.val - 1)
  mark i := by
    classical
    exact decide (¬ Fits D (i.val - 1) (critical D (i.val - 1)))
  pos _ := (critical_bounds D _).1
  cap _ := (critical_bounds D _).2
  sorted := fun _ _ h => critical_mono D (Nat.sub_le_sub_right (Fin.le_def.mp h) 1)

theorem canonical_active {e : ℝ} (he : e ≤ 1) (i : Fin (n+1)) :
    i ∈ active (canonical D n) e ↔ i ≠ 0 ∧ i.val ≤ deletions D e := by
  classical
  rw [mem_active]
  simp only [canonical, decide_eq_true_eq, ← above_budget D _ he]
  have hi : i ≠ 0 → 0 < i.val := fun h => Fin.pos_iff_ne_zero.mpr h
  omega

theorem representation (hn : Fintype.card I = n + 1) {e : ℝ} (he : e ≤ 1) :
    deletions (stair (canonical D n)) e = deletions D e := by
  obtain ⟨i⟩ : Nonempty I := Fintype.card_pos_iff.mp (by omega)
  have hb := singleton_bound D i he
  let d : Fin (n+1) := ⟨deletions D e, by omega⟩
  have hs : active (canonical D n) e = (Iic d).erase 0 := by
    ext j
    rw [canonical_active D he, mem_erase, mem_Iic, Fin.le_def]
  rw [staircase _ he, hs, card_erase_of_mem (mem_Iic.mpr (Fin.zero_le _)), Fin.card_Iic]
  simp [d]

theorem profile_preserved (hn : Fintype.card I = n + 1) :
    ∀ k, critical (stair (canonical D n)) k = critical D k := by
  intro k
  apply IsLUB.unique (critical_lub _ k)
  have hs : {e : ℝ | 0 ≤ e ∧ e ≤ 1 ∧ Fits (stair (canonical D n)) k e} =
      {e : ℝ | 0 ≤ e ∧ e ≤ 1 ∧ Fits D k e} := by
    apply Set.ext
    intro e
    simp only [Set.mem_ofPred_eq, ← deletion_le]
    by_cases he : e ≤ 1
    · rw [representation D hn he]
    · simp [he]
  rw [hs]
  exact critical_lub D k

def plateau (n : ℕ) (t : ℝ) (ht : 0 < t) (hu : t ≤ 1) (b : Bool) : Schedule n where
  t _ := t
  mark _ := b
  pos _ := ht
  cap _ := hu
  sorted := monotone_const

theorem plateau_profile (n : ℕ) (t : ℝ) (ht : 0 < t) (hu : t ≤ 1) (b : Bool)
    {e : ℝ} (he : e ≤ 1) :
    deletions (stair (plateau n t ht hu b)) e =
      if t < e ∨ (t = e ∧ b = true) then n else 0 := by
  rw [staircase _ he]
  split
  · rename_i h
    have ha : active (plateau n t ht hu b) e = univ.erase 0 := by
      ext i
      simp [mem_active, plateau, h]
    rw [ha, card_erase_of_mem (mem_univ _), card_fin]
    omega
  · rename_i h
    have ha : active (plateau n t ht hu b) e = ∅ := by
      ext i
      simp [mem_active, plateau, h]
    rw [ha, card_empty]

theorem plateau_ccei (hn : 0 < n) (t : ℝ) (ht : 0 < t) (hu : t ≤ 1) (b : Bool) :
    CCEI (stair (plateau n t ht hu b)) = t := by
  let i : Fin (n+1) := ⟨1, by omega⟩
  exact staircase_inverse (plateau n t ht hu b) i (Fin.pos_iff_ne_zero.mp (show (0 : ℕ) < 1 by decide))

theorem endpoint_extreme (hn : 0 < n) :
    let D' := stair (plateau n 1 one_pos le_rfl true)
    CCEI D' = 1 ∧ deletions D' 1 = n ∧ ¬ GARP D' := by
  intro D'
  have hd : deletions D' 1 = n := by
    simp [D', plateau_profile n 1 one_pos le_rfl true (le_refl 1)]
  refine ⟨plateau_ccei hn _ _ _ _, hd, ?_⟩
  intro h
  have hz := (deletion_le D' 0 1).mpr ((fits_zero D' 1).mpr ((full_pass D').mpr h))
  omega
end RP
