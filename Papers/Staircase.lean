import Papers.Examples

open Finset Relation
noncomputable section
namespace RP
variable {n : ℕ}

structure Schedule (n : ℕ) where
  t : Fin (n+1) → ℝ
  mark : Fin (n+1) → Bool
  pos : ∀ i, 0 < t i
  cap : ∀ i, t i ≤ 1
  sorted : Monotone t

variable (S : Schedule n)

def stairPrice (i j : Fin (n+1)) : ℝ :=
  if i = j then 1 else if i < j then S.t j
  else if S.mark i then S.t i / 2 else S.t i

theorem stair_pos (i j : Fin (n+1)) : 0 < stairPrice S i j := by
  unfold stairPrice
  split_ifs
  · exact one_pos
  · exact S.pos j
  · exact half_pos (S.pos i)
  · exact S.pos i

def stair := market (stairPrice S) (stair_pos S)

theorem stair_ratio (i j : Fin (n+1)) : ratio (stair S) i j = stairPrice S i j :=
  market_ratio (stair_pos S) i j (by simp [stairPrice])

def active (e : ℝ) : Finset (Fin (n+1)) :=
  univ.filter fun i => i ≠ 0 ∧ (S.t i < e ∨ (S.t i = e ∧ S.mark i = true))

theorem mem_active (e : ℝ) (i : Fin (n+1)) : i ∈ active S e ↔
    i ≠ 0 ∧ (S.t i < e ∨ (S.t i = e ∧ S.mark i = true)) := by
  simp [active]

theorem active_pair {i j : Fin (n+1)} {s : Finset (Fin (n+1))} {e : ℝ}
    (h : Pass (stair S) s e) (hij : i < j) (hi : i ∉ s) (hj : j ∉ s) :
    j ∉ active S e := by
  intro ha
  have hh := ((mem_active S e j).mp ha).2
  have ht : S.t j ≤ e := hh.elim (fun hl => hl.le) (fun he => he.1.le)
  have hf : Edge (stair S) s e i j := by
    refine ⟨hi, hj, ?_⟩
    simpa [stair_ratio, stairPrice, hij.ne, hij] using ht
  apply h j i hj hi (.single hf)
  rw [stair_ratio]
  simp only [stairPrice, if_neg hij.ne', if_neg (not_lt.mpr hij.le)]
  split
  · exact (half_lt_self (S.pos j)).trans_le ht
  · rename_i hu
    exact hh.resolve_right (fun ha' => hu ha'.2)

theorem stair_lower {s : Finset (Fin (n+1))} {e : ℝ} (h : Pass (stair S) s e) :
    (active S e).card ≤ s.card := by
  let a := insert 0 (active S e)
  have hz : 0 ∉ active S e := by simp [mem_active]
  have hc : a.card = (active S e).card + 1 := card_insert_of_notMem hz
  have hone : (a \ s).card ≤ 1 := by
    apply card_le_one.mpr
    intro i hi j hj
    obtain ⟨hai,hsi⟩ := mem_sdiff.mp hi
    obtain ⟨haj,hsj⟩ := mem_sdiff.mp hj
    rcases lt_trichotomy i j with hij | he | hji
    · have hne := (Fin.zero_le i).trans_lt hij
      exact False.elim (active_pair S h hij hsi hsj
        ((mem_insert.mp haj).resolve_left hne.ne'))
    · exact he
    · have hne := (Fin.zero_le j).trans_lt hji
      exact False.elim (active_pair S h hji hsj hsi
        ((mem_insert.mp hai).resolve_left hne.ne'))
  have hh : a.card ≤ (a \ s).card + s.card := card_le_card_sdiff_add_card
  omega

theorem no_ascent {i j k : Fin (n+1)} {s : Finset (Fin (n+1))} {e : ℝ}
    (hi : e < S.t i) (hj : j < i) (hp : ReflTransGen (Edge (stair S) s e) j k) :
    k < i := by
  induction hp with
  | refl => exact hj
  | @tail a b _ he ih =>
    by_contra! h
    have hab := ih.trans_le h
    have hc := he.2.2
    rw [stair_ratio] at hc
    simp only [stairPrice, if_neg hab.ne, if_pos hab] at hc
    exact hi.not_ge ((S.sorted h).trans hc)

theorem stair_upper {e : ℝ} (hu : e ≤ 1) : Pass (stair S) (active S e) e := by
  intro i j hi hj hp hl
  rw [stair_ratio] at hl
  rw [mem_active] at hi hj
  rcases lt_trichotomy i j with hij | he | hji
  · simp only [stairPrice, if_neg hij.ne, if_pos hij] at hl
    exact hj ⟨((Fin.zero_le i).trans_lt hij).ne', Or.inl hl⟩
  · simp only [he, stairPrice, if_true] at hl
    exact hl.not_ge hu
  · have hn := ((Fin.zero_le j).trans_lt hji).ne'
    have ht : e < S.t i := by
      by_contra! h
      apply hi
      refine ⟨hn, ?_⟩
      simp only [stairPrice, if_neg hji.ne', if_neg (not_lt.mpr hji.le)] at hl
      split at hl
      · rename_i hm
        exact h.eq_or_lt.elim (fun hh => Or.inr ⟨hh, hm⟩) Or.inl
      · exact Or.inl hl
    exact (lt_irrefl i) (no_ascent S ht hji hp)

theorem staircase {e : ℝ} (he : e ≤ 1) :
    deletions (stair S) e = (active S e).card := by
  apply le_antisymm
  · exact (deletion_le _ _ _).mpr ⟨_, le_rfl, stair_upper S he⟩
  · obtain ⟨s, hs, hc⟩ := optimal_deletion (stair S) e
    exact (stair_lower S hs).trans hc.le

theorem staircase_inverse (i : Fin (n+1)) (hi : i ≠ 0) :
    critical (stair S) (i.val - 1) = S.t i := by
  have hp : 0 < i.val := Fin.pos_iff_ne_zero.mpr hi
  have hi0 : 0 ∈ Iio i := mem_Iio.mpr (Fin.pos_iff_ne_zero.mpr hi)
  have h0 : 0 ∈ Iic i := mem_Iic.mpr (Fin.zero_le _)
  apply le_antisymm
  · by_contra! h
    obtain ⟨e, he, he'⟩ := exists_between h
    have hu := he'.le.trans (critical_bounds (stair S) _).2
    have hb := (deletion_le _ _ _).mpr (below_critical (stair S) he')
    rw [staircase S hu] at hb
    have hs : (Iic i).erase 0 ⊆ active S e := by
      intro j hj
      obtain ⟨hne,hj'⟩ := mem_erase.mp hj
      exact (mem_active S e j).mpr ⟨hne, .inl ((S.sorted (mem_Iic.mp hj')).trans_lt he)⟩
    have hc := card_le_card hs
    rw [card_erase_of_mem h0, Fin.card_Iic] at hc
    omega
  · by_contra! h
    obtain ⟨e, he, he'⟩ := exists_between h
    have hu := he'.le.trans (S.cap i)
    have hs : active S e ⊆ (Iio i).erase 0 := by
      intro j hj
      obtain ⟨hn, hh⟩ := (mem_active S e j).mp hj
      have ht : S.t j ≤ e := hh.elim (fun hl => hl.le) (fun heq => heq.1.le)
      exact mem_erase.mpr ⟨hn, mem_Iio.mpr (lt_of_not_ge
        (fun hij => he'.not_ge ((S.sorted hij).trans ht)))⟩
    have hc := card_le_card hs
    rw [card_erase_of_mem hi0, Fin.card_Iio] at hc
    rw [← staircase S hu] at hc
    exact he.not_ge (fits_bound _ hu ((deletion_le _ _ _).mp hc))
end RP
