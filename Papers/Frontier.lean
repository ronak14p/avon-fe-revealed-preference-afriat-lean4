import Papers.Core

open Finset Relation
noncomputable section
namespace RP
variable {I G : Type} [Fintype G] (D : Data I G)

def Edge (s : Finset I) (e : ℝ) (i j : I) :=
  i ∉ s ∧ j ∉ s ∧ ratio D i j ≤ e

def Pass (s : Finset I) (e : ℝ) :=
  ∀ i j, i ∉ s → j ∉ s → ReflTransGen (Edge D s e) j i → ¬ ratio D i j < e

def Cycle (s : Finset I) (e : ℝ) :=
  ∃ i j, i ≠ j ∧ Edge D s e i j ∧ ReflTransGen (Edge D s e) j i

def eGARP := Pass D ∅

theorem full_pass : eGARP D 1 ↔ GARP D := by
  have hr : Edge D ∅ 1 = R D := by
    funext i j
    simp [Edge, ratio_le, R]
  simp only [eGARP, Pass, hr, ratio_lt, one_mul, notMem_empty, not_false_eq_true,
    true_implies, GARP, P]
  exact ⟨fun h i j => h j i, fun h i j => h j i⟩

theorem pass_mono {s t : Finset I} {e f : ℝ} (hst : s ⊆ t) (hef : e ≤ f)
    (h : Pass D s f) : Pass D t e := by
  intro i j hi hj hp hl
  apply h i j (mt (@hst i) hi) (mt (@hst j) hj) _ (hl.trans_le hef)
  exact ReflTransGen.mono (r := Edge D t e) (p := Edge D s f) (fun a b hab =>
    ⟨mt (@hst a) hab.1, mt (@hst b) hab.2.1, hab.2.2.trans hef⟩) _ _ hp

theorem fail_cycle {s : Finset I} {e : ℝ} (he : e ≤ 1) (h : ¬ Pass D s e) :
    Cycle D s e := by
  unfold Pass at h
  push Not at h
  obtain ⟨i, j, hi, hj, hp, hl⟩ := h
  refine ⟨i, j, ?_, ⟨hi, hj, hl.le⟩, hp⟩
  rintro rfl
  rw [ratio_self] at hl
  exact hl.not_ge he

theorem cycle_fail {s : Finset I} {e f : ℝ} (h : Cycle D s e) (hef : e < f) :
    ¬ Pass D s f := by
  obtain ⟨i, j, _, ⟨hi, hj, hl⟩, hp⟩ := h
  exact fun hf => hf i j hi hj (ReflTransGen.mono (r := Edge D s e) (p := Edge D s f)
    (fun _ _ hab => ⟨hab.1, hab.2.1, hab.2.2.trans hef.le⟩) _ _ hp) (hl.trans_lt hef)

theorem pass_iff_no_pair_path (s : Finset I) (e : ℝ) :
    Pass D s e ↔ ¬ ∃ i j, i ∉ s ∧ j ∉ s ∧ ratio D i j < e ∧
      ReflTransGen (Edge D s e) j i := by
  constructor
  · rintro h ⟨i,j,hi,hj,hl,hp⟩
    exact h i j hi hj hp hl
  · exact fun h i j hi hj hp hl => h ⟨i,j,hi,hj,hl,hp⟩


def Fits (k : ℕ) (e : ℝ) := ∃ s : Finset I, s.card ≤ k ∧ Pass D s e

theorem fits_zero (e : ℝ) : Fits D 0 e ↔ eGARP D e := by
  simp [Fits, eGARP]

variable [Fintype I]

def sizes (e : ℝ) : Finset ℕ := by
  classical
  exact (univ.filter (fun s : Finset I => Pass D s e)).image card

theorem mem_sizes (e : ℝ) (n : ℕ) :
    n ∈ sizes D e ↔ ∃ s : Finset I, Pass D s e ∧ s.card = n := by
  classical
  simp [sizes]

theorem sizes_nonempty (e : ℝ) : (sizes D e).Nonempty :=
  ⟨_, (mem_sizes D e _).mpr ⟨univ, fun i _ hi => False.elim (hi (mem_univ i)), rfl⟩⟩

def deletions (e : ℝ) := (sizes D e).min' (sizes_nonempty D e)
def HM := Fintype.card I - deletions D 1

theorem optimal_deletion (e : ℝ) :
    ∃ s : Finset I, Pass D s e ∧ s.card = deletions D e :=
  (mem_sizes D e _).mp (min'_mem _ _)

theorem deletion_le (k : ℕ) (e : ℝ) : deletions D e ≤ k ↔ Fits D k e := by
  constructor
  · intro h
    obtain ⟨s, hs, hc⟩ := optimal_deletion D e
    exact ⟨s, hc.le.trans h, hs⟩
  · rintro ⟨s, hc, hs⟩
    exact (min'_le _ _ ((mem_sizes D e _).mpr ⟨s, hs, rfl⟩)).trans hc

theorem deletion_mono {e f : ℝ} (hef : e ≤ f) : deletions D e ≤ deletions D f := by
  obtain ⟨s, hs, hc⟩ := optimal_deletion D f
  exact (deletion_le D _ _).mpr ⟨s, hc.le, pass_mono D (Subset.refl _) hef hs⟩

theorem hm_maximum :
    IsGreatest {n | ∃ s : Finset I, Pass D s 1 ∧ Fintype.card I - s.card = n} (HM D) := by
  obtain ⟨s, hs, hc⟩ := optimal_deletion D 1
  refine ⟨⟨s, hs, by rw [hc]; rfl⟩, ?_⟩
  rintro n ⟨t, ht, rfl⟩
  exact Nat.sub_le_sub_left ((deletion_le D _ _).mpr ⟨t, le_rfl, ht⟩) _

def grid := insert (1 : ℝ) (univ.image (fun z : I × I => ratio D z.1 z.2))

theorem ratio_grid (i j : I) : ratio D i j ∈ grid D :=
  mem_insert_of_mem (mem_image.mpr ⟨(i,j), mem_univ _, rfl⟩)

theorem grid_pos {x : ℝ} (hx : x ∈ grid D) : 0 < x := by
  rcases mem_insert.mp hx with rfl | hi
  · exact one_pos
  obtain ⟨z, _, rfl⟩ := mem_image.mp hi
  exact ratio_pos D _ _

def blocked (k : ℕ) (e : ℝ) := ∀ s : Finset I, s.card ≤ k → Cycle D s e

def candidates (k : ℕ) : Finset ℝ := by
  classical
  exact insert 1 ((grid D).filter (blocked D k))

theorem candidate_one (k : ℕ) : 1 ∈ candidates D k := by
  classical
  exact mem_insert_self _ _

def critical (k : ℕ) := (candidates D k).min' ⟨1, candidate_one D k⟩
def CCEI := critical D 0

theorem critical_spec (k : ℕ) :
    critical D k ∈ grid D ∧ (critical D k = 1 ∨ blocked D k (critical D k)) := by
  classical
  have h : critical D k ∈ candidates D k := min'_mem _ _
  unfold candidates at h
  rcases mem_insert.mp h with h1 | hb
  · exact ⟨h1.symm ▸ (show (1 : ℝ) ∈ grid D from mem_insert_self _ _), Or.inl h1⟩
  · exact ⟨(mem_filter.mp hb).1, Or.inr (mem_filter.mp hb).2⟩

theorem critical_bounds (k : ℕ) : 0 < critical D k ∧ critical D k ≤ 1 :=
  ⟨grid_pos D (critical_spec D k).1, min'_le _ _ (candidate_one D k)⟩

theorem blocked_bound {k : ℕ} {e : ℝ} (hb : blocked D k e) : critical D k ≤ e := by
  classical
  let t := (grid D).filter (· ≤ e)
  obtain ⟨i,j,_,he,_⟩ := hb ∅ (by simp)
  have ht : t.Nonempty := ⟨_, mem_filter.mpr ⟨ratio_grid D i j, he.2.2⟩⟩
  let b := t.max' ht
  have hmem : b ∈ t := max'_mem _ _
  have hblock : blocked D k b := by
    intro s hs
    have hsub : Edge D s e ≤ Edge D s b :=
      fun a c h => ⟨h.1, h.2.1, le_max' _ _ (mem_filter.mpr ⟨ratio_grid D a c, h.2.2⟩)⟩
    obtain ⟨a,c,hne,ha,hp⟩ := hb s hs
    exact ⟨a,c,hne,hsub _ _ ha, ReflTransGen.mono hsub _ _ hp⟩
  have hc : b ∈ candidates D k :=
    mem_insert_of_mem (mem_filter.mpr ⟨(mem_filter.mp hmem).1, hblock⟩)
  exact (min'_le _ _ hc).trans (mem_filter.mp hmem).2

theorem below_critical {k : ℕ} {e : ℝ} (he : e < critical D k) : Fits D k e := by
  by_contra hn
  apply he.not_ge
  apply blocked_bound D
  intro s hs
  exact fail_cycle D (he.le.trans (critical_bounds D k).2) (fun h => hn ⟨s, hs, h⟩)

theorem fits_bound {k : ℕ} {e : ℝ} (he : e ≤ 1) (h : Fits D k e) : e ≤ critical D k := by
  rcases (critical_spec D k).2 with h1 | hb
  · exact h1.symm ▸ he
  obtain ⟨s, hs, hp⟩ := h
  exact le_of_not_gt (fun hl => cycle_fail D (hb s hs) hl hp)

theorem sharp_frontier (k : ℕ) {e : ℝ} (he : e ≤ 1) :
    deletions D e ≤ k ↔ e < critical D k ∨
      (e = critical D k ∧ Fits D k (critical D k)) := by
  rw [deletion_le]
  constructor
  · intro h
    exact (fits_bound D he h).eq_or_lt.elim
      (fun heq => Or.inr ⟨heq, heq ▸ h⟩) Or.inl
  · rintro (hl | ⟨rfl,h⟩)
    · exact below_critical D hl
    · exact h

theorem critical_lub (k : ℕ) :
    IsLUB {e : ℝ | 0 ≤ e ∧ e ≤ 1 ∧ Fits D k e} (critical D k) := by
  refine ⟨fun _ h => fits_bound D h.2.1 h.2.2, ?_⟩
  intro b hb
  have h := critical_bounds D k
  have h0 : 0 ≤ b := hb ⟨le_rfl, zero_le_one, below_critical D h.1⟩
  by_contra! hn
  obtain ⟨x, hx, hy⟩ := exists_between hn
  exact hx.not_ge (hb ⟨h0.trans hx.le, hy.le.trans h.2, below_critical D hy⟩)

theorem ccei_lub : IsLUB {e : ℝ | 0 ≤ e ∧ e ≤ 1 ∧ eGARP D e} (CCEI D) := by
  simpa only [CCEI, fits_zero] using critical_lub D 0

def losses (k : ℕ) := {d : ℝ | ∃ e, 0 ≤ e ∧ e ≤ 1 ∧ Fits D k e ∧ d = 1 - e}

theorem loss_glb (k : ℕ) : IsGLB (losses D k) (1 - critical D k) := by
  constructor
  · rintro d ⟨e, _, he, hf, rfl⟩
    exact sub_le_sub_left (fits_bound D he hf) _
  · intro d hd
    have h : critical D k ≤ 1 - d := by
      apply (critical_lub D k).2
      rintro e ⟨hl, hu, hf⟩
      have hh : d ≤ 1 - e := hd ⟨e, hl, hu, hf, rfl⟩
      linarith
    linarith

theorem loss_minimum (k : ℕ) :
    IsLeast (losses D k) (1 - critical D k) ↔ Fits D k (critical D k) := by
  constructor
  · rintro ⟨⟨e, _, _, h, he⟩, _⟩
    rwa [show critical D k = e by linarith]
  · exact fun h => ⟨⟨_, (critical_bounds D k).1.le, (critical_bounds D k).2, h, rfl⟩,
      (loss_glb D k).1⟩
end RP
