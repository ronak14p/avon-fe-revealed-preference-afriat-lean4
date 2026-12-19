import Papers.Frontier

open Finset Relation
noncomputable section
namespace RP
variable {I G : Type} [Fintype I] [Fintype G] (D : Data I G)

theorem bottleneck_min (k : ℕ) :
    IsLeast {e : ℝ | e = 1 ∨ blocked D k e} (critical D k) := by
  refine ⟨(critical_spec D k).2, ?_⟩
  rintro e (rfl | he)
  · exact (critical_bounds D k).2
  · exact blocked_bound D he

theorem best_subsample (k : ℕ) :
    IsGreatest {b : ℝ | ∃ s : Finset I, s.card ≤ k ∧ 0 ≤ b ∧ b ≤ 1 ∧
      ∀ e : ℝ, e < b → Pass D s e} (critical D k) := by
  have hb := critical_bounds D k
  constructor
  · have hx : ∃ s : Finset I, s.card ≤ k ∧ ∀ e : ℝ, e < critical D k → Pass D s e := by
      by_contra! hn
      classical
      let t := (grid D).filter (· < critical D k)
      obtain ⟨e, he, hf⟩ := hn ∅ (by simp)
      obtain ⟨a,b,_,ha,_⟩ := fail_cycle D (he.le.trans hb.2) hf
      have ht : t.Nonempty :=
        ⟨_, mem_filter.mpr ⟨ratio_grid D a b, ha.2.2.trans_lt he⟩⟩
      let u := t.max' ht
      have hu : u ∈ t := max'_mem _ _
      apply (mem_filter.mp hu).2.not_ge
      apply blocked_bound D
      intro s hs
      obtain ⟨f, hlt, hbad⟩ := hn s hs
      obtain ⟨i,j,hne,hij,hp⟩ := fail_cycle D (hlt.le.trans hb.2) hbad
      have hsub : Edge D s f ≤ Edge D s u :=
        fun x y h => ⟨h.1, h.2.1, le_max' t _
          (mem_filter.mpr ⟨ratio_grid D x y, h.2.2.trans_lt hlt⟩)⟩
      exact ⟨i,j,hne,hsub _ _ hij, ReflTransGen.mono hsub _ _ hp⟩
    obtain ⟨s,hs,hp⟩ := hx
    exact ⟨s,hs,hb.1.le,hb.2,hp⟩
  · rintro b ⟨s,hs,_,hu,hp⟩
    by_contra! h
    obtain ⟨e,he,hf⟩ := exists_between h
    exact he.not_ge (fits_bound D (hf.le.trans hu) ⟨s,hs,hp e hf⟩)

variable [DecidableEq I]

def Obstruction (e : ℝ) (v : Finset I) := ¬ Pass D (univ \ v) e

theorem hits_iff (s : Finset I) (e : ℝ) :
    Pass D s e ↔ ∀ v, Obstruction D e v → ∃ i ∈ v, i ∈ s := by
  constructor
  · intro h v hv
    by_contra! hn
    apply hv
    exact pass_mono D (fun i hi => mem_sdiff.mpr
      ⟨mem_univ _, fun hvi => hn i hvi hi⟩) le_rfl h
  · intro h
    by_contra hn
    have hv : Obstruction D e (univ \ s) := by
      unfold Obstruction
      have heq : univ \ (univ \ s) = s := by ext; simp
      rwa [heq]
    obtain ⟨i,hi,hs⟩ := h _ hv
    exact (mem_sdiff.mp hi).2 hs

theorem transversal_min (e : ℝ) :
    IsLeast {m : ℕ | ∃ s : Finset I, s.card = m ∧
      ∀ v, Obstruction D e v → ∃ i ∈ v, i ∈ s} (deletions D e) := by
  obtain ⟨s,hs,hc⟩ := optimal_deletion D e
  refine ⟨⟨s, hc, (hits_iff D s e).mp hs⟩, ?_⟩
  rintro m ⟨t,rfl,ht⟩
  exact (deletion_le D _ _).mpr ⟨t,le_rfl,(hits_iff D t e).mpr ht⟩
end RP
