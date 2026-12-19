import Papers.Core

open Finset Relation
noncomputable section
namespace RP
variable {I G : Type} [Fintype G] (D : Data I G)

def LNS (v : (G → ℝ) → ℝ) :=
  ∀ x : G → ℝ, (∀ g, 0 ≤ x g) → ∀ ε : ℝ, 0 < ε →
    ∃ y : G → ℝ, (∀ g, 0 ≤ y g) ∧ dist y x < ε ∧ v x < v y

def Maximizes (v : (G → ℝ) → ℝ) :=
  ∀ (i : I) (x : G → ℝ), (∀ g, 0 ≤ x g) →
    cost (D.p i) x ≤ cost (D.p i) (D.x i) → v x ≤ v (D.x i)

def Rational := ∃ v, LNS v ∧ Maximizes D v

theorem cost_cont (p : G → ℝ) : Continuous (cost p) :=
  continuous_finsetSum _ (fun g _ => continuous_const.mul (continuous_apply g))

theorem rational_garp (h : Rational D) : GARP D := by
  obtain ⟨v, hv, hm⟩ := h
  intro i j hij hp
  have hle : v (D.x j) ≤ v (D.x i) := by
    clear hp
    induction hij with
    | refl => exact le_rfl
    | @tail k l _ he ih => exact (hm k _ (D.feasible l) he).trans ih
  have ho := isOpen_lt (cost_cont (D.p j)) (continuous_const (y := cost (D.p j) (D.x j)))
  obtain ⟨ε, he, hb⟩ := Metric.isOpen_iff.mp ho (D.x i) hp
  obtain ⟨y, hy, hd, hgt⟩ := hv _ (D.feasible i) ε he
  exact hgt.not_ge ((hm j y hy (le_of_lt (hb hd))).trans hle)

theorem cost_mix (p x y : G → ℝ) (a b : ℝ) :
    cost p (a • x + b • y) = a * cost p x + b * cost p y := by
  simp only [cost, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intros
  ring

variable [Fintype I] [Nonempty I]

def Piecewise (v : (G → ℝ) → ℝ) :=
  ∃ (c : I → ℝ) (w : I → G → ℝ), ∀ x,
    v x = univ.inf' univ_nonempty (fun i => c i + cost (w i) x)

def Regular := ∃ v, Continuous v ∧ ConcaveOn ℝ Set.univ v ∧
  LNS v ∧ Piecewise (I := I) v ∧ Maximizes D v

def plane (u l : I → ℝ) (i : I) (x : G → ℝ) :=
  u i + l i * (cost (D.p i) x - cost (D.p i) (D.x i))

def utility (u l : I → ℝ) (x : G → ℝ) :=
  univ.inf' univ_nonempty (fun i => plane D u l i x)

variable (u l : I → ℝ)

theorem utility_le (x : G → ℝ) (i : I) : utility D u l x ≤ plane D u l i x :=
  inf'_le _ (mem_univ i)

theorem utility_cont : Continuous (utility D u l) :=
  Continuous.finset_inf'_apply (f := plane D u l) univ_nonempty
    (fun i _ => continuous_const.add (continuous_const.mul
      ((cost_cont (D.p i)).sub continuous_const)))

theorem utility_piecewise : Piecewise (I := I) (utility D u l) := by
  refine ⟨fun i => u i - l i * cost (D.p i) (D.x i), fun i g => l i * D.p i g, ?_⟩
  intro x
  unfold utility
  congr 1
  funext i
  simp only [plane, cost, mul_sum, mul_sub, mul_assoc]
  ring

theorem utility_concave : ConcaveOn ℝ Set.univ (utility D u l) := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a b ha hb hab
  simp only [smul_eq_mul]
  apply le_inf'
  intro i _
  refine (add_le_add (mul_le_mul_of_nonneg_left (utility_le D u l x i) ha)
    (mul_le_mul_of_nonneg_left (utility_le D u l y i) hb)).trans ?_
  simp only [plane, cost_mix]
  rw [show b = 1 - a by linarith]
  exact le_of_eq (by ring)

theorem utility_lns (hl : ∀ i, 0 < l i) : LNS (utility D u l) := by
  intro x hx ε he
  let y := fun g => x g + ε / 2
  refine ⟨y, fun g => add_nonneg (hx g) (half_pos he).le, ?_, ?_⟩
  · apply (dist_pi_lt_iff he).mpr
    intro g
    rw [Real.dist_eq, show y g - x g = ε / 2 by unfold y; ring, abs_of_pos (half_pos he)]
    exact half_lt_self he
  obtain ⟨i, _, hi⟩ := exists_mem_eq_inf' univ_nonempty (fun i => plane D u l i y)
  change utility D u l y = plane D u l i y at hi
  rw [hi]
  apply (utility_le D u l x i).trans_lt
  have hn : (univ : Finset G).Nonempty := by
    by_contra h
    have hz := D.budget i
    simp [cost, not_nonempty_iff_eq_empty.mp h] at hz
  have hc : cost (D.p i) x < cost (D.p i) y :=
    sum_lt_sum_of_nonempty hn (fun g _ => mul_lt_mul_of_pos_left
      (lt_add_of_pos_right _ (half_pos he)) (D.positive i g))
  unfold plane
  gcongr
  exact hl i

theorem afriat_regular (h : Afriat D) : Regular D := by
  obtain ⟨a, b, hb, hf⟩ := h
  refine ⟨utility D a b, utility_cont D a b, utility_concave D a b, utility_lns D a b hb,
    utility_piecewise D a b, ?_⟩
  intro i x _ hx
  have hi : a i ≤ utility D a b (D.x i) := le_inf' _ _ (fun j _ => hf j i)
  apply (utility_le D a b x i).trans
  exact (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos
    (hb i).le (sub_nonpos.mpr hx))).trans hi

theorem regular_rational (h : Regular D) : Rational D := by
  obtain ⟨v, _, _, hn, _, hm⟩ := h
  exact ⟨v, hn, hm⟩

theorem afriat_theorem :
    (GARP D ↔ Afriat D) ∧ (Afriat D ↔ Regular D) ∧ (Regular D ↔ Rational D) ∧
    (Rational D ↔ GARP D) := by
  have a := garp_afriat D
  have b := afriat_regular D
  have c := regular_rational D
  have d := rational_garp D
  exact ⟨⟨a, d ∘ c ∘ b⟩, ⟨b, a ∘ d ∘ c⟩, ⟨c, b ∘ a ∘ d⟩, ⟨d, c ∘ b ∘ a⟩⟩
end RP
