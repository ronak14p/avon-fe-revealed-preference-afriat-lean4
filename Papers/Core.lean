import Mathlib.Analysis.Convex.Function
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.Lattice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

open Finset Relation
noncomputable section
namespace RP
variable {I G : Type} [Fintype G]

def cost (p x : G → ℝ) : ℝ := ∑ g, p g * x g

structure Data (I G : Type) [Fintype G] where
  p : I → G → ℝ
  x : I → G → ℝ
  positive : ∀ i g, 0 < p i g
  feasible : ∀ i g, 0 ≤ x i g
  budget : ∀ i, 0 < cost (p i) (x i)

variable (D : Data I G)

def ratio (i j : I) := cost (D.p i) (D.x j) / cost (D.p i) (D.x i)

theorem ratio_self (i : I) : ratio D i i = 1 := div_self (D.budget i).ne'

theorem ratio_pos (i j : I) : 0 < ratio D i j := by
  apply div_pos _ (D.budget i)
  obtain ⟨g, hg, h⟩ := (Finset.sum_pos_iff_of_nonneg (f := fun k => D.p j k * D.x j k)
    (fun k _ => mul_nonneg (D.positive j k).le (D.feasible j k))).mp (D.budget j)
  have hx : 0 < D.x j g := pos_of_mul_pos_right h (D.positive j g).le
  exact Finset.sum_pos' (fun k _ => mul_nonneg (D.positive i k).le (D.feasible j k))
    ⟨g, hg, mul_pos (D.positive i g) hx⟩

theorem ratio_le (i j : I) (e : ℝ) :
    ratio D i j ≤ e ↔ cost (D.p i) (D.x j) ≤ e * cost (D.p i) (D.x i) :=
  div_le_iff₀ (D.budget i)

theorem ratio_lt (i j : I) (e : ℝ) :
    ratio D i j < e ↔ cost (D.p i) (D.x j) < e * cost (D.p i) (D.x i) :=
  div_lt_iff₀ (D.budget i)

def R (i j : I) := cost (D.p i) (D.x j) ≤ cost (D.p i) (D.x i)
def P (i j : I) := cost (D.p i) (D.x j) < cost (D.p i) (D.x i)
def WARP := ∀ i j, R D i j → R D j i → D.x i = D.x j
def SARP := ∀ i j, ReflTransGen (R D) i j → R D j i → D.x i = D.x j
def GARP := ∀ i j, ReflTransGen (R D) i j → ¬ P D j i

theorem sarp_warp (h : SARP D) : WARP D :=
  fun i j hij => h i j (.single hij)

theorem sarp_garp (h : SARP D) : GARP D := by
  intro i j hij hji
  have he := h i j hij (le_of_lt hji)
  unfold P at hji
  rw [he] at hji
  exact lt_irrefl _ hji

def Afriat := ∃ u l : I → ℝ, (∀ i, 0 < l i) ∧
  ∀ i j, u j ≤ u i + l i * (cost (D.p i) (D.x j) - cost (D.p i) (D.x i))

variable [Fintype I]

def reach (i : I) : Finset I := by
  classical
  exact univ.filter (ReflTransGen (R D) i)

theorem mem_reach (i j : I) : j ∈ reach D i ↔ ReflTransGen (R D) i j := by
  classical
  simp [reach]

theorem sub_reach {i j : I} (h : R D i j) : reach D j ⊆ reach D i :=
  fun k hk => (mem_reach D i k).mpr
    ((ReflTransGen.single h).trans ((mem_reach D j k).mp hk))

theorem rank_drop (h : GARP D) {i j : I} (hp : P D i j) :
    (reach D j).card < (reach D i).card := by
  apply card_lt_card
  refine ⟨sub_reach D (le_of_lt hp), fun hs => ?_⟩
  exact h j i ((mem_reach D j i).mp (hs ((mem_reach D i i).mpr .refl))) hp

theorem gap_bounds (d : I → I → ℝ) :
    ∃ m M : ℝ, 0 < m ∧ m ≤ M ∧
      ∀ i j, -M ≤ d i j ∧ (0 < d i j → m ≤ d i j) := by
  classical
  let s := insert (1 : ℝ) (univ.image fun z : I × I => |d z.1 z.2|)
  let t := s.filter (0 < ·)
  have hs : (1 : ℝ) ∈ s := mem_insert_self _ _
  have ht : (1 : ℝ) ∈ t := mem_filter.mpr ⟨hs, one_pos⟩
  obtain ⟨m, hm, hmin⟩ := t.exists_min_image id ⟨1, ht⟩
  obtain ⟨M, _, hmax⟩ := s.exists_max_image id ⟨1, hs⟩
  refine ⟨m, M, (mem_filter.mp hm).2, (hmin 1 ht).trans (hmax 1 hs), ?_⟩
  intro i j
  have hd : |d i j| ∈ s := mem_insert_of_mem (mem_image.mpr ⟨(i,j), mem_univ _, rfl⟩)
  refine ⟨(abs_le.mp (show |d i j| ≤ M from hmax _ hd)).1, fun hp => ?_⟩
  rw [abs_of_pos hp] at hd
  exact hmin _ (mem_filter.mpr ⟨hd, hp⟩)

theorem geometric_support {m M d : ℝ} {a b : ℕ} (hm : 0 < m) (hM : m ≤ M)
    (hd : -M ≤ d) (hg : 0 < d → m ≤ d)
    (hw : d ≤ 0 → b ≤ a) (hs : d < 0 → b < a) :
    let q := m / (m + M);
    -(q^b) ≤ -(q^a) + q^a / m * d := by
  intro q
  have hMp := hm.trans_le hM
  have hq : 0 < q := div_pos hm (by linarith)
  have h1 : q ≤ 1 := (div_le_iff₀ (by linarith : 0 < m + M)).mpr (by linarith)
  have ha := pow_pos hq a
  have hb := pow_pos hq b
  have hl := div_pos ha hm
  rcases lt_trichotomy d 0 with hn | he | hp
  · have hpow : q^a ≤ q^(b+1) := pow_le_pow_of_le_one hq.le h1 (hs hn)
    rw [pow_succ] at hpow
    have heq : q * (m + M) = m := div_mul_cancel₀ _ (by linarith)
    have hh : q^a * (m + M) ≤ q^b * m := by
      calc
        _ ≤ q^b * q * (m + M) := mul_le_mul_of_nonneg_right hpow (by linarith)
        _ = _ := by rw [mul_assoc, heq]
    have hh' : q^a / m * M ≤ q^b - q^a := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hm]
      linarith
    linarith [mul_le_mul_of_nonneg_left hd hl.le]
  · rw [he, mul_zero, add_zero]
    exact neg_le_neg (pow_le_pow_of_le_one hq.le h1 (hw he.le))
  · have hh := mul_le_mul_of_nonneg_left (hg hp) hl.le
    rw [div_mul_cancel₀ _ hm.ne'] at hh
    linarith

theorem garp_afriat (h : GARP D) : Afriat D := by
  obtain ⟨m, M, hm, hM, hd⟩ := gap_bounds
    (fun i j => cost (D.p i) (D.x j) - cost (D.p i) (D.x i))
  let q := m / (m + M);
  refine ⟨fun i => -(q^(reach D i).card), fun i => q^(reach D i).card / m,
    fun i => div_pos (pow_pos (div_pos hm (by linarith)) _) hm, ?_⟩
  intro i j
  exact geometric_support hm hM (hd i j).1 (hd i j).2
    (fun hw => card_le_card (sub_reach D (sub_nonpos.mp hw)))
    (fun hs => rank_drop D h (sub_neg.mp hs))
end RP
