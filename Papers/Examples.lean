import Papers.Frontier
import Mathlib.Order.Interval.Finset.Fin

open Finset Relation
noncomputable section
namespace RP
variable {I : Type} [DecidableEq I]

def unitBundle (j g : I) : ℝ := if g = j then 1 else 0

variable [Fintype I]

theorem unit_cost (p : I → ℝ) (j : I) : cost p (unitBundle j) = p j := by
  simp [cost, unitBundle]

def market (w : I → I → ℝ) (hw : ∀ i j, 0 < w i j) : Data I I where
  p := w
  x := unitBundle
  positive := hw
  feasible := by intros; unfold unitBundle; split <;> norm_num
  budget := by intro i; rw [unit_cost]; exact hw i i

theorem market_ratio {w : I → I → ℝ} (hw : ∀ i j, 0 < w i j) (i j : I)
    (hd : w i i = 1) : ratio (market w hw) i j = w i j := by
  simp [ratio, market, unit_cost, hd]

variable {n : ℕ}

def Arrow (i j : Fin n) :=
  (i.val = 0 ∧ j.val = 1) ∨ (i.val = 1 ∧ j.val = 2) ∨ (i.val = 2 ∧ j.val = 0)

def trianglePrice (i j : Fin n) : ℝ := by
  classical
  exact if i = j then 1 else if Arrow i j then 1/2 else 2

def triangle (n : ℕ) := market (trianglePrice (n := n)) (by
  intro i j
  unfold trianglePrice
  split_ifs <;> norm_num)

theorem triangle_weak (i j : Fin n) : R (triangle n) i j ↔ i = j ∨ Arrow i j := by
  simp only [R, triangle, market, unit_cost, trianglePrice, if_true]
  split_ifs <;> (norm_num; tauto)

theorem triangle_strict {i j : Fin n} (ha : Arrow i j) : P (triangle n) i j := by
  have hn : i ≠ j := by unfold Arrow at ha; omega
  simp [P, triangle, market, unit_cost, trianglePrice, hn, ha]
  norm_num

theorem warp_separation (hn : 3 ≤ n) :
    WARP (triangle n) ∧ ¬ SARP (triangle n) ∧ ¬ GARP (triangle n) := by
  have hw : WARP (triangle n) := by
    intro i j hij hji
    rw [triangle_weak] at hij hji
    have he : i = j := by unfold Arrow at *; omega
    rw [he]
  have hg : ¬ GARP (triangle n) := by
    let a : Fin n := ⟨0, by omega⟩
    let b : Fin n := ⟨1, by omega⟩
    let c : Fin n := ⟨2, by omega⟩
    have hab : R (triangle n) a b := (triangle_weak _ _).mpr (.inr (.inl ⟨rfl,rfl⟩))
    have hbc : R (triangle n) b c := (triangle_weak _ _).mpr (.inr (.inr (.inl ⟨rfl,rfl⟩)))
    exact fun h => h a c (.tail (.single hab) hbc) (triangle_strict (.inr (.inr ⟨rfl,rfl⟩)))
  exact ⟨hw, fun hs => hg (sarp_garp _ hs), hg⟩

def flatMarket := market (fun _ _ : Fin 2 => (1 : ℝ)) (fun _ _ => one_pos)

theorem garp_separation : GARP flatMarket ∧ ¬ WARP flatMarket := by
  constructor
  · intro i j _
    simp [P, flatMarket, market, unit_cost]
  · intro h
    have hw (i j : Fin 2) : R flatMarket i j := by
      simp [R, flatMarket, market, unit_cost]
    have he := congrFun (h 0 1 (hw 0 1) (hw 1 0)) 0
    norm_num [flatMarket, market, unitBundle] at he
end RP
