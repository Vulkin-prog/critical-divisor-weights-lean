module

public import DivisorWeights.Support

/-! # Attainment and the two distribution regimes -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace DivisorWeights
@[expose] public section

open Polynomial Lagrange
variable {d : ℕ} {v x a : Fin d → ℝ} {i j : Fin d} {P : ℝ[X]}

theorem rate_flip (θ t u : ℝ) : rate θ t u = rate θ u t := by
  unfold rate
  rw [add_comm t u, min_comm t u, max_comm t u]

theorem rate_bound {θ x y t u : ℝ} (h : polygon θ x y) (ht : 0 ≤ t) (hu : 0 ≤ u) :
    rate θ t u ≤ t*x + u*y := by
  obtain ⟨hx,_,hy,_,h₁,h₂⟩ := h
  unfold rate
  split
  · rw [add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left hx ht) (mul_le_mul_of_nonneg_left hy hu)
  rcases le_total t u with H|H
  · rw [min_eq_left H, max_eq_right H]
    rcases le_total (6*u) (7*t) with h|h
    · exact min_le_of_left_le (diagonal_lower h₁ h₂ h (by linarith))
    · exact min_le_of_right_le (side_lower h₂ hy ht h)
  · rw [min_eq_right H, max_eq_left H]
    rcases le_total (6*t) (7*u) with h|h
    · exact min_le_of_left_le (diagonal_lower h₁ h₂ (by linarith) h)
    · apply min_le_of_right_le
      rw [add_comm (t*x)]
      exact side_lower (by linarith : 6*y+7*x ≥ 7) hx hu h

theorem rate_attained {θ : ℝ} (t u : ℝ) (hθ : 1/2 ≤ θ) (hh : θ ≤ 1) :
    ∃ x y, polygon θ x y ∧ t*x+u*y = rate θ t u := by
  unfold rate
  split
  · exact ⟨θ, θ, by unfold polygon; repeat' first | constructor | linarith, by ring⟩
  · next H =>
    rcases le_total ((t+u)*(7/13)) (min t u * (7-7*θ)/6 + max t u * θ) with he|he
    · rw [min_eq_left he]
      exact ⟨7/13,7/13,by unfold polygon; repeat' first | constructor | linarith,by ring⟩
    rw [min_eq_right he]
    have hp : polygon θ ((7-7*θ)/6) θ := by
      unfold polygon
      repeat' first | constructor | linarith
    rcases le_total t u with ht|ht
    · rw [min_eq_left ht, max_eq_right ht]
      exact ⟨_, _, hp, by ring⟩
    · rw [min_eq_right ht, max_eq_left ht]
      exact ⟨_, _, (polygon_flip ..).mp hp, by ring⟩

/-- The exact directional minimum, including the full conditional interval of levels. -/
theorem directional {θ t u : ℝ} (hθ : 1/2 ≤ θ) (hh : θ ≤ 1) (ht : 0 ≤ t) (hu : 0 ≤ u) :
    IsLeast {r : ℝ | ∃ x y, polygon θ x y ∧ t*x+u*y = r} (rate θ t u) := by
  refine ⟨rate_attained t u hθ hh, ?_⟩
  rintro _ ⟨_,_,h,rfl⟩
  exact rate_bound h ht hu

/-- This specializes to the published formula without a distribution conjecture. -/
theorem unconditional_rate (t u : ℝ) :
    rate (1/2) t u = min (7*(min t u + max t u)/13) (max t u/2 + 7*min t u/12) := by
  rw [rate, ite_eq_right (by norm_num : ¬(7/13 : ℝ) ≤ 1/2), min_add_max]
  congr 1 <;> ring

end
end DivisorWeights
end
