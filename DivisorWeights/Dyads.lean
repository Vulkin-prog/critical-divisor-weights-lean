module

public import DivisorWeights.BasisData
public import DivisorWeights.Orientation

/-! # The exact Taylor identity in the paper's dyadic normalization -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace DivisorWeights
public section

open ArithmeticFunction PowerSeries
variable {a b c d m n k : ℕ} {L : ℝ}

theorem window_iff {X : ℝ} : m ∈ window X ↔ X < 24*(m:ℝ)+1 ∧ 24*(m:ℝ)+1 ≤ 2*X := by
  rw [window, mem_filter, mem_range, Nat.lt_succ_iff]
  exact and_iff_right_of_imp fun h => Nat.le_floor (by linarith [h.2, Nat.cast_nonneg (α := ℝ) m])

theorem positive_index {X : ℝ} (hX : 1 < X) (hm : m ∈ window X) : 0 < m := by
  have H := (window_iff.mp hm).1
  by_contra! hn
  rw [Nat.eq_zero_of_le_zero hn] at H
  norm_num at H
  linarith

/-- Every dyad with X>1 has the five vanishing coefficients. -/
theorem dyadic_initial {X : ℝ} (hX : 1 < X) (hk : k < 5) :
    coeff k (groupedDyad X) = 0 := by
  rw [groupedDyad, coeff_C_mul, map_sum, sum_eq_zero, mul_zero]
  intro m hm
  obtain ⟨h₁,h₂,_⟩ := grouped_identities m
  rw [coeff_C_mul, h₂, h₁, ← paired,
    initial_zeros (progression m (positive_index hX hm)) _ hk, mul_zero]

/-- The exact coefficient identity for the full signed sums, valid for real X>1. -/
theorem dyadic_fifth {X : ℝ} (hX : 1 < X) :
    coeff 5 (groupedDyad X) = 12 * (log 2)^2 * log 3 * coeff 0 (directDyad X) := by
  rw [groupedDyad, directDyad, coeff_C_mul, coeff_C_mul, map_sum, map_sum, mul_sum,
    mul_sum, mul_sum]
  apply sum_congr rfl
  intro m hm
  obtain ⟨h₁,h₂,_⟩ := grouped_identities m
  rw [coeff_C_mul, coeff_C_mul, h₂, h₁, ← paired]
  linear_combination (signFour (24*m+1) : ℝ) / X *
    fifth (progression m (positive_index hX hm)) (Real.log_pos hX)

end
end DivisorWeights
end
