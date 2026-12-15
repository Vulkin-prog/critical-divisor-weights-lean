module

public import DivisorWeights.BasisData
public import DivisorWeights.Hermite

/-! # The linear functional of the odd jets -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace DivisorWeights
public section

open Polynomial Lagrange
variable {d : ℕ} {v x a : Fin d → ℝ} {i j : Fin d} {P : ℝ[X]}

/-- Evaluation of the derivative rule on a monomial. -/
theorem monomial_rule (v x a : Fin d → ℝ) (k : ℕ) :
    rule v x a (X ^ k) = ∑ i, a i * v i ^ k * (x i - 1 - 2 * k) := by
  apply sum_congr rfl
  intro i _
  cases k <;> simp only [derivative_pow, derivative_X, Nat.add_sub_cancel, eval_mul,
    eval_pow, eval_X, eval_C, eval_one, Nat.cast_zero, Nat.cast_add, Nat.cast_one] <;> ring

theorem rule_jet (x a : Fin d → ℝ) (k : ℕ) :
    rule (fun i => x i ^ 2) x a (X ^ k) = jet x a k :=
  monomial_rule ..

theorem rule_sub (v x a : Fin d → ℝ) (P Q : ℝ[X]) :
    rule v x a (P - Q) = rule v x a P - rule v x a Q := by
  unfold rule
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  simp only [eval_sub, map_sub]
  ring

theorem rule_expansion (v x a : Fin d → ℝ) (P : ℝ[X]) :
    rule v x a P = ∑ k ∈ range (P.natDegree+1), P.coeff k * rule v x a (X ^ k) := by
  conv => lhs; rw [as_sum_range_C_mul_X_pow P]
  unfold rule
  simp only [eval_finsetSum, map_sum, mul_sum, ← sum_sub_distrib]
  rw [sum_comm]
  apply sum_congr rfl
  intro k _
  apply sum_congr rfl
  intro i _
  simp only [eval_mul, eval_C, derivative_mul, derivative_C, zero_mul, zero_add]
  ring

theorem rule_square (v x a : Fin d → ℝ) :
    rule v x a (nodal univ v ^ 2) = 0 := by
  apply sum_eq_zero
  intro i _
  simp [derivative_pow, eval_nodal_at_node (mem_univ i)]

theorem rule_exact (hz : ∀ k, 0 < k → k < 2*d → jet x a k = 0)
    (hp : P.natDegree < 2*d) :
    rule (fun i => x i ^ 2) x a P = P.eval 0 * jet x a 0 := by
  rw [rule_expansion, sum_eq_single_of_mem 0 (mem_range.mpr (Nat.succ_pos _)), rule_jet,
    coeff_zero_eq_eval_zero]
  intro k hk h
  rw [rule_jet, hz k (Nat.pos_of_ne_zero h) (lt_of_le_of_lt
    (Nat.le_of_lt_succ (mem_range.mp hk)) hp), mul_zero]

/-- Universal obstruction for all real weights, even with repeated nodes.
After cancelling indices 1 to 2d−1, the jet of index 2d is forced. -/
theorem forced_jet (hd : 0 < d) (hz : ∀ k, 0 < k → k < 2*d → jet x a k = 0) :
    jet x a (2*d) = -(∏ i, -(x i ^ 2)) ^ 2 * jet x a 0 := by
  have H := rule_exact hz (remove_top hd (fun i => x i ^ 2))
  rw [rule_sub, rule_square, sub_zero, rule_jet, eval_sub, eval_pow, eval_X,
    zero_pow (show 2*d ≠ 0 by omega), zero_sub, eval_pow, eval_nodal] at H
  simpa only [zero_sub] using H

end
end DivisorWeights
end
