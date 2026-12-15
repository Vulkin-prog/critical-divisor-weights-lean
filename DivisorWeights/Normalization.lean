module

public import DivisorWeights.Roots

/-! # Exact normalization without generating series or improper integrals -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace DivisorWeights
@[expose] public section

open Polynomial Lagrange
variable {d : ℕ} {v x a : Fin d → ℝ} {i j : Fin d} {P : ℝ[X]}

theorem at_origin (x : Fin d → ℝ) :
    (rise x).eval 0 = (nodal univ x).coeff 0 := by
  simp [rise, eval_finsetSum, ascPochhammer_eval_zero]

theorem poch_minus_one (n : ℕ) : eval (-1) (ascPochhammer ℝ (n+2)) = 0 := by
  induction n with
  | zero => norm_num [ascPochhammer_succ_eval]
  | succ n ih => rw [ascPochhammer_succ_eval, ih, zero_mul]

theorem at_minus_one (x : Fin d → ℝ) (hd : 0 < d) :
    (rise x).eval (-1) = (nodal univ x).coeff 0 - (nodal univ x).coeff 1 := by
  rw [rise, eval_finsetSum, sum_range_succ']
  obtain _|d := d
  · omega
  rw [sum_range_succ', sum_eq_zero]
  · simp; ring
  · intro j _
    rw [eval_mul, poch_minus_one, mul_zero]

theorem low_moments (hd : 0 < d) (h : gaussian x a) :
    (rise x).eval 1 = (nodal univ x).coeff 0 * gap x a 0 +
      (nodal univ x).coeff 1 * gap x a 1 ∧
    (rise x).eval 2 = (nodal univ x).coeff 0 * gap x a 1 := by
  constructor
  · have H := transform x a 0
    simp only [Nat.factorial_zero, Nat.cast_one, one_mul, Nat.cast_zero, zero_add,
      sum_range_succ'] at H
    obtain _|d := d
    · omega
    rw [sum_range_succ', sum_eq_zero] at H
    · rw [H]; ring
    · intro j hj
      have := mem_range.mp hj
      rw [gap_zero h (by omega) (by omega), mul_zero]
  · have H := transform x a 1
    rw [sum_eq_single_of_mem 0 (mem_range.mpr (Nat.succ_pos _))] at H
    · norm_num at H
      exact H
    · intro j hj hn
      have := mem_range.mp hj
      rw [gap_zero h (by omega) (by omega), mul_zero]

/-- The normalization in Appendix A from the finite moment equations alone. -/
theorem gaussian_normalization (hd : 0 < d) (h : gaussian x a) (hp : ∀ i, 0 < x i) :
    jet x a 0 = 8*d / (3*((d:ℝ)+1)*(d+2)) := by
  obtain ⟨h₁, h₂⟩ := low_moments hd h
  have H₁ := shift_rise hd h (-1)
  have H₂ := shift_rise hd h 0
  have H₃ := shift_rise hd h 1
  rw [neg_add_cancel, at_origin, at_minus_one x hd] at H₁
  rw [zero_add, h₁, at_origin] at H₂
  rw [show (1:ℝ)+1=2 by norm_num, h₂, h₁] at H₃
  have e : jet x a 0 = gap x a 0 - gap x a 1 := by
    simp only [jet, gap, moment, Nat.factorial_zero, Nat.factorial_one, Nat.cast_one,
      pow_one, Nat.cast_zero, pow_zero, mul_one, mul_zero, sub_zero, mul_sub, sum_sub_distrib]
    ring
  have hn : (nodal univ x).coeff 0 ≠ 0 := by
    rw [coeff_zero_eq_eval_zero]
    exact eval_nodal_not_at_node (fun i _ => (hp i).ne)
  rw [e, eq_div_iff (by positivity)]
  apply mul_left_cancel₀ hn
  linear_combination ((d:ℝ)+1)*(d+2) * gap x a 1 * H₁ -
    (4*d:ℝ) * H₂ + (3-d:ℝ)*(d+2) * H₃

end
end DivisorWeights
end
