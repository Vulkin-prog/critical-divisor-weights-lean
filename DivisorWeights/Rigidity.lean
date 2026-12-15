module

public import DivisorWeights.Existence

/-! # Necessity of the Hermite design -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace DivisorWeights
@[expose] public section

open Polynomial Lagrange
variable {d : ℕ} {v x a : Fin d → ℝ} {i j : Fin d} {P : ℝ[X]}

/-- A single first-order Hermite contribution isolates both coefficients at its node. -/
theorem isolate (hv : Function.Injective v) (x a : Fin d → ℝ) (P : ℝ[X]) (i : Fin d) :
    rule v x a (piece v P i) = a i * ((x i - 1) * P.eval (v i) -
      2 * v i * eval (v i) (derivative P)) := by
  rw [rule, sum_eq_single_of_mem i (mem_univ i)]
  · simp [piece, derivative_mul, derivative_pow, eval_basis_self hv.injOn (mem_univ i)]
  · intro j _ h
    simp [piece, derivative_mul, derivative_pow, eval_basis_of_ne h.symm (mem_univ j)]

theorem isolated_identity (hv : Function.Injective (fun j => x j ^ 2)) (h₀ : jet x a 0 = 1)
    (hz : ∀ k, 0 < k → k < 2*d → jet x a k = 0) (P : ℝ[X]) (i : Fin d) :
    a i * ((x i - 1) * P.eval (x i^2) - 2 * x i^2 * eval (x i^2) (derivative P)) =
      2 * weights x i * (P.eval (x i^2) - x i^2 *
        (eval (x i^2) (derivative P) -
        2 * eval (x i^2) (derivative (Lagrange.basis univ (fun j => x j ^ 2) i)) *
          P.eval (x i^2))) := by
  have h := i.isLt
  rw [← isolate hv, rule_exact hz (lt_of_le_of_lt (piece_degree hv P i) (by omega)), h₀]
  simp only [piece, weights, eval_add, eval_mul, eval_pow, eval_X, eval_sub, eval_C]
  ring

/-- A normalized rule attaining all cancellations has no freedom left in the weights
or in the stationarity equations. -/
theorem forced_design (hp : ∀ i, 0 < x i) (hv : Function.Injective x) (h₀ : jet x a 0 = 1)
    (hz : ∀ k, 0 < k → k < 2*d → jet x a k = 0) :
    a = weights x ∧ stationary x := by
  have hi := square_injective hp hv
  have ha : a = weights x := by
    funext i
    have H := isolated_identity hi h₀ hz (X - C (x i^2)) i
    simp only [map_sub, eval_sub, eval_X, eval_C, derivative_X, derivative_C, sub_zero,
      eval_one] at H
    apply mul_right_cancel₀ (sq_pos_of_pos (hp i)).ne'
    linear_combination -H/2
  subst a
  refine ⟨rfl, fun i => ?_⟩
  have H := isolated_identity hi h₀ hz 1 i
  simp only [eval_one, derivative_one, eval_zero] at H
  apply mul_left_cancel₀ (weights_pos hi hp i).ne'
  linear_combination H

/-- The diagonal derivative of the cardinal polynomial is the reciprocal-gap sum. -/
theorem slope_formula (hv : Function.Injective v) (i : Fin d) :
    eval (v i) (derivative (Lagrange.basis univ v i)) =
      ∑ j ∈ univ.erase i, (v i - v j)⁻¹ := by
  rw [Lagrange.basis, derivative_prod_finset, eval_finsetSum]
  apply sum_congr rfl
  intro j _
  rw [eval_mul, eval_prod, prod_eq_one (fun k hk => eval_basisDivisor_left_of_ne
    (hv.ne (mem_erase.mp (mem_erase.mp hk).2).1.symm))]
  simp [basisDivisor, derivative_mul]

theorem gap_equation (hp : ∀ i, 0 < x i) (hv : Function.Injective x)
    (hs : stationary x) (i : Fin d) :
    x i - 3 = 4 * ∑ j ∈ univ.erase i, x i ^ 2 / (x i ^ 2 - x j ^ 2) := by
  rw [hs i, slope_formula (square_injective hp hv), mul_assoc, mul_sum]
  simp only [div_eq_mul_inv]

end
end DivisorWeights
end
