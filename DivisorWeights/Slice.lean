module

public import DivisorWeights.Simplex
public import Mathlib.Analysis.Calculus.Deriv.Mul

/-! # The local maximum and its logarithmic derivative -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace DivisorWeights
@[expose] public section

open Polynomial Lagrange
variable {d : ℕ} {v x a : Fin d → ℝ} {i j : Fin d} {P : ℝ[X]}

open Function in
theorem slice_identity {h : ℝ} (hx : ∀ j, v j = h*x j) (hs : h = 1 - ∑ j, v j)
    (hv : Function.Injective (fun j => x j ^ 2)) (i : Fin d) (y : ℝ) :
    objective (update v i (h*y)) * x i^3 =
    objective v * ((1+x i-y)*y^3 * (eval (y^2)
      (Lagrange.basis univ (fun j => x j ^ 2) i))^2) := by
  have S : 1 - ∑ j, update v i (h*y) j = h*(1+x i-y) := by
    rw [← add_sum_erase _ _ (mem_univ i), update_self,
      sum_congr rfl (g := v) (fun _ hj => update_of_ne (mem_erase.mp hj).1 _ _)]
    rw [← add_sum_erase _ _ (mem_univ i), hx] at hs
    linarith
  have E : (∏ j, update v i (h*y) j) * x i = (∏ j, v j) * y := by
    rw [← mul_prod_erase _ _ (mem_univ i), update_self,
      prod_congr rfl (g := v) (fun _ hj => update_of_ne (mem_erase.mp hj).1 _ _),
      ← mul_prod_erase _ v (mem_univ i), hx]
    ring
  unfold objective
  rw [S, ← hs, volume_change hx hv]
  linear_combination h * (1+x i-y) * (∏ j, row v j) *
    (Polynomial.eval (y^2) (Lagrange.basis univ (fun j => x j ^ 2) i))^2 *
    congrArg (fun t : ℝ => t^3) E

theorem slice_maximum {h : ℝ} (hp : ∀ i, 0 < v i) (hh : 0 < h)
    (hx : ∀ j, v j = h*x j) (hs : h = 1 - ∑ j, v j)
    (hv : Function.Injective (fun j => x j ^ 2))
    (hv' : Function.Injective (fun j => v j ^ 2))
    (hm : IsMaxOn objective (Set.Icc 0 1) v) (i : Fin d) :
    IsLocalMax (fun y : ℝ => (1+x i-y)*y^3 *
      (eval (y^2) (Lagrange.basis univ (fun j => x j ^ 2) i))^2) (x i) := by
  have h₀ (j) : v j < 1 := lt_of_le_of_lt
    (single_le_sum (f := v) (fun k _ => (hp k).le) (mem_univ j)) (by linarith)
  have hz : 0 < x i := pos_of_mul_pos_right ((hx i) ▸ hp i : 0 < h*x i) hh.le
  have h₁ : x i < 1/h := (lt_div_iff₀' hh).mpr ((hx i) ▸ h₀ i)
  filter_upwards [Ioo_mem_nhds hz h₁] with y hy
  have H : Function.update v i (h*y) ∈ Set.Icc (0 : Fin d → ℝ) 1 := by
    constructor <;> intro j <;> by_cases hj : j = i
    · simpa [hj] using (mul_pos hh hy.1).le
    · simpa [Function.update_of_ne hj] using (hp j).le
    · simpa [hj] using ((lt_div_iff₀' hh).mp hy.2).le
    · simpa [Function.update_of_ne hj] using (h₀ j).le
  have H' := mul_le_mul_of_nonneg_right (hm H) (pow_pos hz 3).le
  rw [slice_identity hx hs hv] at H'
  simp only [eval_basis_self hv.injOn (mem_univ i), one_pow, mul_one, add_sub_cancel_right, one_mul]
  exact le_of_mul_le_mul_left H' (objective_pos hp (by linarith) hv')

theorem critical_slice {t : ℝ} (ht : 0 < t) (hP : P.eval (t^2) = 1)
    (hm : IsLocalMax (fun y : ℝ => (1+t-y)*y^3 * (eval (y^2) P)^2) t) :
    t - 3 = 4 * t^2 * eval (t^2) (derivative P) := by
  have h := hasDerivAt_id' t
  have H := hm.hasDerivAt_eq_zero ((HasDerivAt.fun_mul (h.const_sub (1+t)) (h.fun_pow 3)).fun_mul
    (((P.hasDerivAt _).comp t (h.fun_pow 2)).fun_pow 2))
  norm_num [Function.comp_def, hP] at H
  apply mul_left_cancel₀ (sq_pos_of_pos ht).ne'
  linear_combination -H

end
end DivisorWeights
end
