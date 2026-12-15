module

public import DivisorWeights.BasisData
public import DivisorWeights.Stationary

/-! # The one-coordinate variation of a squared Vandermonde -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace DivisorWeights
public section

open Polynomial Lagrange
variable {d : ℕ} {v x a : Fin d → ℝ} {i j : Fin d} {P : ℝ[X]}

open Function

theorem row_change (v : Fin d → ℝ) (i : Fin d) (y : ℝ) (r : Fin d → ℝ)
    (hr : ∀ j, j ≠ i → |y^2 - v j^2| = |v i^2 - v j^2| * r j) :
    ∏ j, row (update v i y) j = (∏ j, row v j) * (∏ j ∈ univ.erase i, r j)^2 := by
  have h₀ : row (update v i y) i = row v i * ∏ j ∈ univ.erase i, r j := by
    rw [row, row, ← prod_mul_distrib]
    apply prod_congr rfl
    intro j hj
    have h := (mem_erase.mp hj).1
    rw [update_self, update_of_ne h, hr j h]
  have h₁ (j : Fin d) (hj : j ∈ univ.erase i) : row (update v i y) j = row v j * r j := by
    have h := (mem_erase.mp hj).1
    have h' : i ∈ univ.erase j := mem_erase.mpr ⟨h.symm, mem_univ _⟩
    rw [row, row, ← mul_prod_erase _ _ h', ← mul_prod_erase _ (fun k => |v j^2-v k^2|) h',
      update_self, update_of_ne h, abs_sub_comm, hr j h, abs_sub_comm (v j^2), mul_right_comm]
    congr 2
    apply prod_congr rfl
    intro k hk
    rw [update_of_ne (mem_erase.mp hk).1]
  rw [← mul_prod_erase _ _ (mem_univ i), h₀, prod_congr rfl h₁, prod_mul_distrib,
    ← mul_prod_erase _ (row v) (mem_univ i)]
  ring

theorem volume_change {h : ℝ} (hx : ∀ j, v j = h*x j)
    (hv : Function.Injective (fun j => x j ^ 2)) (i : Fin d) (y : ℝ) :
    ∏ j, row (update v i (h*y)) j = (∏ j, row v j) *
      (eval (y^2) (Lagrange.basis univ (fun j => x j ^ 2) i))^2 := by
  rw [← sq_abs (Polynomial.eval _ _), Lagrange.basis, eval_prod, abs_prod]
  apply row_change
  intro j hj
  simp only [basisDivisor, eval_mul, eval_C, eval_sub, eval_X, hx]
  rw [← abs_mul]
  congr 1
  have hne := sub_ne_zero.mpr (show x i^2 ≠ x j^2 from hv.ne hj.symm)
  field_simp

end
end DivisorWeights
end
