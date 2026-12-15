module

public import DivisorWeights.Normalization

/-! # The two high moments and the first uncancelled derivative -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace DivisorWeights
@[expose] public section

open Polynomial Lagrange
variable {d : ℕ} {v x a : Fin d → ℝ} {i j : Fin d} {P : ℝ[X]}

theorem first_gap (h : gaussian x a) :
    gap x a (2*d+2) = (d+2).factorial * (rise x).eval (d+3 : ℝ) := by
  have H := transform x a (d+2)
  rw [sum_eq_single_of_mem d (mem_range.mpr (Nat.lt_succ_self _))] at H
  · rw [top_nodes, one_mul, show d+2+d = 2*d+2 by omega] at H
    push_cast at H
    rw [show (d:ℝ)+3 = (d:ℝ)+2+1 by ring]
    exact H.symm
  · intro j hj hn
    have := mem_range.mp hj
    rw [gap_zero h (by omega) (by omega), mul_zero]

theorem next_nodes (x : Fin d → ℝ) (hd : 0 < d) :
    (nodal univ x).coeff (d-1) = -∑ i, x i := by
  have H := nextCoeff_of_natDegree_pos (p := nodal univ x) (by rwa [degree_nodes])
  rw [degree_nodes] at H
  rw [← H, nodal_eq, prod_X_sub_C_nextCoeff]

theorem second_gap (hd : 0 < d) (h : gaussian x a) :
    gap x a (2*d+3) - (∑ i, x i) * gap x a (2*d+2) =
      (d+3).factorial * (rise x).eval (d+4 : ℝ) := by
  have H := transform x a (d+3)
  rw [sum_range_succ, sum_eq_single_of_mem (d-1) (mem_range.mpr (by omega))] at H
  · rw [top_nodes, one_mul, next_nodes x hd, show d+3+d = 2*d+3 by omega,
      show d+3+(d-1) = 2*d+2 by omega] at H
    push_cast at H
    rw [show (d:ℝ)+4 = (d:ℝ)+3+1 by ring, H]
    ring
  · intro j hj hn
    have := mem_range.mp hj
    rw [gap_zero h (by omega) (by omega), mul_zero]

theorem first_gap_pos (hd : 0 < d) (h : gaussian x a) :
    0 < gap x a (2*d+2) := by
  rw [first_gap h, rise_roots hd h, eval_nodal]
  refine mul_pos (by positivity) (prod_pos fun i _ => sub_pos.mpr ?_)
  exact add_lt_add_left (by exact_mod_cast i.isLt) 3

/-- Exact ratio of the second missed moment to the first. -/
theorem gap_ratio (hd : 0 < d) (h : gaussian x a) :
    gap x a (2*d+3) = (((d:ℝ)+3)*(d+1) + ∑ i, x i) * gap x a (2*d+2) := by
  have H := second_gap hd h
  have R := shift_rise hd h (d+3)
  rw [show (d:ℝ)+3-2-d = 1 by ring, one_mul, show (d:ℝ)+3+1 = (d:ℝ)+4 by ring] at R
  rw [R, Nat.factorial_succ, Nat.cast_mul] at H
  rw [first_gap h] at H ⊢
  push_cast at H
  linear_combination H

theorem jet_moments (x a : Fin d → ℝ) (k : ℕ) :
    jet x a k = ((2:ℝ)*k+1) * gap x a (2*k) - gap x a (2*k+1) := by
  simp only [gap, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one]
  unfold moment
  rw [show ∀ A B C D : ℝ, A*(B-C) - (A*B-D) = D-A*C by intros; ring,
    mul_sum, ← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  rw [pow_succ, pow_mul]
  ring

end
end DivisorWeights
end
