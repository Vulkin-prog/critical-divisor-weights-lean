module

public import DivisorWeights.BasisData
public import DivisorWeights.Noise

/-! # A finite factorial transform for Gauss–Laguerre quadrature -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace DivisorWeights
public section

open Polynomial Lagrange
variable {d : ℕ} {v x a : Fin d → ℝ} {i j : Fin d} {P : ℝ[X]}

theorem degree_nodes (x : Fin d → ℝ) : (nodal univ x).natDegree = d := by
  simp [natDegree_nodal]

theorem top_nodes (x : Fin d → ℝ) : (nodal univ x).coeff d = 1 := by
  simpa only [degree_nodes] using (nodal_monic (s := univ) (v := x)).coeff_natDegree

theorem rise_monic (x : Fin d → ℝ) : (rise x).IsMonicOfDegree d := by
  have hu : (rise x).natDegree ≤ d := by
    refine natDegree_sum_le_of_forall_le _ _ (fun i hi => (natDegree_C_mul_le ..).trans ?_)
    rw [ascPochhammer_natDegree]
    exact Nat.le_of_lt_succ (mem_range.mp hi)
  have ht : (rise x).coeff d = 1 := by
    rw [rise, finsetSum_coeff, sum_eq_single_of_mem d (mem_range.mpr (Nat.lt_succ_self d)),
      coeff_C_mul, top_nodes, one_mul]
    · simpa only [ascPochhammer_natDegree] using (monic_ascPochhammer ℝ d).coeff_natDegree
    · intro j hj hn
      apply coeff_eq_zero_of_natDegree_lt
      refine lt_of_le_of_lt (natDegree_C_mul_le ..) ?_
      rw [ascPochhammer_natDegree]
      have := mem_range.mp hj
      omega
  exact ⟨le_antisymm hu (le_natDegree_of_ne_zero (by rw [ht]; norm_num)),
    monic_of_natDegree_le_of_coeff_eq_one d hu ht⟩

theorem moment_recurrence (x a : Fin d → ℝ) (k : ℕ) :
    ∑ j ∈ range (d+1), (nodal univ x).coeff j * moment x a (k+j) = 0 := by
  simp only [moment, mul_sum]
  rw [sum_comm]
  apply sum_eq_zero
  intro i _
  have H := congrArg (eval (x i)) (as_sum_range_C_mul_X_pow (nodal univ x))
  simp only [degree_nodes, eval_nodal_at_node (mem_univ i), eval_finsetSum, eval_mul,
    eval_C, eval_pow, eval_X] at H
  rw [← mul_zero (a i * x i^k), H, mul_sum]
  apply sum_congr rfl
  intro j _
  rw [pow_add]
  ring

/-- The transformed nodal polynomial is the exact recurrence error. -/
theorem transform (x a : Fin d → ℝ) (k : ℕ) :
    k.factorial * (rise x).eval (k+1 : ℝ) =
      ∑ j ∈ range (d+1), (nodal univ x).coeff j * gap x a (k+j) := by
  simp only [gap, mul_sub, sum_sub_distrib, moment_recurrence, sub_zero, rise,
    eval_finsetSum, eval_mul, eval_C, mul_sum]
  apply sum_congr rfl
  intro j _
  rw [← Nat.cast_add_one, ascPochhammer_nat_eq_natCast_ascFactorial, mul_left_comm,
    ← Nat.cast_mul, Nat.factorial_mul_ascFactorial]

end
end DivisorWeights
end
