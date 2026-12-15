module

public import DivisorWeights.BasisData
public import DivisorWeights.Rule

/-! # Exactness at stationary nodes -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace DivisorWeights
public section

open Polynomial Lagrange
variable {d : ℕ} {v x a : Fin d → ℝ} {i j : Fin d} {P : ℝ[X]}

theorem weights_pos (hv : Function.Injective (fun j => x j ^ 2))
    (hp : ∀ i, 0 < x i) (i : Fin d) : 0 < weights x i := by
  have h : ∀ j ∈ (univ : Finset (Fin d)), (0 : ℝ) ≠ x j ^ 2 :=
    fun j _ => (sq_pos_of_pos (hp j)).ne
  unfold weights
  rw [eval_basis_not_at_node (mem_univ i) (h i (mem_univ i))]
  exact half_pos (sq_pos_of_ne_zero (mul_ne_zero (eval_nodal_not_at_node h)
    (mul_ne_zero (nodalWeight_ne_zero hv.injOn (mem_univ i))
      (inv_ne_zero (sub_ne_zero.mpr (h i (mem_univ i)))))))

/-- The Hermite identity collapses to the required derivative rule. -/
theorem stationary_rule (hv : Function.Injective (fun j => x j ^ 2))
    (hs : stationary x) (hp : P.natDegree < 2*d) :
    rule (fun i => x i ^ 2) x (weights x) P = P.eval 0 := by
  conv => rhs; rw [hermite hv hp, eval_finsetSum]
  apply sum_congr rfl
  intro i _
  simp only [piece, eval_mul, eval_pow, eval_C, eval_add, eval_sub, eval_X, weights]
  have H := hs i
  linear_combination (eval 0 (Lagrange.basis univ (fun j => x j ^ 2) i)) ^ 2 *
    P.eval (x i ^ 2) / 2 * H

/-- All cancellations and the first nonzero jet, in one formula. -/
theorem stationary_jets (hd : 0 < d) (hv : Function.Injective (fun j => x j ^ 2))
    (hs : stationary x) :
    jet x (weights x) 0 = 1 ∧ (∀ k, 0 < k → k < 2*d → jet x (weights x) k = 0) ∧
    jet x (weights x) (2*d) = -(∏ i, -(x i ^ 2)) ^ 2 := by
  have H (k : ℕ) (hk : k < 2*d) : jet x (weights x) k = 0 ^ k := by
    rw [← rule_jet, stationary_rule hv hs (by simpa using hk), eval_pow, eval_X]
  have h₀ := H 0 (by omega)
  rw [pow_zero] at h₀
  have hz : ∀ k, 0 < k → k < 2*d → jet x (weights x) k = 0 :=
    fun k h hk => (H k hk).trans (zero_pow h.ne')
  exact ⟨h₀, hz, by rw [forced_jet hd hz, h₀, mul_one]⟩

end
end DivisorWeights
end
