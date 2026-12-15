module

public import DivisorWeights.BasisData
public import DivisorWeights.Optimal

/-! # Simultaneous observability of the target and all unrestricted samples -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace DivisorWeights
public section

open Polynomial Lagrange
variable {d : ℕ} {v x a : Fin d → ℝ} {i j : Fin d} {P : ℝ[X]}

/-- No nonzero vector of weights can kill *all* higher jets through order 4d+1. -/
theorem jet_independence (hp : ∀ i, 0 < x i) (hi : Function.Injective x)
    (hz : ∀ k, 0 < k → k ≤ 2*d → jet x a k = 0) (i : Fin d) : a i = 0 := by
  have hd : 0 < d := Nat.zero_lt_of_lt i.isLt
  have h₀ : jet x a 0 = 0 := by
    by_contra! hn
    obtain ⟨k, h, hl, hf⟩ := jet_limit hd (fun i => (hp i).ne') hn
    exact hf (hz k h hl)
  have hv := square_injective hp hi
  let P := X - C (x i ^ 2)
  have H := rule_exact (fun k h hl => hz k h hl.le) (lt_of_le_of_lt
    (piece_degree hv P i) (by omega))
  rw [isolate hv, h₀, mul_zero] at H
  simp only [P, map_sub, eval_sub, eval_X, eval_C, derivative_X, derivative_C,
    sub_zero, eval_one, sub_self, mul_zero, mul_one, zero_sub] at H
  exact (mul_eq_zero.mp H).resolve_right (neg_ne_zero.mpr
    (mul_ne_zero (by norm_num) (sq_pos_of_pos (hp i)).ne'))

/-- These d+1 rows have full row rank, regardless of any early jet degeneracy. -/
theorem response_independent (hp : ∀ i, 0 < x i) (hi : Function.Injective x) :
    LinearIndependent ℝ (response x).row := by
  rw [Fintype.linearIndependent_iff]
  intro b hb
  have R (k : ℕ) (hk : k ≤ 2*d) :
      b none * (if k = 0 then 1 else 0) + jet x (fun i => b (some i)) k = 0 := by
    have H := congrFun hb ⟨k, Nat.lt_succ_of_le hk⟩
    simpa only [Finset.sum_apply, Fintype.sum_option, Pi.smul_apply, smul_eq_mul,
      Pi.zero_apply, Matrix.row, response, Matrix.of_apply, jet, mul_assoc] using H
  have H := jet_independence (a := fun i => b (some i)) hp hi (by
    intro k h hk
    simpa only [ite_eq_right h.ne', mul_zero, zero_add] using R k hk)
  rintro (_|i)
  · simp [jet, H] at R
    exact R
  · exact H i

/-- There is an exact right inverse for the truncated odd jets. -/
theorem response_inverse (hp : ∀ i, 0 < x i) (hi : Function.Injective x) :
    ∃ B : Matrix (Fin (2*d+1)) (Option (Fin d)) ℝ, response x * B = 1 :=
  Matrix.mulVec_surjective_iff_exists_right_inverse.mp
    (response_independent hp hi).mulVec_surjective

end
end DivisorWeights
end
