module

public import DivisorWeights.BasisData
public import DivisorWeights.HighMoments

/-! # Orders and gains of the published Gaussian rule -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace DivisorWeights
public section

open Polynomial Lagrange
variable {d : ℕ} {v x a : Fin d → ℝ} {i j : Fin d} {P : ℝ[X]}

theorem lift_cancel (x a : Fin d → ℝ) :
    (fun i => liftWeights x a i * exp (-x i)) = a := by
  funext i
  rw [liftWeights, mul_assoc, ← exp_add, add_neg_cancel, exp_zero, mul_one]

/-- The original Gaussian probes annihilate the first d higher odd derivatives. -/
theorem gaussian_jets (h : gaussian x a) {k : ℕ} (hk : 0 < k) (hl : k ≤ d) :
    jet x a k = 0 := by
  rw [jet_moments, gap_zero h (by omega) (by omega), gap_zero h (by omega) (by omega)]
  ring

theorem gaussian_miss (hd : 0 < d) (h : gaussian x a) (hp : ∀ i, 0 < x i) :
    jet x a (d+1) < 0 := by
  rw [jet_moments, Nat.mul_add, Nat.mul_one, gap_ratio hd h, ← sub_mul]
  apply mul_neg_of_neg_of_pos _ (first_gap_pos hd h)
  push_cast
  have hs := sum_nonneg (s := univ) fun i _ => (hp i).le
  have hd' : 0 < (d : ℝ) := by positivity
  nlinarith

/-- The first nonzero odd derivative is exactly the one in Proposition A.2. -/
theorem gaussian_order (hd : 0 < d) (h : gaussian x a) (hp : ∀ i, 0 < x i) :
    beta x (liftWeights x a) = -(8*d / (3*((d:ℝ)+1)*(d+2))) ∧
    (∀ k, k ≤ d → iteratedDeriv (2*k+1) (test x (liftWeights x a)) (1/2) = 0) ∧
    iteratedDeriv (2*d+3) (test x (liftWeights x a)) (1/2) < 0 := by
  refine ⟨by rw [beta_jet, lift_cancel, gaussian_normalization hd h hp], ?_, ?_⟩
  · intro k hk
    rcases k.eq_zero_or_pos with rfl|h'
    · exact test_first _ _
    rw [test_odd _ _ h', lift_cancel, gaussian_jets h h' hk, mul_zero]
  · rw [show 2*d+3 = 2*(d+1)+1 by omega, test_odd _ _ (by omega), lift_cancel]
    exact mul_neg_of_pos_of_neg (by positivity) (gaussian_miss hd h hp)

theorem lift_mass (hd : 0 < d) (h : gaussian x a) (hp : ∀ i, 0 < x i) (ha : ∀ i, 0 < a i) :
    (2:ℝ)*d < ∑ i, liftWeights x a i := by
  calc
    (2:ℝ)*d = ∑ j ∈ range (2*d), moment x a (j+2) / ((j+2).factorial : ℝ) := by
      rw [sum_congr rfl (g := fun _ => (1:ℝ)) (fun j hj => by
        have := mem_range.mp hj
        rw [h _ (by omega) (by omega), div_self (by positivity)])]
      simp
    _ = ∑ i, a i * (∑ j ∈ range (2*d), x i ^ (j+2) / ((j+2).factorial : ℝ)) := by
      simp only [moment, div_eq_mul_inv, sum_mul, mul_sum, mul_assoc]
      rw [sum_comm]
    _ < _ := by
      have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
      apply sum_lt_sum_of_nonempty univ_nonempty
      intro i _
      apply mul_lt_mul_of_pos_left _ (ha i)
      apply lt_of_lt_of_le _ (sum_le_exp_of_nonneg (hp i).le (2*d+2))
      rw [sum_range_succ', sum_range_succ']
      have := hp i
      exact lt_add_of_lt_of_nonneg (lt_add_of_pos_right _ (by positivity)) (by positivity)

/-- Quadratic lower bound for the cost of independent Gaussian readings. -/
theorem gaussian_gain (hd : 0 < d) (h : gaussian x a) (hp : ∀ i, 0 < x i) (ha : ∀ i, 0 < a i) :
    3*((d:ℝ)+1)*(d+2)/4 < (∑ i, liftWeights x a i) / |beta x (liftWeights x a)| := by
  rw [(gaussian_order hd h hp).1, abs_neg, abs_of_pos (by positivity), lt_div_iff₀ (by positivity)]
  convert lift_mass hd h hp ha using 1
  field_simp
  ring

end
end DivisorWeights
end
