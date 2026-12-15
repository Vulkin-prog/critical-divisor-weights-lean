module

public import DivisorWeights.BasisData
public import DivisorWeights.Derivatives

/-! # Optimal cancellation for the actual even-sector target -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace DivisorWeights
public section

open Polynomial Lagrange
variable {d : ℕ} {v x a : Fin d → ℝ} {i j : Fin d} {P : ℝ[X]}

/-- The damping in the odd jets changes the sign of the linear coefficient. -/
theorem beta_jet (x a : Fin d → ℝ) :
    beta x a = -jet x (fun i => a i * exp (-x i)) 0 := by
  rw [beta, jet, ← sum_neg_distrib]
  apply sum_congr rfl
  intro i _
  simp only [pow_zero, Nat.cast_zero]
  ring

/-- Positive smoothing weights give a corrected test with first nonzero odd derivative
exactly of order 4d+1. In the paper's variables the unrestricted probes are B(2xᵢ). -/
theorem optimal_test (hd : 0 < d) :
    ∃ x a : Fin d → ℝ, (∀ i, 0 < x i) ∧ Function.Injective x ∧
      (∀ i, 0 < a i) ∧ beta x a = -1 ∧
      (∀ k, k < 2*d → iteratedDeriv (2*k+1) (test x a) (1/2) = 0) ∧
      iteratedDeriv (4*d+1) (test x a) (1/2) < 0 := by
  obtain ⟨x, b, hp, hv, hb, h₀, hz, hl⟩ := optimal_jets hd
  let a := fun i => b i * exp (x i)
  have ha : (fun i => a i * exp (-x i)) = b := by
    ext i
    rw [show a i = b i * exp (x i) from rfl, mul_assoc, ← exp_add, add_neg_cancel, exp_zero, mul_one]
  refine ⟨x, a, hp, hv, fun i => mul_pos (hb i) (exp_pos _), by rw [beta_jet, ha, h₀], ?_, ?_⟩
  · intro k hk
    rcases k.eq_zero_or_pos with rfl|h
    · exact test_first _ _
    rw [test_odd x a h, ha, hz k h hk, mul_zero]
  · rw [show 4*d+1 = 2*(2*d)+1 by omega, test_odd x a (by omega), ha]
    exact mul_neg_of_pos_of_neg (by positivity) hl

/-- Universal bound with signed coefficients and even repeated probes. -/
theorem optimality (hd : 0 < d) (hx : ∀ i, x i ≠ 0) (hb : beta x a ≠ 0) :
    ∃ k, 0 < k ∧ k ≤ 2*d ∧ iteratedDeriv (2*k+1) (test x a) (1/2) ≠ 0 := by
  rw [beta_jet, neg_ne_zero] at hb
  obtain ⟨k, hk, hl, hn⟩ := jet_limit hd hx hb
  exact ⟨k, hk, hl, by rw [test_odd x a hk]; exact mul_ne_zero (by positivity) hn⟩

/-- Explicit two-point improvement. Actual parameters are 5 and 15. -/
theorem pair_design :
    let x : Fin 2 → ℝ := ![5/2, 15/2]
    let a : Fin 2 → ℝ := ![81/128, 1/128]
    jet x a 0 = 1 ∧ jet x a 1 = 0 ∧ jet x a 2 = 0 ∧ jet x a 3 = 0 ∧
      jet x a 4 = -(5/2 * (15/2 : ℝ))^4 := by
  norm_num [jet, Fin.sum_univ_succ]

end
end DivisorWeights
end
