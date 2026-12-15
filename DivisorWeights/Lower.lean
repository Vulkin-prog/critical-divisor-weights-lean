module

public import DivisorWeights.Mass

/-! # Uniform coefficient margins before the sieve -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace DivisorWeights
@[expose] public section

open ArithmeticFunction PowerSeries
variable {a b c d m n k : ℕ} {L : ℝ}

variable {η : ℝ}

theorem oriented_value {f g : PowerSeries ℝ} (h : factored L m f g) (hk : m ≤ k) :
    (-1:ℝ)^m * ((-1:ℝ)^k * coeff k f) = coeff (k-m) g / L^m := by
  rw [factored_coeff h, ite_eq_left hk, div_pow, ← mul_assoc, ← mul_div_assoc,
    ← mul_pow, neg_mul_neg, one_mul, one_pow]
  ring

/-- Cancellation of every unbounded power in a pointwise contribution. -/
theorem remove_scale (hL : 0 < L) (he : 0 < η) {ℓ t : ℕ}
    (hs : ℓ+t=m+4) {K B : ℝ} (hK : 0 ≤ K)
    (h : η^(k-m)/((k-m).factorial:ℝ) * (η*L)^t * K ≤ B) :
    η^(k-m+t)/(k.factorial:ℝ) * L^4 * K ≤ L^ℓ * (B / L^m) := by
  have h₁ : η^(k-m)/(k.factorial:ℝ) * (η*L)^t * K ≤ B := by
    refine le_trans ?_ h
    gcongr
    exact Nat.sub_le ..
  rw [← mul_div_assoc, le_div_iff₀ (pow_pos hL m)]
  apply le_trans _ (mul_le_mul_of_nonneg_left h₁ (pow_pos hL ℓ).le)
  rw [pow_add, mul_pow]
  have H : L^4*L^m = L^ℓ*L^t := by rw [← pow_add, ← pow_add, Nat.add_comm 4, hs]
  apply le_of_eq
  linear_combination (η^(k-m)*η^t*K/(k.factorial:ℝ)) * H

/-- A concrete positive bound for each direct contribution in every eligible degree. -/
theorem direct_margin (h : reduced a b c d) (hL : 0 < L) (he : 0 < η)
    (hs : Squarefree (a*b*c*d))
    (hr : ∀ p ∈ (a*b*c*d).primeFactors, η*L ≤ log p) (hk : total a b c d - 4 ≤ k) :
    η^(k+4)/(k.factorial:ℝ) * L^4 ≤
    (-1:ℝ)^(k+1) * (-(liouville (a*b*c*d) : ℝ) * coeff k (direct L a b c d)) := by
  have H := total_lower h
  have heq : (liouville (a*b*c*d) : ℝ) = (-1:ℝ)^(total a b c d-4) := by
    rw [show (liouville (a*b*c*d) : ℝ) = (-1:ℝ)^(total a b c d) from four_sign h hs]
    conv => lhs; rw [← Nat.sub_add_cancel H, pow_add]
    norm_num
  rw [heq, pow_succ (-1:ℝ) k, show ∀ A B C : ℝ, A * -1 * (-B * C) = B * (A * C) by intros; ring,
    oriented_value (direct_form h L) hk]
  have F := remove_scale hL he (k := k) (m := total a b c d - 4) (ℓ := 0) (t := total a b c d) (by omega) zero_le_one
    ((mul_one _).le.trans (direct_lower h hL he hr _))
  rw [show k-(total a b c d-4)+total a b c d = k+4 by omega, mul_one, pow_zero, one_mul] at F
  exact F

/-- Grouping has the same L⁴ scale with three fixed logarithmic factors. -/
theorem grouped_margin (h : reduced a b c d) (hL : 0 < L) (he : 0 < η)
    (hs : Squarefree (a*b*c*d))
    (hr : ∀ p ∈ (a*b*c*d).primeFactors, η*L ≤ log p) (hk : total a b c d + 1 ≤ k) :
    η^(k-1)/(k.factorial:ℝ) * L^4 * (log 2^2 * log 3) ≤
    L^5 * ((-1:ℝ)^k * (-(liouville (a*b*c*d) : ℝ) * coeff k (paired L a b c d))) := by
  have hK : 0 ≤ log 2^2 * log 3 := mul_nonneg (sq_nonneg _) (Real.log_nonneg (by norm_num))
  have E : -(liouville (a*b*c*d) : ℝ) = (-1:ℝ)^(total a b c d+1) := by
    rw [pow_succ, mul_neg_one, four_sign h hs]
    rfl
  rw [E, mul_left_comm ((-1:ℝ)^k), oriented_value (grouped_form h L) hk]
  have F := remove_scale hL he (k := k) (m := total a b c d + 1) (ℓ := 5) (t := total a b c d) (by omega) hK
    (pair_lower h hL he hr _)
  rwa [show k-(total a b c d+1)+total a b c d = k-1 by omega] at F

end
end DivisorWeights
end
