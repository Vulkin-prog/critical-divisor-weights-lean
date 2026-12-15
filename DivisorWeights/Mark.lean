module

public import DivisorWeights.Orientation

/-! # Quantitative lower bounds by retaining a marked prime -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace DivisorWeights
@[expose] public section

open PowerSeries
variable {m n p k : ℕ} {L : ℝ} {s t : Finset ℕ} {f g : PowerSeries ℝ}

variable {η : ℝ}

theorem retain_left (hf : positiveSeries f) (hg : positiveSeries g) (k : ℕ) :
    coeff k f * constantCoeff g ≤ coeff k (f*g) := by
  rw [coeff_mul, ← coeff_zero_eq_constantCoeff]
  exact single_le_sum (f := fun j : ℕ × ℕ => coeff j.1 f * coeff j.2 g)
    (fun j _ => (mul_pos (hf j.1) (hg j.2)).le) (show (k,0) ∈ antidiagonal k by simp)

theorem tail_positive (hL : 0 < L) (hp : 1 < p) :
    positiveSeries (seriesTail (log p / L)) := by
  intro n
  rw [seriesTail,coeff_mk]
  have := Real.log_pos (by exact_mod_cast hp : (1:ℝ) < p)
  positivity

theorem retain_tails (hf : positiveSeries f) (hL : 0 < L) (hs : ∀ q ∈ s, 1 < q) (k : ℕ) :
    coeff k f ≤ coeff k (f * ∏ q ∈ s, seriesTail (log q / L)) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hp ih =>
    have h₁ := tail_positive hL (hs p (mem_insert_self ..))
    have h₂ := fun q (hq : q ∈ s) => hs q (mem_insert_of_mem hq)
    rw [prod_insert hp, mul_comm (seriesTail _), ← mul_assoc]
    have H := retain_left (positive_tails hL h₂ hf) h₁ k
    have E : constantCoeff (seriesTail (log p / L)) = 1 := by
      rw [← coeff_zero_eq_constantCoeff, seriesTail, coeff_mk]
      simp
    rw [E, mul_one] at H
    exact (ih h₂).trans H

theorem content_pos (n : ℕ) : 0 < contentLog n := by
  refine prod_pos fun p hp => Real.log_pos ?_
  exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt

theorem core_zero_lower (L : ℝ) (hm : 1 < m) :
    contentLog m ≤ constantCoeff (core L m) := by
  rw [core_first]
  exact le_mul_of_one_le_left (content_pos _).le (by exact_mod_cast omega_pos hm)

/-- All excess degree may be assigned to one designated large prime. -/
theorem marked_prime (hL : 0 < L) (hp : p ∈ m.primeFactors) (he : 0 < η)
    (hr : η * L ≤ log p) (k : ℕ) :
    η^k / (k.factorial : ℝ) * contentLog m ≤ coeff k (core L m) := by
  have hg (q : ℕ) (hq : q ∈ m.primeFactors) : 1 < q :=
    (Nat.prime_of_mem_primeFactors hq).one_lt
  have hu (q : ℕ) (hq : q ∈ m.primeFactors) : positiveSeries (seriesExp (log q / L)) := by
    intro n
    have := Real.log_pos (by exact_mod_cast hg q hq : (1:ℝ) < q)
    rw [seriesExp, coeff_mk]
    positivity
  rw [core, body, coeff_C_mul, map_sum, mul_comm]
  apply mul_le_mul_of_nonneg_left _ (content_pos m).le
  refine le_trans ?_ (single_le_sum (fun q hq =>
    (positive_tails hL (s := m.primeFactors.erase q) (fun r h => hg r (mem_erase.mp h).2)
      (hu q hq) k).le) hp)
  apply le_trans _ (retain_tails (hu p hp) hL (fun q h => hg q (mem_erase.mp h).2) k)
  rw [seriesExp, coeff_mk]
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ he.le ((le_div_iff₀ hL).mpr hr) _)
    (by positivity)

theorem content_rough (hL : 0 < L) (he : 0 < η)
    (hr : ∀ p ∈ m.primeFactors, η*L ≤ log p) : (η*L)^omegaCount m ≤ contentLog m := by
  rw [omegaCount, ← prod_const]
  exact Finset.prod_le_prod₀ (fun _ _ => (mul_pos he hL).le) hr

end
end DivisorWeights
end
