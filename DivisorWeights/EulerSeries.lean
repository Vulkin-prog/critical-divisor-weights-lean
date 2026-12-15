module

public import DivisorWeights.BasisData

/-! # The Euler factors as formal Taylor series -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace DivisorWeights
public section

open PowerSeries
variable {m n p k : ℕ} {L : ℝ} {s t : Finset ℕ} {f g : PowerSeries ℝ}

theorem tail_identity (z : ℝ) :
    seriesExp z - 1 = C z * seriesTail z * X := by
  ext n
  cases n with
  | zero => simp [seriesExp]
  | succ n =>
    rw [coeff_succ_mul_X, coeff_C_mul, map_sub, coeff_one, seriesExp, seriesTail,
      coeff_mk, coeff_mk, ite_eq_right (Nat.succ_ne_zero _)]
    ring

theorem reflect_exp (z : ℝ) : rescale (-1) (seriesExp (-z)) = seriesExp z := by
  ext n
  rw [coeff_rescale, seriesExp, seriesExp, coeff_mk, coeff_mk, ← mul_div_assoc,
    ← mul_pow, neg_mul_neg, one_mul]

theorem keep_constant (z : ℝ) : rescale (-1) (C z) = C z := by
  ext n
  cases n <;> simp [coeff_rescale, coeff_C]


/-- Exact sign change to the negative parameter, before any truncation. -/
theorem smooth_reflect (L : ℝ) (s : Finset ℕ) :
    rescale (-1) (smooth L s) =
    ∑ p ∈ s, C (log p) * seriesExp (log p / L) *
      ∏ q ∈ s.erase p, (1 - seriesExp (log q / L)) := by
  simp [smooth, map_sum, map_prod, reflect_exp, keep_constant]

theorem product_tail (L : ℝ) (t : Finset ℕ) :
    ∏ q ∈ t, (1 - seriesExp (log q / L)) =
    C ((-1/L)^t.card) * C (∏ q ∈ t, log q) *
      (∏ q ∈ t, seriesTail (log q / L)) * X^t.card := by
  have E (q : ℕ) :
      1 - seriesExp (log q / L) = C (-1/L) * C (log q) * seriesTail (log q / L) * X := by
    rw [← neg_sub, tail_identity, ← map_mul, show -1/L * log q = -(log q / L) by ring,
      map_neg, neg_mul, neg_mul]
  simp only [E, prod_mul_distrib, prod_const, map_pow, map_prod]

/-- Removing one factor for the logarithmic derivative lowers the exact order by one. -/
theorem smooth_factorization (L : ℝ) (s : Finset ℕ) :
    rescale (-1) (smooth L s) =
      C ((-1/L)^(s.card-1)) * body L s * X^(s.card-1) := by
  rw [smooth_reflect, body, mul_sum, mul_sum, sum_mul]
  apply sum_congr rfl
  intro p hp
  rw [product_tail, card_erase_of_mem hp, ← mul_prod_erase _ (fun q : ℕ => log q) hp, map_mul]
  ring

end
end DivisorWeights
end
