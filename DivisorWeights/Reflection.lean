module

public import DivisorWeights.BasisData
public import DivisorWeights.Counting

/-! # The local sign reflection, including prime powers -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace DivisorWeights
public section


open ArithmeticFunction

/-- Exact radical form for all m. The sign is the parity of distinct factors. -/
theorem radical_reflection (m : ℕ) (s : ℂ) :
    (-1:ℂ)^omegaCount m * H m s =
      Complex.exp (-s * (∑ p ∈ m.primeFactors, (log p : ℂ))) * H m (-s) := by
  rw [H, H, omegaCount, ← prod_const, ← prod_mul_distrib,
    mul_sum, Complex.exp_sum, ← prod_mul_distrib]
  apply prod_congr rfl
  intro p _
  rw [neg_neg, mul_sub, mul_sub, ← Complex.exp_add, neg_mul s, neg_add_cancel, Complex.exp_zero]
  ring

/-- The Euler identity of Lemma 4.1 on each squarefree argument. -/
theorem sign_reflection {m : ℕ} (hm : Squarefree m) (s : ℂ) :
    (liouville m : ℂ) * H m s = Complex.exp (-s * log m) * H m (-s) := by
  have hprod : ∑ p ∈ m.primeFactors, (log p : ℂ) = log m := by
    rw [← Complex.ofReal_sum, ← Real.log_prod, ← Nat.cast_prod,
      Nat.prod_primeFactors_of_squarefree hm]
    intro p hp
    exact Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hp).ne_zero
  rw [liouville_apply hm.ne_zero,
    ← (cardDistinctFactors_eq_cardFactors_iff_squarefree hm.ne_zero).mpr hm,
    cardDistinctFactors_eq_card_primeFactors, ← hprod]
  rw [Int.cast_pow, Int.cast_neg, Int.cast_one]
  exact radical_reflection m s

end
end DivisorWeights
end
