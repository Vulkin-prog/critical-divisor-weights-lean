module

public import DivisorWeights.BasisData
public import DivisorWeights.Progression

/-! # Prime supports of the two factorizations -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace DivisorWeights
public section

open ArithmeticFunction
variable {a b c d m n : ℕ}

theorem omega_pos (hn : 1 < n) : 1 ≤ omegaCount n := by
  change 0 < n.primeFactors.card
  rw [card_pos, ← ne_empty_iff_nonempty, Ne, Nat.primeFactors_eq_empty]
  omega

theorem omega_mul (h : m.Coprime n) : omegaCount (m*n) = omegaCount m + omegaCount n := by
  rw [omegaCount, h.primeFactors_mul, card_union_of_disjoint h.disjoint_primeFactors]
  rfl

theorem content_mul (h : m.Coprime n) : contentLog (m*n) = contentLog m * contentLog n := by
  rw [contentLog, h.primeFactors_mul, prod_union h.disjoint_primeFactors]
  rfl

theorem four_omega (h : reduced a b c d) :
    omegaCount (a*b*c*d) = omegaCount a + omegaCount b + omegaCount c + omegaCount d := by
  obtain ⟨_,_,_,_,_,_,_,_,ab,ac,ad,bc,bd,cd⟩ := h
  rw [omega_mul ((ad.mul_left bd).mul_left cd), omega_mul (ac.mul_left bc), omega_mul ab]

theorem grouped_counts (h : reduced a b c d) :
    omegaCount (18*a*b) = 2+omegaCount a+omegaCount b ∧
    omegaCount (4*c*d) = 1+omegaCount c+omegaCount d ∧
    contentLog (18*a*b) = log 2*log 3*contentLog a*contentLog b ∧
    contentLog (4*c*d) = log 2*contentLog c*contentLog d := by
  obtain ⟨_,_,_,_,ha,hb,hc,hd,ab,_,_,_,_,cd⟩ := h
  have H {j m : ℕ} (hj : j ∣ 6^2) (hm : m.Coprime 6) : j.Coprime m :=
    Nat.Coprime.of_dvd_left hj (hm.pow_right 2).symm
  have A := H (by decide : 18 ∣ 6^2) ha
  have B := (H (by decide : 18 ∣ 6^2) hb).mul_left ab
  have C := H (by decide : 4 ∣ 6^2) hc
  have D := (H (by decide : 4 ∣ 6^2) hd).mul_left cd
  have e : (18:ℕ).primeFactors = {2,3} := by
    rw [show 18 = 2*3^2 by decide, Nat.primeFactors_mul (by decide) (by decide),
      Nat.primeFactors_pow _ (by decide), Nat.prime_two.primeFactors, Nat.prime_three.primeFactors]
    simp
  have f : (4:ℕ).primeFactors = {2} := by
    rw [show 4 = 2^2 by decide, Nat.primeFactors_pow _ (by decide), Nat.prime_two.primeFactors]
  rw [omega_mul B, omega_mul A, omega_mul D, omega_mul C,
    content_mul B, content_mul A, content_mul D, content_mul C]
  norm_num [omegaCount,contentLog,e,f]

theorem four_sign (h : reduced a b c d) (hs : Squarefree (a*b*c*d)) :
    (liouville (a*b*c*d) : ℝ) = (-1 : ℝ) ^
      (omegaCount a + omegaCount b + omegaCount c + omegaCount d) := by
  have hn := hs.ne_zero
  rw [liouville_apply hn, ← (cardDistinctFactors_eq_cardFactors_iff_squarefree hn).mpr hs,
    cardDistinctFactors_eq_card_primeFactors, ← four_omega h, omegaCount]
  push_cast
  rfl

end
end DivisorWeights
end
