module

public import DivisorWeights.BasisData
public import DivisorWeights.Dyads
public import DivisorWeights.Lower

/-! # The exact signed sums and their positive part -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace DivisorWeights
public section

open ArithmeticFunction PowerSeries
variable {a b c d m n k : ℕ} {L : ℝ}

theorem exact_average (group : Bool) (X : ℝ) (k : ℕ) :
    signedCoeff group X k = (∑ m ∈ window X, score group (log X) k m) / X := by
  cases group <;>
    simp only [signedCoeff, score, Bool.false_eq_true, ite_true, ite_false,
      directDyad, groupedDyad, coeff_C_mul, map_sum, mul_sum, div_eq_mul_inv, sum_mul] <;>
    apply sum_congr rfl <;> intro m _
  · rw [sign_progression, Int.cast_neg, forms]
    ring
  · obtain ⟨h₁,h₂,_⟩ := grouped_identities m
    rw [sign_progression, Int.cast_neg, forms, h₂, h₁, ← paired]
    ring

/-- Every squarefree tuple has the right weak orientation in every degree. -/
theorem all_degrees (group : Bool) (hm : 0 < m) (hs : Squarefree (forms m))
    (hL : 0 < L) (k : ℕ) : 0 ≤ score group L k m := by
  have h := progression m hm
  unfold score forms
  split
  · apply mul_nonneg (by positivity)
    rcases le_or_gt (total (24*m+1) (12*m+1) (18*m+1) (72*m+5)+1) k with hk|hk
    · exact (grouped_orientation h hL hs hk).le
    · rw [below (grouped_form h L) hk, mul_zero, mul_zero]
  · rcases le_or_gt (total (24*m+1) (12*m+1) (18*m+1) (72*m+5)-4) k with hk|hk
    · exact (direct_orientation h hL hs hk).le
    · rw [below (direct_form h L) hk, mul_zero, mul_zero]

theorem margin_pos (group : Bool) {η : ℝ} (he : 0 < η) (k : ℕ) : 0 < margin group η k := by
  have h₂ : 0 < log 2 := log_pos (by norm_num)
  have h₃ : 0 < log 3 := log_pos (by norm_num)
  unfold margin
  split <;> positivity

theorem constellation (group : Bool) (hm : 0 < m) (hs : Squarefree (forms m))
    (hL : 0 < L) {η : ℝ} (he : 0 < η)
    (hr : ∀ p ∈ (forms m).primeFactors, η*L ≤ log p) (hn : omegaCount (forms m) ≤ n)
    (hk : (if group then n+1 else n-4) ≤ k) :
    margin group η k * L^4 ≤ score group L k m := by
  have H := progression m hm
  have ht : total (24*m+1) (12*m+1) (18*m+1) (72*m+5) ≤ n := by
    rw [total, ← four_omega H]
    exact hn
  cases group
  · simp only [Bool.false_eq_true, ite_false] at hk
    exact direct_margin H hL he hs hr (by omega)
  · simp only [margin, score, ite_true] at hk ⊢
    rw [mul_right_comm]
    exact grouped_margin H hL he hs hr (by omega)

end
end DivisorWeights
end
