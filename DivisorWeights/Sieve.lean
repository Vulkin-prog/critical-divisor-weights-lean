module

public import DivisorWeights.BasisData
public import DivisorWeights.Scores

/-! # A finite sieve criterion for Theorem 7.1 -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace DivisorWeights
public section

open ArithmeticFunction PowerSeries
variable {a b c d m n k : ℕ} {L : ℝ}

variable {X η δ : ℝ}

/-- The full arithmetic lower bound in terms of just a rough count and the
signed squareful remainder. -/
theorem sieve_bound (group : Bool) (hX : 1 < X) (he : 0 < η)
    (hk : (if group then n+1 else n-4) ≤ k) :
    (margin group η k * ((roughTuples X η n).card * (log X)^4) +
       badSum group X k) / X ≤ signedCoeff group X k := by
  let s := (window X).filter fun m => Squarefree (forms m)
  have hl := log_pos hX
  rw [exact_average, ← sum_filter_add_sum_filter_not _ (fun m => Squarefree (forms m))]
  apply div_le_div_of_nonneg_right _ (by linarith)
  apply add_le_add_left
  calc
    _ = ∑ _m ∈ roughTuples X η n, margin group η k * (log X)^4 := by
      rw [sum_const, nsmul_eq_mul]; ring
    _ ≤ ∑ m ∈ roughTuples X η n, score group (log X) k m := by
      apply sum_le_sum
      intro m hm
      obtain ⟨hM,hs,hc,hr⟩ := mem_filter.mp hm
      exact constellation group (positive_index hX hM) hs hl he hr hc hk
    _ ≤ ∑ m ∈ s, score group (log X) k m := by
      apply sum_le_sum_of_subset_of_nonneg
      · intro m hm
        obtain ⟨hM,hs,_⟩ := mem_filter.mp hm
        exact mem_filter.mpr ⟨hM,hs⟩
      · intro m hm _
        obtain ⟨hM,hs⟩ := mem_filter.mp hm
        exact all_degrees group (positive_index hX hM) hs hl k

/-- With n=11 the input reaches all fixed orders from 12 and 7 respectively.
Any future improvement to the almost-prime threshold transfers immediately. -/
theorem sieve_transfer (group : Bool) (he : 0 < η) (hδ : 0 < δ)
    (hk : (if group then n+1 else n-4) ≤ k)
    (hcount : ∀ᶠ X : ℝ in atTop, δ * X ≤ (roughTuples X η n).card * (log X)^4)
    (hbad : ∀ᶠ X : ℝ in atTop, -(δ * margin group η k / 2) * X ≤ badSum group X k) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ X : ℝ in atTop, c ≤ signedCoeff group X k := by
  have hp := margin_pos group he k
  refine ⟨δ * margin group η k / 2, by positivity, ?_⟩
  filter_upwards [eventually_gt_atTop 1, hcount, hbad] with X hX hc hb
  apply le_trans _ (sieve_bound group hX he hk)
  rw [le_div_iff₀ (by linarith : 0 < X)]
  linarith only [hb, mul_le_mul_of_nonneg_left hc hp.le]

end
end DivisorWeights
end
