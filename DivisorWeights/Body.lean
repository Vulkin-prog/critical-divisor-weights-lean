module

public import DivisorWeights.BasisData
public import DivisorWeights.EulerSeries

/-! # Strict sign in every degree after the first -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace DivisorWeights
public section

open PowerSeries
variable {m n p k : ℕ} {L : ℝ} {s t : Finset ℕ} {f g : PowerSeries ℝ}

theorem positive_mul (hf : positiveSeries f) (hg : positiveSeries g) :
    positiveSeries (f*g) := by
  intro k
  rw [coeff_mul]
  exact sum_pos (fun _ _ => mul_pos (hf _) (hg _)) ⟨(k,0), by simp⟩

theorem positive_tails (hL : 0 < L) (hs : ∀ p ∈ s, 1 < p) (hf : positiveSeries f) :
    positiveSeries (f * ∏ q ∈ s, seriesTail (log q / L)) := by
  induction s using Finset.induction_on with
  | empty => simpa
  | @insert p s hp ih =>
    rw [prod_insert hp, mul_left_comm]
    apply positive_mul _ (ih (fun q hq => hs q (mem_insert_of_mem hq)))
    intro k
    have ht : 0 < log p := Real.log_pos (by exact_mod_cast hs p (mem_insert_self ..))
    rw [seriesTail, coeff_mk]
    positivity

theorem body_positive (hL : 0 < L) (hs : ∀ p ∈ s, 1 < p) (hne : s.Nonempty) :
    positiveSeries (body L s) := by
  have hp (p : ℕ) (h : p ∈ s) : 0 < log p := Real.log_pos (by exact_mod_cast hs p h)
  intro k
  rw [body, coeff_C_mul, map_sum]
  apply mul_pos (prod_pos hp)
  refine sum_pos (fun p h => positive_tails hL (s := s.erase p)
    (fun q hq => hs q (mem_erase.mp hq).2) ?_ k) hne
  intro j
  have := hp p h
  rw [seriesExp, coeff_mk]
  positivity

theorem body_first (s : Finset ℕ) (L : ℝ) :
    constantCoeff (body L s) = s.card * ∏ q ∈ s, log q := by
  have he (z : ℝ) : constantCoeff (seriesExp z) = 1 := by
    rw [← coeff_zero_eq_constantCoeff, seriesExp, coeff_mk]
    simp
  have ht (z : ℝ) : constantCoeff (seriesTail z) = 1 := by
    rw [← coeff_zero_eq_constantCoeff, seriesTail, coeff_mk]
    simp
  simp [body, he, ht, mul_comm]

end
end DivisorWeights
end
