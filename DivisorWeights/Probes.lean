module

public import DivisorWeights.BasisData
public import DivisorWeights.Differences

/-! # Weighted moving probes with an explicit constant -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace DivisorWeights
public section

variable {n r : ℕ} {h c z : ℝ} {f : ℝ → ℝ}

theorem probeCost_pos (n r : ℕ) : 0 < probeCost n r := by
  apply sum_pos'
  · intros; positivity
  · exact ⟨0, mem_range.mpr (by omega), by simp⟩

theorem probeCost_zero (n : ℕ) : probeCost n 0 = 2^n := by
  simp [probeCost, ← Nat.cast_sum, Nat.sum_range_choose]

theorem scaled_difference (hh : 0 < h) (n r : ℕ) (f : ℝ → ℝ) {M : ℝ}
    (hM : ∀ i ∈ range (n+1), |(((i:ℝ)+1)*h)^r * f (((i:ℝ)+1)*h)| ≤ M) :
    (fwdDiff h)^[n] f h * h^r ≤ M * probeCost n r := by
  apply (mul_le_mul_of_nonneg_right (shift_upper ..) (pow_pos hh r).le).trans
  rw [probeCost, mul_sum, sum_mul]
  apply sum_le_sum
  intro i hi
  have hi' : (0 : ℝ) < (i:ℝ)+1 := by positivity
  have H := hM i hi
  rw [abs_mul, abs_of_pos (by positivity : 0 < (((i:ℝ)+1)*h)^r), mul_pow,
    show ((i:ℝ)+1)*h = h+i*h by ring] at H
  rw [← mul_div_assoc, le_div_iff₀ (pow_pos hi' r)]
  convert mul_le_mul_of_nonneg_right H (Nat.cast_nonneg (α := ℝ) (n.choose i)) using 1
  ring

/-- For U(t)=t^r f(t) and f^(n)≥c on the sampled interval, one of n+1
moving samples has magnitude at least c h^(n+r) / probeCost n r. -/
theorem moving_probes (r : ℕ) (hh : 0 < h)
    (hf : ∀ k < n, Differentiable ℝ (iteratedDeriv k f))
    (hc : ∀ t ∈ Set.Icc h (h+n*h), c ≤ iteratedDeriv n f t) :
    ∃ i ∈ range (n+1), c*h^(n+r) / probeCost n r ≤
      |(((i:ℝ)+1)*h)^r * f (((i:ℝ)+1)*h)| := by
  obtain ⟨i, hi, hm⟩ := exists_max_image (range (n+1))
    (fun i => |(((i:ℝ)+1)*h)^r * f (((i:ℝ)+1)*h)|) ⟨0, mem_range.mpr (by omega)⟩
  refine ⟨i, hi, (div_le_iff₀ (probeCost_pos ..)).mpr ?_⟩
  rw [pow_add, ← mul_assoc]
  exact (mul_le_mul_of_nonneg_right (shift_lower hh hf hc) (pow_pos hh r).le).trans
    (scaled_difference hh n r f hm)

/-- In degree twelve the weighted cost is 1797245334827/1327656960000. The cost would be 128 if the
vanishing fifth power is bounded separately by the smallest grid value. -/
theorem quartic_cost : probeCost 7 5 = 1797245334827/1327656960000 := by
  norm_num [probeCost, Finset.sum_range_succ, Nat.choose]

end
end DivisorWeights
end
