module

public import DivisorWeights.BasisData

/-! # Moving probes via the mean value theorem -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace DivisorWeights
public section

variable {n r : ℕ} {h c z : ℝ} {f : ℝ → ℝ}

theorem shift_derivative (hf : Differentiable ℝ f) (h : ℝ) (n : ℕ) (z : ℝ) :
    HasDerivAt ((fwdDiff h)^[n] f) ((fwdDiff h)^[n] (deriv f) z) z := by
  induction n generalizing z with
  | zero => exact (hf z).hasDerivAt
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact ((ih (z+h)).comp_add_const z h).sub (ih z)

/-- For a lower bound on the nth derivative on the sampled interval, no
control of the (n+1)st derivative and no integral representation are needed. -/
theorem shift_lower (hh : 0 < h)
    (hf : ∀ k < n, Differentiable ℝ (iteratedDeriv k f))
    (hc : ∀ t ∈ Set.Icc z (z+n*h), c ≤ iteratedDeriv n f t) :
    c * h^n ≤ (fwdDiff h)^[n] f z := by
  induction n generalizing f z with
  | zero => simpa using hc z (by simp)
  | succ n ih =>
    have hf₀ : Differentiable ℝ f := by simpa using hf 0 (Nat.succ_pos n)
    have hd : Differentiable ℝ ((fwdDiff h)^[n] f) :=
      fun t => (shift_derivative hf₀ h n t).differentiableAt
    obtain ⟨t, ht, hD⟩ := exists_deriv_eq_slope _ (lt_add_of_pos_right z hh)
      hd.continuous.continuousOn hd.differentiableOn
    rw [(shift_derivative hf₀ h n t).deriv, add_sub_cancel_left] at hD
    rw [Function.iterate_succ_apply', fwdDiff, pow_succ, ← mul_assoc,
      ← le_div_iff₀ hh, ← hD]
    apply ih
    · intro k hk
      rw [← iteratedDeriv_succ']
      exact hf _ (Nat.succ_lt_succ hk)
    · intro s hs
      rw [← iteratedDeriv_succ']
      apply hc
      exact ⟨ht.1.le.trans hs.1, hs.2.trans (by push_cast; linarith [ht.2])⟩

theorem shift_upper (f : ℝ → ℝ) (h z : ℝ) (n : ℕ) :
    (fwdDiff h)^[n] f z ≤ ∑ i ∈ range (n+1), (n.choose i : ℝ) * |f (z+i*h)| := by
  rw [fwdDiff_iter_eq_sum_shift]
  apply sum_le_sum
  intro i _
  apply (le_abs_self _).trans
  simp [zsmul_eq_mul, abs_mul, abs_pow, nsmul_eq_mul]

end
end DivisorWeights
end
