module

public import DivisorWeights.Probes
public import DivisorWeights.Simplex

/-! # Sharpness with polynomial extremizers -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace DivisorWeights
@[expose] public section

variable {n r : ℕ} {h c z : ℝ} {f : ℝ → ℝ}

open Polynomial Lagrange

theorem some_derivative (hf : ∀ k < n, Differentiable ℝ (iteratedDeriv k f)) (z : ℝ) :
    ∃ t, (fwdDiff 1)^[n] f z = iteratedDeriv n f t := by
  induction n generalizing f z with
  | zero => exact ⟨z, by simp⟩
  | succ n ih =>
    have hf₀ : Differentiable ℝ f := by simpa using hf 0 (Nat.succ_pos n)
    have hd : Differentiable ℝ ((fwdDiff 1)^[n] f) :=
      fun t => (shift_derivative hf₀ 1 n t).differentiableAt
    obtain ⟨u, _, hD⟩ := exists_deriv_eq_slope _ (lt_add_of_pos_right z zero_lt_one)
      hd.continuous.continuousOn hd.differentiableOn
    rw [(shift_derivative hf₀ 1 n u).deriv, add_sub_cancel_left, div_one] at hD
    rw [Function.iterate_succ_apply', fwdDiff, ← hD, iteratedDeriv_succ']
    apply ih
    intro k hk
    rw [← iteratedDeriv_succ']
    exact hf _ (Nat.succ_lt_succ hk)

theorem iterated_polynomial (P : ℝ[X]) (n : ℕ) :
    iteratedDeriv n (fun y => P.eval y) = fun y => eval y (derivative^[n] P) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ, ih, Function.iterate_succ_apply']
    exact funext fun _ => Polynomial.deriv _

theorem derivative_difference {P : ℝ[X]} (h : P.natDegree ≤ n) (t : ℝ) :
    iteratedDeriv n (fun y => P.eval y) t = (fwdDiff 1)^[n] (fun y => P.eval y) 1 := by
  have h₀ := P.natDegree_iterate_derivative n
  rw [Nat.sub_eq_zero_of_le h] at h₀
  obtain ⟨u, hu⟩ := some_derivative (n := n) (f := fun y => P.eval y)
    (by intro k _; rw [iterated_polynomial]; exact Polynomial.differentiable _) 1
  rw [hu, iterated_polynomial, eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero h₀)]
  simp

/-- A polynomial saturates the grid inequality for every finite difference order
and vanishing weight. Thus the loss cannot be improved from the derivative alone. -/
theorem probe_sharp (n r : ℕ) : ∃ P : ℝ[X], P.natDegree ≤ n ∧
    (∀ t, iteratedDeriv n (fun y => P.eval y) t = probeCost n r) ∧
    ∀ i ∈ range (n+1), |((i:ℝ)+1)^r * P.eval ((i:ℝ)+1)| = 1 := by
  let x := fun i : ℕ => (i:ℝ)+1
  let v := fun i : ℕ => (-1:ℝ)^(n-i) / x i^r
  let P := Lagrange.interpolate (range (n+1)) x v
  have hv : Function.Injective x := by
    intro i j h
    exact_mod_cast add_right_cancel h
  have hd : P.natDegree ≤ n := by
    by_cases he : P = 0
    · simp [he]
    apply Nat.le_of_lt_succ
    rw [natDegree_lt_iff_degree_lt he]
    simpa only [card_range] using degree_interpolate_lt (s := range (n+1)) v hv.injOn
  have hx (i) (hi : i ∈ range (n+1)) : P.eval (x i) = v i :=
    eval_interpolate_at_node v hv.injOn hi
  refine ⟨P, hd, fun t => ?_, fun i hi => ?_⟩
  · rw [derivative_difference hd, fwdDiff_iter_eq_sum_shift, probeCost]
    apply sum_congr rfl
    intro i hi
    rw [nsmul_eq_mul, mul_one, add_comm (1:ℝ), hx i hi, zsmul_eq_mul]
    push_cast
    unfold v x
    rw [← mul_div_assoc, mul_right_comm, ← mul_pow, neg_mul_neg, one_mul, one_pow, one_mul]
  · rw [hx i hi, abs_mul]
    unfold v x
    rw [abs_of_pos (by positivity : 0 < ((i:ℝ)+1)^r), abs_div, abs_pow, abs_neg, abs_one,
      one_pow, abs_of_pos (by positivity : 0 < ((i:ℝ)+1)^r)]
    field_simp

end
end DivisorWeights
end
