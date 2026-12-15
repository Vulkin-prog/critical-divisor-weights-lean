module

public import DivisorWeights.BasisData
public import DivisorWeights.Uniqueness

/-! # Derivatives of the corrected real smoothing test -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace DivisorWeights
public section

open Polynomial Lagrange
variable {d : ℕ} {v x a : Fin d → ℝ} {i j : Fin d} {P : ℝ[X]}

theorem initial_slope (t y : ℝ) :
    HasDerivAt (fun z => -z * exp (-2*t*z) + (1-t)*exp (-t)*z) (slope t 0 y) y := by
  have h := hasDerivAt_id' y
  convert (h.neg.fun_mul (h.const_mul (-2*t)).exp).add
    (h.const_mul ((1-t)*exp (-t))) using 1
  simp [slope]
  ring

theorem next_slope (t y : ℝ) (n : ℕ) :
    HasDerivAt (slope t n) (slope t (n+1) y) y := by
  have h := hasDerivAt_id' y
  have H := ((((h.const_mul (2*t)).sub_const (n : ℝ)).sub_const 1).const_mul
      ((-2*t)^n)).fun_mul (h.const_mul (-2*t)).exp
  convert H.add_const (if n = 0 then (1-t)*exp (-t) else 0) using 1
  · funext z; rfl
  simp [slope, pow_succ]
  ring

/-- All positive-order derivatives of the finite corrected sum. -/
theorem test_derivatives (x a : Fin d → ℝ) (n : ℕ) :
    iteratedDeriv (n+1) (test x a) = fun y => ∑ i, a i * slope (x i) n y := by
  induction n with
  | zero =>
    rw [iteratedDeriv_succ, iteratedDeriv_zero]
    funext y
    exact (HasDerivAt.fun_sum (u := univ) (fun i _ =>
      (initial_slope (x i) y).const_mul (a i))).deriv
  | succ n ih =>
    rw [iteratedDeriv_succ, ih]
    funext y
    exact (HasDerivAt.fun_sum (u := univ) (fun i _ =>
      (next_slope (x i) y n).const_mul (a i))).deriv

theorem test_first (x a : Fin d → ℝ) :
    iteratedDeriv 1 (test x a) (1/2) = 0 := by
  rw [test_derivatives]
  apply sum_eq_zero
  intro i _
  simp only [slope, show -2*x i*(1/2) = -x i by ring, ite_true, Nat.cast_zero]
  ring

/-- The raw jets convert to actual odd derivatives by an explicit power of four. -/
theorem test_odd (x a : Fin d → ℝ) {k : ℕ} (hk : 0 < k) :
    iteratedDeriv (2*k+1) (test x a) (1/2) = 4^k * jet x (fun i => a i * exp (-x i)) k := by
  rw [test_derivatives, jet, mul_sum]
  apply sum_congr rfl
  intro i _
  simp only [slope, ite_eq_right (show 2*k ≠ 0 by omega), add_zero, pow_mul, mul_pow,
    show -2*x i*(1/2) = -x i by ring, Nat.cast_mul, Nat.cast_ofNat]
  rw [show (-2:ℝ)^2 = 4 by norm_num]
  ring

end
end DivisorWeights
end
