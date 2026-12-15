module

public import DivisorWeights.BasisData
public import DivisorWeights.Counting
public import DivisorWeights.Body

/-! # Factored Taylor series and exact leading coefficients -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace DivisorWeights
public section

open PowerSeries
variable {m n p k : ℕ} {L : ℝ} {s t : Finset ℕ} {f g : PowerSeries ℝ}

theorem W_form (L : ℝ) (m : ℕ) :
    factored L (omegaCount m - 1) (W L m) (core L m) :=
  smooth_factorization ..

theorem core_positive (hL : 0 < L) (hm : 1 < m) : positiveSeries (core L m) :=
  body_positive hL (fun _ h => (Nat.prime_of_mem_primeFactors h).one_lt)
    (card_pos.mp (omega_pos hm))

theorem core_first (L : ℝ) (m : ℕ) :
    constantCoeff (core L m) = omegaCount m * contentLog m := body_first ..

theorem combine {F G : PowerSeries ℝ} (h : factored L m f F) (h' : factored L n g G) :
    factored L (m+n) (f*g) (F*G) := by
  unfold factored at *
  rw [map_mul, h, h', pow_add, map_mul, pow_add]
  ring

theorem factored_coeff (h : factored L m f g) (k : ℕ) :
    (-1:ℝ)^k * coeff k f = if m ≤ k then (-1/L)^m * coeff (k-m) g else 0 := by
  unfold factored at h
  rw [← coeff_rescale, h, coeff_mul_X_pow', coeff_C_mul]

theorem below (h : factored L m f g) (hk : k < m) : coeff k f = 0 := by
  have H := factored_coeff h k
  rw [ite_eq_right (not_le.mpr hk)] at H
  exact (mul_eq_zero.mp H).resolve_left (pow_ne_zero _ (by norm_num))

theorem leading (h : factored L m f g) :
    coeff m f = constantCoeff g / L^m := by
  apply mul_left_cancel₀ (pow_ne_zero m (by norm_num : (-1:ℝ) ≠ 0))
  rw [factored_coeff h, ite_eq_left le_rfl, Nat.sub_self, coeff_zero_eq_constantCoeff, div_pow]
  ring

theorem oriented (h : factored L m f g) (hg : positiveSeries g) (hL : 0 < L) (hk : m ≤ k) :
    0 < (-1:ℝ)^m * ((-1:ℝ)^k * coeff k f) := by
  rw [factored_coeff h, ite_eq_left hk, div_pow, ← mul_assoc, ← mul_div_assoc,
    ← mul_pow, neg_mul_neg, one_mul, one_pow]
  exact mul_pos (by positivity) (hg _)

end
end DivisorWeights
end
