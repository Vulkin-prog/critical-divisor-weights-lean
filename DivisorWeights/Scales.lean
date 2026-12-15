module

public import DivisorWeights.BasisData
public import DivisorWeights.Perturb
public import DivisorWeights.Response

/-! # An exact multiscale lower certificate with separate unrestricted readings -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace DivisorWeights
public section

open Polynomial Lagrange
variable {d : ℕ} {v x a : Fin d → ℝ} {i j : Fin d} {P : ℝ[X]}

open Matrix

theorem growth_inverse (c : Fin (2*d+1) → ℝ) (hc : ∀ k, c k ≠ 0) :
    ∃ (W : ℕ → Matrix (Fin (2*d+1)) (Fin (2*d+1)) ℝ)
      (L : Matrix (Fin (2*d+1)) (Fin (2*d+1)) ℝ), Tendsto W atTop (𝓝 L) ∧
        ∀ᶠ n in atTop, growth c n * W n = 1 := by
  let f := fun t : ℝ => diagonal fun k => (c k)⁻¹ * t ^ (4*d - 2*k.val)
  have hf : Continuous f := by
    apply Continuous.matrix_diagonal
    exact continuous_pi fun k => continuous_const.mul (continuous_id.pow _)
  refine ⟨fun n => f (n : ℝ)⁻¹, f 0, (hf.tendsto _).comp
    (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop), ?_⟩
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (n : ℝ) ≠ 0 := by positivity
  unfold f growth
  rw [diagonal_mul_diagonal, ← diagonal_one]
  congr 1
  funext k
  rw [mul_mul_mul_comm, mul_inv_cancel₀ (hc k), ← mul_pow, mul_inv_cancel₀ hn',
    one_pow, one_mul]


theorem selected_column {m : ℕ}
    (Y : ℕ → Matrix (Option (Fin d)) (Fin m) ℝ)
    (h : ∃ (T : ℕ → Matrix (Fin m) (Option (Fin d)) ℝ) (R : Matrix (Fin m) (Option (Fin d)) ℝ),
      Tendsto T atTop (𝓝 R) ∧ ∀ᶠ n in atTop, Y n * T n = 1) :
    ∃ (w : ℕ → Fin m → ℝ) (l : Fin m → ℝ),
      Tendsto w atTop (𝓝 l) ∧
      ∀ᶠ n in atTop, (∑ j, Y n none j * w n j) = 1 ∧
        ∀ i, (∑ j, Y n (some i) j * w n j) = 0 := by
  obtain ⟨T, R, ht, hs⟩ := h
  refine ⟨fun n j => T n j none, fun j => R j none, tendsto_pi_nhds.mpr (fun j => ?_), ?_⟩
  · have hc : Continuous (fun M : Matrix (Fin m) (Option (Fin d)) ℝ => M j none) :=
      continuous_id.matrix_elem j none
    exact ((hc.tendsto R).comp ht)
  · filter_upwards [hs] with n hn
    constructor
    · rw [← Matrix.mul_apply, hn, Matrix.one_apply_eq]
    · intro i
      rw [← Matrix.mul_apply, hn, Matrix.one_apply_ne (by simp)]


/-- Suppose that, after the fixed row and column normalizations, the pairing
matrix has the Taylor form through order 4d+1 with an o(1) scaled remainder.
A converging family of mixtures then realizes *exactly* one unit of the scaled
target while giving exactly zero on every separate reading. -/
theorem exact_mixture (hp : ∀ i, 0 < x i) (hi : Function.Injective x)
    (c r : Fin (2*d+1) → ℝ) (hc : ∀ k, c k ≠ 0) (hr : Function.Injective r)
    (Y E : ℕ → Matrix (Option (Fin d)) (Fin (2*d+1)) ℝ)
    (he : Tendsto E atTop (𝓝 0))
    (hy : ∀ᶠ n in atTop, Y n = response x * growth c n * (vandermonde r)ᵀ + E n) :
    ∃ (w : ℕ → Fin (2*d+1) → ℝ) (l : Fin (2*d+1) → ℝ),
      Tendsto w atTop (𝓝 l) ∧
      ∀ᶠ n in atTop, (∑ j, Y n none j * w n j) = 1 ∧
        ∀ i, (∑ j, Y n (some i) j * w n j) = 0 := by
  obtain ⟨W, L, hw, hd⟩ := growth_inverse c hc
  have hv : IsUnit (vandermonde r)ᵀ.det := by
    rw [det_transpose, isUnit_iff_ne_zero, det_vandermonde_ne_zero_iff]
    exact hr
  exact selected_column Y (scaled_lift (response x) (vandermonde r)ᵀ
    (response_inverse hp hi) hv Y E (growth c) W L he hw hd hy)


end
end DivisorWeights
end
