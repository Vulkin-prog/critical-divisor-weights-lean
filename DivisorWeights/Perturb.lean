module

public import DivisorWeights.BasisData

/-! # Exact moment fitting under a vanishing perturbation -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace DivisorWeights
public section


open Matrix

variable {ι κ ν : Type} [Fintype ι] [Fintype κ] [Fintype ν]

omit [Fintype ι] [Fintype ν] in
theorem matrix_limit {F : ℕ → Matrix ι κ ℝ} {G : ℕ → Matrix κ ν ℝ}
    {A : Matrix ι κ ℝ} {B : Matrix κ ν ℝ}
    (hF : Tendsto F atTop (𝓝 A)) (hG : Tendsto G atTop (𝓝 B)) :
    Tendsto (fun n => F n * G n) atTop (𝓝 (A * B)) :=
  ((continuous_fst.matrix_mul continuous_snd).tendsto _).comp (hF.prodMk_nhds hG)

omit [Fintype κ] [Fintype ν] in
theorem inverse_limit [DecidableEq ι] (F : ℕ → Matrix ι ι ℝ) (h : Tendsto F atTop (𝓝 1)) :
    Tendsto (fun n => (F n)⁻¹) atTop (𝓝 1) ∧
      ∀ᶠ n in atTop, F n * (F n)⁻¹ = 1 := by
  have H := continuousAt_matrix_inv (1 : Matrix ι ι ℝ) (by
    rw [Ring.inverse_eq_inv', det_one]
    exact continuousAt_inv₀ one_ne_zero)
  constructor
  · simpa [Function.comp_def] using H.tendsto.comp h
  · have hd : Tendsto (fun n => (F n).det) atTop (𝓝 1) := by
      simpa [Function.comp_def] using ((continuous_id.matrix_det).tendsto _).comp h
    filter_upwards [hd.eventually_ne one_ne_zero] with n hn
    exact mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hn)

omit [Fintype ν] in
/-- An approximate right inverse that converges can be corrected to an exact
one without changing its limit. No bound on the original matrices is needed. -/
theorem correct_inverse [DecidableEq ι] (Y : ℕ → Matrix ι κ ℝ) (W : ℕ → Matrix κ ι ℝ) (L : Matrix κ ι ℝ)
    (hw : Tendsto W atTop (𝓝 L)) (h : Tendsto (fun n => Y n * W n) atTop (𝓝 1)) :
    ∃ T : ℕ → Matrix κ ι ℝ, Tendsto T atTop (𝓝 L) ∧ ∀ᶠ n in atTop, Y n * T n = 1 := by
  obtain ⟨ha, hb⟩ := inverse_limit _ h
  refine ⟨fun n => W n * (Y n * W n)⁻¹, ?_, ?_⟩
  · simpa using matrix_limit hw ha
  · filter_upwards [hb] with n hn
    rw [← Matrix.mul_assoc]
    exact hn

omit [Fintype ν] in
/-- A family with a right-invertible coefficient matrix, a fixed invertible scale
matrix, a diagonal of growth rates with convergent reciprocals, and o(1) error. -/
theorem scaled_lift [DecidableEq ι] [DecidableEq κ] (A : Matrix ι κ ℝ) (V : Matrix κ κ ℝ)
    (ha : ∃ B : Matrix κ ι ℝ, A * B = 1) (hv : IsUnit V.det)
    (Y E : ℕ → Matrix ι κ ℝ) (D W : ℕ → Matrix κ κ ℝ) (L : Matrix κ κ ℝ)
    (he : Tendsto E atTop (𝓝 0)) (hw : Tendsto W atTop (𝓝 L))
    (hd : ∀ᶠ n in atTop, D n * W n = 1)
    (hy : ∀ᶠ n in atTop, Y n = A * D n * V + E n) :
    ∃ (T : ℕ → Matrix κ ι ℝ) (R : Matrix κ ι ℝ),
      Tendsto T atTop (𝓝 R) ∧ ∀ᶠ n in atTop, Y n * T n = 1 := by
  obtain ⟨B, hb⟩ := ha
  let Z := fun n => V⁻¹ * W n * B
  have hz : Tendsto Z atTop (𝓝 (V⁻¹ * L * B)) :=
    matrix_limit (matrix_limit tendsto_const_nhds hw) tendsto_const_nhds
  have h : Tendsto (fun n => Y n * Z n) atTop (𝓝 1) := by
    have h₀ := (tendsto_const_nhds (x := (1 : Matrix ι ι ℝ))).add (matrix_limit he hz)
    rw [Matrix.zero_mul, add_zero] at h₀
    apply h₀.congr'
    filter_upwards [hy, hd] with n hn hn'
    dsimp only [Z]
    rw [hn, Matrix.add_mul, ← Matrix.mul_assoc (A*D n*V), ← Matrix.mul_assoc (A*D n*V), Matrix.mul_assoc _ V,
      mul_nonsing_inv _ hv, Matrix.mul_one, Matrix.mul_assoc _ (D n), hn', Matrix.mul_one, hb]
  obtain ⟨T, ht, ht'⟩ := correct_inverse Y Z _ hz h
  exact ⟨T, _, ht, ht'⟩

end
end DivisorWeights
end
