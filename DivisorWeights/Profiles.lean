module

public import DivisorWeights.BasisData
public import DivisorWeights.Corner

/-! # The four reflected profiles and their mixed derivatives -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace DivisorWeights
public section


theorem channel_derivative (i : Bool) (z : ℂ) : HasDerivAt (channel i) (profile i z) z := by
  cases i
  · exact hasDerivAt_id' z
  · have h := (hasDerivAt_id' z).neg
    convert h.fun_mul h.cexp using 1
    · funext; rfl
    · simp [profile]
      ring

theorem split_primitive (κ : ℂ) (i j : Bool) (z w : ℂ) :
    signedPrimitive (primitive κ) i j z w =
      channel i z * channel j w + κ * channel (!i) z * channel (!j) w := by
  cases i <;> cases j <;>
    simp [signedPrimitive, primitive, channel, sub_eq_add_neg, Complex.exp_add,
      Complex.exp_neg] <;>
    field_simp

/-- Actual mixed derivatives, simultaneously for all four sign pairs. -/
theorem four_profiles (κ : ℂ) (i j : Bool) (z w : ℂ) :
    deriv (fun v => deriv (fun u => signedPrimitive (primitive κ) i j u v) z) w =
      profile i z * profile j w + κ * profile (!i) z * profile (!j) w := by
  have E (v : ℂ) :
      deriv (fun u => signedPrimitive (primitive κ) i j u v) z =
        profile i z * channel j v + κ * profile (!i) z * channel (!j) v := by
    simp_rw [split_primitive]
    exact (((channel_derivative i z).mul_const (channel j v)).add
      (((channel_derivative (!i) z).const_mul κ).mul_const (channel (!j) v))).deriv
  simp_rw [E]
  exact (((channel_derivative j w).const_mul (profile i z)).add
    ((channel_derivative (!j) w).const_mul (κ*profile (!i) z))).deriv

/-- A direct version taking precisely the extracted polynomial hypotheses. -/
theorem corner_formula (F : ℂ → ℂ → ℂ)
    (hp : ∀ w, ∃ P : Polynomial ℂ, ∀ z, F z w = P.eval z)
    (hq : ∀ z, ∃ Q : Polynomial ℂ, ∀ w, F z w = Q.eval w)
    (h₀ : ∀ z, F z 0 = 0) (h₁ : ∀ w, F 0 w = 0)
    (hx : ∀ n : ℕ, slow (fun z => F z (Complex.I*n)))
    (hy : ∀ n : ℕ, slow (F (Complex.I*n))) (i j : Bool) (z w : ℂ) :
    let J := fun u v => u*v + Complex.exp (-u-v) * F u v
    deriv (fun v => deriv (fun u => signedPrimitive J i j u v) z) w =
      profile i z * profile j w + F 1 1 * profile (!i) z * profile (!j) w := by
  have H : (fun u v => u*v + Complex.exp (-u-v) * F u v) = primitive (F 1 1) := by
    funext u v
    rw [collapse F hp hq h₀ h₁ hx hy u v]
    rfl
  rw [H]
  exact four_profiles ..

end
end DivisorWeights
end
