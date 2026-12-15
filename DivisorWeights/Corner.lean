module

public import DivisorWeights.BasisData
public import DivisorWeights.Reflection

/-! # Collapse of a subquadratic corner polynomial -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace DivisorWeights
public section


open Polynomial

theorem trace_infty : Tendsto (fun n : ℕ => ‖Complex.I*n‖) atTop atTop := by
  simpa [norm_mul] using (tendsto_natCast_atTop_atTop (R := ℝ))

theorem trace_zero (P : ℂ[X])
    (h : Tendsto (fun n : ℕ => P.eval (Complex.I*n)) atTop (𝓝 0)) :
    ∀ z, P.eval z = 0 := by
  have hd : P.degree ≤ 0 := by
    by_contra! hn
    have H := P.tendsto_norm_atTop hn (z := fun n : ℕ => Complex.I*n) trace_infty
    obtain ⟨n, hn, hn'⟩ := ((H.eventually (eventually_gt_atTop 1)).and
      ((tendsto_zero_iff_norm_tendsto_zero.mp h).eventually (gt_mem_nhds zero_lt_one))).exists
    exact lt_asymm hn hn'
  rw [eq_C_of_degree_le_zero hd] at h ⊢
  simp only [eval_C] at h ⊢
  exact fun _ => tendsto_nhds_unique tendsto_const_nhds h

theorem trace_affine (P : ℂ[X]) (h₀ : P.eval 0 = 0) (h : slow (fun z => P.eval z)) (z : ℂ) :
    P.eval z = z * P.eval 1 := by
  have hP (w : ℂ) :
      P.eval w = w^2 * P.divX.divX.eval w + w * P.divX.coeff 0 := by
    have H := congrArg (eval w) P.X_mul_divX_add
    have J := congrArg (eval w) P.divX.X_mul_divX_add
    simp only [eval_add, eval_mul, eval_C, eval_X, coeff_zero_eq_eval_zero, h₀] at H J ⊢
    rw [← H, ← J]
    ring
  have hI : Tendsto (fun n : ℕ => (Complex.I*n)⁻¹) atTop (𝓝 0) :=
    tendsto_inv₀_cobounded.comp (tendsto_norm_atTop_iff_cobounded.mp trace_infty)
  have hq : ∀ w, P.divX.divX.eval w = 0 := by
    apply trace_zero
    have H := h.sub (hI.const_mul (P.divX.coeff 0))
    rw [mul_zero, sub_zero] at H
    apply H.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    rw [hP]
    have := Complex.I_ne_zero
    field_simp
    ring
  rw [hP,hP 1,hq,hq]
  ring

/-- Polynomial slices, a zero on each axis and strictly subquadratic growth
at the imaginary lattice points force a single coefficient. -/
theorem collapse (F : ℂ → ℂ → ℂ)
    (hp : ∀ w, ∃ P : ℂ[X], ∀ z, F z w = P.eval z)
    (hq : ∀ z, ∃ Q : ℂ[X], ∀ w, F z w = Q.eval w)
    (h₀ : ∀ z, F z 0 = 0) (h₁ : ∀ w, F 0 w = 0)
    (hx : ∀ n : ℕ, slow (fun z => F z (Complex.I*n)))
    (hy : ∀ n : ℕ, slow (F (Complex.I*n))) :
    ∀ z w, F z w = F 1 1 * z * w := by
  have H (n : ℕ) (z : ℂ) : F z (Complex.I*n) = z * F 1 (Complex.I*n) := by
    obtain ⟨P,hP⟩ := hp (Complex.I*n)
    simp only [hP]
    exact trace_affine P ((hP _).symm.trans (h₁ _)) (by simpa only [hP] using hx n) _
  have J (n : ℕ) (w : ℂ) : F (Complex.I*n) w = w * F (Complex.I*n) 1 := by
    obtain ⟨Q,hQ⟩ := hq (Complex.I*n)
    simp only [hQ]
    exact trace_affine Q ((hQ _).symm.trans (h₀ _)) (by
      have he : F (Complex.I*n) = fun w => Q.eval w := funext hQ
      rw [← he]; exact hy n) _
  have hu (w : ℂ) : ∀ z, F z w = w * F z 1 := by
    obtain ⟨P,hP⟩ := hp w
    obtain ⟨Q,hQ⟩ := hp 1
    have he : P = C w * Q := by
      apply eq_of_infinite_eval_eq
      apply (Set.infinite_range_of_injective (f := fun n : ℕ => Complex.I*n)
        (by intro i j h; exact_mod_cast mul_left_cancel₀ Complex.I_ne_zero h)).mono
      rintro _ ⟨n,rfl⟩
      change P.eval _ = eval _ (C w * Q)
      rw [eval_mul, eval_C, ← hP, ← hQ]
      exact J n w
    simp only [hP,hQ,he,eval_mul,eval_C, implies_true]
  intro z w
  have e := H 1 z
  rw [hu _ z,hu _ 1] at e
  have ez : F z 1 = z * F 1 1 :=
    mul_left_cancel₀ (show Complex.I*(1:ℕ) ≠ 0 by simp) (by rw [e]; ring)
  rw [hu w z, ez]
  ring

end
end DivisorWeights
end
