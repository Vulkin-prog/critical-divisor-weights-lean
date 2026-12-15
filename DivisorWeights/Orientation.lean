module

public import DivisorWeights.Quartic

/-! # Uniform orientation of the quartic coefficients -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace DivisorWeights
@[expose] public section

open ArithmeticFunction PowerSeries
variable {a b c d m n k : ℕ} {L : ℝ}

theorem core_pair_pos (h : reduced a b c d) (hL : 0 < L) :
    positiveSeries (core L (18*a*b) * core L (4*c*d)) := by
  obtain ⟨ha,hb,hc,hd,_⟩ := h
  apply positive_mul
  · apply core_positive hL
    nlinarith
  · apply core_positive hL
    nlinarith

theorem core_four_pos (h : reduced a b c d) (hL : 0 < L) :
    positiveSeries (core L a * core L b * core L c * core L d) := by
  obtain ⟨ha,hb,hc,hd,_⟩ := h
  exact positive_mul (positive_mul (positive_mul (core_positive hL ha) (core_positive hL hb))
    (core_positive hL hc)) (core_positive hL hd)

theorem grouped_orientation (h : reduced a b c d) (hL : 0 < L)
    (hs : Squarefree (a*b*c*d)) (hk : total a b c d + 1 ≤ k) :
    0 < (-1:ℝ)^k * (-(liouville (a*b*c*d) : ℝ) * coeff k (paired L a b c d)) := by
  have H := oriented (grouped_form h L) (core_pair_pos h hL) hL hk
  rw [pow_succ] at H
  rw [four_sign h hs]
  unfold total at H
  convert H using 1
  ring

theorem direct_orientation (h : reduced a b c d) (hL : 0 < L)
    (hs : Squarefree (a*b*c*d)) (hk : total a b c d - 4 ≤ k) :
    0 < (-1:ℝ)^(k+1) * (-(liouville (a*b*c*d) : ℝ) * coeff k (direct L a b c d)) := by
  have H := oriented (direct_form h L) (core_four_pos h hL) hL hk
  have ht : (liouville (a*b*c*d) : ℝ) = (-1:ℝ)^(total a b c d-4) :=
    calc
      _ = (-1:ℝ)^(total a b c d) := four_sign h hs
      _ = _ := by
        conv => lhs; rw [← Nat.sub_add_cancel (total_lower h), pow_add]
        norm_num
  rw [ht, pow_succ]
  convert H using 1
  ring

/-- The pointwise content of both sign statements from the eleven-factor input. -/
theorem eleven (h : reduced a b c d) (hL : 0 < L)
    (hs : Squarefree (a*b*c*d)) (hr : omegaCount (a*b*c*d) ≤ 11) :
    (∀ j ≥ 12, 0 < (-1:ℝ)^j * (-(liouville (a*b*c*d) : ℝ) * coeff j (paired L a b c d))) ∧
    (∀ j ≥ 7, 0 < (-1:ℝ)^(j+1) * (-(liouville (a*b*c*d) : ℝ) * coeff j (direct L a b c d))) := by
  have hu : total a b c d ≤ 11 := by rwa [total, ← four_omega h]
  exact ⟨fun _ hj => grouped_orientation h hL hs (by omega),
    fun _ hj => direct_orientation h hL hs (by omega)⟩

end
end DivisorWeights
end
