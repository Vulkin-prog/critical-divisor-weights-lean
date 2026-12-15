module

public import DivisorWeights.BasisData
public import DivisorWeights.Form

/-! # The two quartic series before averaging -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace DivisorWeights
public section

open ArithmeticFunction PowerSeries
variable {a b c d m n k : ℕ} {L : ℝ}

theorem total_lower (h : reduced a b c d) : 4 ≤ total a b c d := by
  obtain ⟨ha,hb,hc,hd,_⟩ := h
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (omega_pos ha) (omega_pos hb))
    (omega_pos hc)) (omega_pos hd)

theorem grouped_form (h : reduced a b c d) (L : ℝ) :
    factored L (total a b c d + 1) (paired L a b c d)
      (core L (18*a*b)*core L (4*c*d)) := by
  obtain ⟨H,J,_⟩ := grouped_counts h
  rw [show total a b c d + 1 = omegaCount (18*a*b)-1 + (omegaCount (4*c*d)-1) by
    unfold total; omega]
  exact combine (W_form ..) (W_form ..)

theorem direct_form (h : reduced a b c d) (L : ℝ) :
    factored L (total a b c d - 4) (direct L a b c d)
      (core L a * core L b * core L c * core L d) := by
  obtain ⟨ha,hb,hc,hd,_⟩ := h
  have A := omega_pos ha
  have B := omega_pos hb
  have C := omega_pos hc
  have D := omega_pos hd
  rw [show total a b c d - 4 = omegaCount a-1 + (omegaCount b-1) + (omegaCount c-1) +
    (omegaCount d-1) by unfold total; omega]
  exact combine (combine (combine (W_form ..) (W_form ..)) (W_form ..)) (W_form ..)

theorem initial_zeros (h : reduced a b c d) (L : ℝ) (hk : k < 5) :
    coeff k (paired L a b c d) = 0 := by
  have := total_lower h
  exact below (grouped_form h L) (by omega)

/-- The fifth coefficient is forced by the direct constant term, even for
non-squarefree inputs. The proof includes the first power of L that can survive. -/
theorem fifth (h : reduced a b c d) (hL : 0 < L) :
    L^5 * coeff 5 (paired L a b c d) =
      12 * (log 2)^2 * log 3 * coeff 0 (direct L a b c d) := by
  have hg := grouped_form h L
  have he := direct_form h L
  rcases (total_lower h).eq_or_lt with eq|lt
  · have B := grouped_counts h
    obtain ⟨ha,hb,hc,hd,_⟩ := h
    have pa := omega_pos ha
    have pb := omega_pos hb
    have pc := omega_pos hc
    have pd := omega_pos hd
    rw [← eq] at hg he
    unfold total at eq
    have A : omegaCount a = 1 := by omega
    have B' : omegaCount b = 1 := by omega
    have C : omegaCount c = 1 := by omega
    have D : omegaCount d = 1 := by omega
    rw [leading hg, leading he]
    simp only [map_mul, core_first, B.1, B.2.1, B.2.2.1, B.2.2.2, A, B', C, D]
    norm_num
    field_simp
    ring
  · rw [below hg (by omega), below he (by omega), mul_zero, mul_zero]

end
end DivisorWeights
end
