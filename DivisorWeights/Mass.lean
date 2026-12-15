module

public import DivisorWeights.Mark

/-! # Lower bounds for the direct and grouped cores -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace DivisorWeights
@[expose] public section

open ArithmeticFunction PowerSeries
variable {a b c d m n k : ℕ} {L : ℝ}

variable {η : ℝ}

theorem four_content (h : reduced a b c d) :
    contentLog (a*b*c*d) = contentLog a * contentLog b * contentLog c * contentLog d := by
  obtain ⟨_,_,_,_,_,_,_,_,ab,ac,ad,bc,bd,cd⟩ := h
  rw [content_mul ((ad.mul_left bd).mul_left cd), content_mul (ac.mul_left bc), content_mul ab]

theorem pair_content (h : reduced a b c d) :
    contentLog (18*a*b) * contentLog (4*c*d) =
      contentLog (a*b*c*d) * (log 2^2 * log 3) := by
  obtain ⟨_,_,H,J⟩ := grouped_counts h
  rw [H,J,four_content h]
  ring

theorem available_mark (h : reduced a b c d)
    (hr : ∀ p ∈ (a*b*c*d).primeFactors, η*L ≤ log p) :
    ∃ p ∈ a.primeFactors, p ∈ (18*a*b).primeFactors ∧ η*L ≤ log p := by
  obtain ⟨ha,hb,hc,hd,_⟩ := h
  have hn : a.primeFactors.Nonempty := card_pos.mp (omega_pos ha)
  obtain ⟨p,hp⟩ := hn
  have h₁ : a ∣ 18*a*b := (Nat.dvd_mul_left a 18).trans (Nat.dvd_mul_right _ _)
  have h₂ : a ∣ a*b*c*d := ((Nat.dvd_mul_right a b).trans (Nat.dvd_mul_right _ c)).trans
    (Nat.dvd_mul_right _ d)
  exact ⟨p,hp,Nat.primeFactors_mono h₁ (by positivity) hp,
    hr p (Nat.primeFactors_mono h₂ (by positivity) hp)⟩

theorem pair_lower (h : reduced a b c d) (hL : 0 < L) (he : 0 < η)
    (hr : ∀ p ∈ (a*b*c*d).primeFactors, η*L ≤ log p) (k : ℕ) :
    η^k / (k.factorial:ℝ) * (η*L)^total a b c d * (log 2^2 * log 3) ≤
      coeff k (core L (18*a*b) * core L (4*c*d)) := by
  obtain ⟨p,_,hp,hm⟩ := available_mark h hr
  have hu := content_rough hL he hr
  rw [four_omega h] at hu
  have hl := pair_content h
  obtain ⟨ha,hb,hc,hd,_⟩ := h
  have hi : 1 < 18*a*b := by nlinarith
  have hj : 1 < 4*c*d := by nlinarith
  apply le_trans _ (retain_left (core_positive hL hi) (core_positive hL hj) k)
  apply le_trans _ (mul_le_mul (marked_prime hL hp he hm k) (core_zero_lower L hj)
    (content_pos _).le ((core_positive hL hi) k).le)
  rw [mul_assoc _ (contentLog (18*a*b)), hl, ← mul_assoc _ (contentLog (a*b*c*d))]
  have : 0 < log 3 := log_pos (by norm_num)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu (by positivity))
    (by positivity)

theorem direct_lower (h : reduced a b c d) (hL : 0 < L) (he : 0 < η)
    (hr : ∀ p ∈ (a*b*c*d).primeFactors, η*L ≤ log p) (k : ℕ) :
    η^k / (k.factorial:ℝ) * (η*L)^total a b c d ≤
      coeff k (core L a * core L b * core L c * core L d) := by
  obtain ⟨p,hp,_,hm⟩ := available_mark h hr
  have hu := content_rough hL he hr
  rw [four_omega h,four_content h] at hu
  obtain ⟨ha,hb,hc,hd,_⟩ := h
  have A := core_positive hL ha
  have B := core_positive hL hb
  have C := core_positive hL hc
  have D := core_positive hL hd
  apply le_trans (mul_le_mul_of_nonneg_left hu (by positivity))
  rw [← mul_assoc, ← mul_assoc, ← mul_assoc]
  apply le_trans _ (retain_left (positive_mul (positive_mul A B) C) D k)
  apply mul_le_mul _ (core_zero_lower L hd) (content_pos _).le
    ((positive_mul (positive_mul A B) C) k).le
  apply le_trans _ (retain_left (positive_mul A B) C k)
  apply mul_le_mul _ (core_zero_lower L hc) (content_pos _).le ((positive_mul A B) k).le
  exact (mul_le_mul (marked_prime hL hp he hm k) (core_zero_lower L hb)
    (content_pos _).le (A k).le).trans (retain_left A B k)

end
end DivisorWeights
end
