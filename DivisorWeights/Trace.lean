module

public import DivisorWeights.Certificate

/-! # The exact sum of the optimal nodes -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace DivisorWeights
@[expose] public section

open Polynomial Lagrange
variable {d : ℕ} {v x a : Fin d → ℝ} {i j : Fin d} {P : ℝ[X]}

/-- The optimal parameter sum is fixed before solving the system. -/
theorem sum_nodes (hp : ∀ i, 0 < x i) (hi : Function.Injective x) (hs : stationary x) :
    ∑ i, x i = (d:ℝ)*(2*d+1) := by
  let q := fun i j => x i^2/(x i^2-x j^2)
  have he (i) : x i - 3 = 4 * ∑ j, q i j := by
    rw [gap_equation hp hi hs, ← add_sum_erase _ (q i) (mem_univ i),
      show q i i = 0 by simp [q], zero_add]
  have hj (i j) : q i j + q j i = if i = j then 0 else 1 := by
    split
    · next h => simp [q,h]
    · next h =>
      have hn := sub_ne_zero.mpr (show x i^2 ≠ x j^2 from (square_injective hp hi).ne h)
      rw [show q j i = -(x j^2/(x i^2-x j^2)) by unfold q; rw [← neg_sub (x i^2) (x j^2),
        div_neg]]
      unfold q
      rw [← sub_eq_add_neg, ← sub_div, div_self hn]
  have H : (∑ i, ∑ j, q i j) + (∑ i, ∑ j, q i j) = (d:ℝ)*((d:ℝ)-1) := by
    conv => lhs; rhs; rw [sum_comm]
    rw [← sum_add_distrib]
    have h (i) : (∑ j, q i j + ∑ j, q j i) = (d:ℝ)-1 := by
      rw [← sum_add_distrib, sum_congr rfl (fun j _ => hj i j),
        ← add_sum_erase _ _ (mem_univ i)]
      simp only [ite_true, zero_add]
      rw [sum_congr rfl (g := fun _ => (1:ℝ)) (fun j hj =>
        ite_eq_right ((mem_erase.mp hj).1.symm))]
      have hd : 1 ≤ d := Nat.zero_lt_of_lt i.isLt
      simp [card_erase_of_mem, Nat.cast_sub hd]
    rw [sum_congr rfl (fun i _ => h i)]
    simp
    ring
  have J := sum_congr (s₁ := univ) rfl (fun i _ => he i)
  rw [sum_sub_distrib, ← mul_sum] at J
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at J
  linarith

end
end DivisorWeights
end
