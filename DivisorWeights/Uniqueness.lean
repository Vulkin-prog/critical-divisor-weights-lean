module

public import DivisorWeights.Rigidity

/-! # Uniqueness by comparing the largest ratio of corresponding nodes -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace DivisorWeights
@[expose] public section

open Polynomial Lagrange
variable {d : ℕ} {v x a : Fin d → ℝ} {i j : Fin d} {P : ℝ[X]}

theorem compare_gaps {A B C D : ℝ} (h : 0 < (A-B)*(C-D)) (hc : B*C ≤ A*D) :
    A/(A-B) ≤ C/(C-D) := by
  apply le_of_mul_le_mul_right _ h
  have hn := (mul_ne_zero_iff.mp h.ne')
  rw [← mul_assoc, div_mul_cancel₀ _ hn.1, mul_comm (A-B), ← mul_assoc, div_mul_cancel₀ _ hn.2]
  linarith

theorem compare_nodes {y : Fin d → ℝ} (hp : ∀ i, 0 < x i) (hq : ∀ i, 0 < y i)
    (hx : StrictMono x) (hy : StrictMono y)
    (hs : stationary x) (ht : stationary y) : x ≤ y := by
  intro k
  obtain ⟨i, _, hi⟩ := exists_max_image univ (fun i => x i / y i) ⟨k, mem_univ _⟩
  have H : x i ≤ y i := by
    suffices h : x i - 3 ≤ y i - 3 by linarith
    rw [gap_equation hp hx.injective hs, gap_equation hq hy.injective ht]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply sum_le_sum
    intro j hj
    have R := (div_le_div_iff₀ (hq j) (hq i)).mp (hi j (mem_univ _))
    have S := pow_le_pow_left₀ (mul_pos (hp j) (hq i)).le R 2
    rw [mul_pow, mul_pow] at S
    apply compare_gaps _ S
    rcases (mem_erase.mp hj).1.lt_or_gt with h|h
    · exact mul_pos (sub_pos.mpr (pow_lt_pow_left₀ (hx h) (hp j).le (by decide)))
        (sub_pos.mpr (pow_lt_pow_left₀ (hy h) (hq j).le (by decide)))
    · exact mul_pos_of_neg_of_neg (sub_neg.mpr (pow_lt_pow_left₀ (hx h) (hp i).le (by decide)))
        (sub_neg.mpr (pow_lt_pow_left₀ (hy h) (hq i).le (by decide)))
  exact (div_le_one (hq k)).mp ((hi k (mem_univ k)).trans ((div_le_one (hq i)).mpr H))

/-- Positive stationary nodes are unique once sorted. -/
theorem unique_ordered {y : Fin d → ℝ} (hp : ∀ i, 0 < x i) (hq : ∀ i, 0 < y i)
    (hx : StrictMono x) (hy : StrictMono y)
    (hs : stationary x) (ht : stationary y) : x = y :=
  le_antisymm (compare_nodes hp hq hx hy hs ht) (compare_nodes hq hp hy hx ht hs)

/-- A normalized extremizer is unique in both nodes and weights, in increasing order. -/
theorem unique_rule {y b : Fin d → ℝ} (hp : ∀ i, 0 < x i) (hq : ∀ i, 0 < y i)
    (hx : StrictMono x) (hy : StrictMono y)
    (h₀ : jet x a 0 = 1) (h₁ : jet y b 0 = 1)
    (hz : ∀ k, 0 < k → k < 2*d → jet x a k = 0)
    (hw : ∀ k, 0 < k → k < 2*d → jet y b k = 0) : x = y ∧ a = b := by
  obtain ⟨rfl, hs⟩ := forced_design hp hx.injective h₀ hz
  obtain ⟨rfl, ht⟩ := forced_design hq hy.injective h₁ hw
  obtain rfl := unique_ordered hp hq hx hy hs ht
  exact ⟨rfl, rfl⟩

end
end DivisorWeights
end
