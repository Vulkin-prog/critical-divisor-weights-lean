module

public import DivisorWeights.BasisData
public import DivisorWeights.Uniqueness

/-! # A posteriori enclosures by the maximum-ratio principle -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace DivisorWeights
public section

open Polynomial Lagrange
variable {d : ℕ} {v x a : Fin d → ℝ} {i j : Fin d} {P : ℝ[X]}

theorem comparison {y : Fin d → ℝ} {a b : ℝ} (ha : 0 ≤ a)
    (hp : ∀ i, 0 < x i) (hq : ∀ i, 0 < y i) (hx : StrictMono x) (hy : StrictMono y)
    (hs : ∀ i, a*x i ≤ rhsNode x i) (ht : ∀ i, rhsNode y i ≤ b*y i) (k : Fin d) :
    a*x k ≤ b*y k := by
  obtain ⟨i, _, hi⟩ := exists_max_image univ (fun i => x i / y i) ⟨k, mem_univ _⟩
  have H : a*x i ≤ b*y i := by
    apply (hs i).trans
    apply le_trans _ (ht i)
    unfold rhsNode
    apply add_le_add_right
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
  have J := (div_le_div_iff₀ (hq k) (hq i)).mp (hi k (mem_univ _))
  apply le_of_mul_le_mul_right _ (hq i)
  linarith only [mul_le_mul_of_nonneg_left J ha, mul_le_mul_of_nonneg_right H (hq k).le]

/-- Relative residuals certify simultaneous relative enclosures of every ordered node.
No bound on the inverse Jacobian is required. -/
theorem certified_nodes {y : Fin d → ℝ} {ε : ℝ} (he : ε ≤ 1)
    (hp : ∀ i, 0 < x i) (hq : ∀ i, 0 < y i) (hx : StrictMono x) (hy : StrictMono y)
    (hs : stationary x) (ht : ∀ i, |rhsNode y i - y i| ≤ ε*y i) (i : Fin d) :
    |x i - y i| ≤ ε*y i := by
  have H (j : Fin d) : x j = rhsNode x j := by
    unfold rhsNode
    linarith [gap_equation hp hx.injective hs j]
  have U := comparison (a := 1) (b := 1+ε) zero_le_one hp hq hx hy
    (fun j => by rw [one_mul]; exact (H j).le)
    (fun j => by linarith [(abs_le.mp (ht j)).2]) i
  have D := comparison (a := 1-ε) (b := 1) (by linarith) hq hp hy hx
    (fun j => by linarith [(abs_le.mp (ht j)).1])
    (fun j => by rw [one_mul]; exact (H j).ge) i
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end
end DivisorWeights
end
