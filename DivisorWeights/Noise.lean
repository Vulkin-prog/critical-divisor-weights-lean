module

public import DivisorWeights.BasisData
public import DivisorWeights.Optimal

/-! # Exact worst-case measurement cost for arbitrary real estimators -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace DivisorWeights
public section

open Polynomial Lagrange
variable {d : ℕ} {v x a : Fin d → ℝ} {i j : Fin d} {P : ℝ[X]}

theorem tolerance_bound (a ε e : Fin d → ℝ) (b : ℝ) (he : ∀ i, |e i| ≤ ε i) :
    loss a b e ≤ (∑ i, |a i| * ε i) / |b| := by
  rw [loss, abs_div]
  exact div_le_div_of_nonneg_right ((abs_sum_le_sum_abs _ _).trans
    (sum_le_sum (fun i _ => by rw [abs_mul]; gcongr; apply he))) (abs_nonneg _)

/-- Exact sharp box-noise gain under independent deterministic tolerances.
This includes mixed-sign estimators. -/
theorem worst_case (a ε : Fin d → ℝ) (b : ℝ) (hε : ∀ i, 0 ≤ ε i) :
    IsGreatest {u : ℝ | ∃ e, (∀ i, |e i| ≤ ε i) ∧ loss a b e = u}
      ((∑ i, |a i| * ε i) / |b|) := by
  let e := fun i => if 0 ≤ a i then ε i else -ε i
  constructor
  · refine ⟨e, fun i => ?_, ?_⟩
    · unfold e
      split <;> simp [abs_of_nonneg (hε i)]
    · have h (i : Fin d) : a i * e i = |a i| * ε i := by
        unfold e
        split
        · next hi => rw [abs_of_nonneg hi]
        · next hi => rw [abs_of_neg (lt_of_not_ge hi), neg_mul, mul_neg]
      rw [loss, abs_div, sum_congr rfl (fun i _ => h i),
        abs_of_nonneg (sum_nonneg fun i _ => mul_nonneg (abs_nonneg _) (hε i))]
  · rintro _ ⟨e, he, rfl⟩
    exact tolerance_bound _ _ _ _ he

/-- Both sources of error enter only once. The first one can be the output of
any even-sector reconstruction routine. -/
theorem total_error (a x B e ε : Fin d → ℝ) (κ estimate δ : ℝ)
    (hb : beta x a ≠ 0)
    (he : ∀ i, |e i| ≤ ε i)
    (hc : |(∑ i, a i * (B i - 1 - ((1-x i) * exp (-x i)) * κ)) - estimate| ≤ δ) :
    |((∑ i, a i * (B i + e i - 1)) - estimate) / beta x a - κ| ≤
      (δ + ∑ i, |a i| * ε i) / |beta x a| := by
  let C := ∑ i, a i * (B i - 1 - ((1-x i) * exp (-x i)) * κ)
  have H : (∑ i, a i * (B i + e i - 1)) = C + beta x a * κ + ∑ i, a i * e i := by
    unfold C beta
    rw [sum_mul, ← sum_add_distrib, ← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    ring
  rw [H, div_sub' hb, abs_div]
  rw [show C + beta x a * κ + ∑ i, a i * e i - estimate - beta x a * κ =
    C - estimate + ∑ i, a i * e i by ring]
  apply div_le_div_of_nonneg_right _ (abs_nonneg _)
  apply (abs_add_le _ _).trans
  refine add_le_add hc ((abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_))
  intro i _
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (he i) (abs_nonneg _)


end
end DivisorWeights
end
