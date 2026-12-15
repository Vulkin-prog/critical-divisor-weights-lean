module

public import DivisorWeights.BasisData
public import DivisorWeights.DoubleRoots

/-! # The directional minimum at every generalized distribution level -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace DivisorWeights
public section

open Polynomial Lagrange
variable {d : ℕ} {v x a : Fin d → ℝ} {i j : Fin d} {P : ℝ[X]}

theorem polygon_iff (θ x y : ℝ) :
    polygon θ x y ↔ θ ≤ x ∧ x ≤ 1 ∧ θ ≤ y ∧ y ≤ 1 ∧ 7*min x y + 6*max x y ≥ 7 := by
  rcases le_total x y with h|h
  · rw [min_eq_left h, max_eq_right h]
    unfold polygon
    exact ⟨fun p => ⟨p.1,p.2.1,p.2.2.1,p.2.2.2.1,p.2.2.2.2.1⟩,
      fun ⟨a,b,c,d,e⟩ => ⟨a,b,c,d,e,by linarith⟩⟩
  · rw [min_eq_right h, max_eq_left h]
    unfold polygon
    constructor
    · rintro ⟨a,b,c,d,_,e⟩; exact ⟨a,b,c,d,by linarith⟩
    · rintro ⟨a,b,c,d,e⟩; exact ⟨a,b,c,d,by linarith,by linarith⟩

theorem polygon_flip (θ x y : ℝ) : polygon θ x y ↔ polygon θ y x := by
  rw [polygon_iff, polygon_iff, min_comm, max_comm]
  tauto

/-- Two distinct supporting half-planes even after simultaneous reflection. -/
theorem separated {θ x y : ℝ} (h : polygon θ x y) :
    14/13 ≤ x+y ∧ (1-x)+(1-y) ≤ 12/13 ∧ ¬polygon θ (1-x) (1-y) := by
  obtain ⟨_,_,_,_,h₁,h₂⟩ := h
  refine ⟨by linarith, by linarith, ?_⟩
  rintro ⟨_,_,_,_,h₃,h₄⟩
  linarith

theorem diagonal_lower {x y t u : ℝ}
    (h₁ : 7*x+6*y ≥ 7) (h₂ : 6*x+7*y ≥ 7)
    (hu : 6*u ≤ 7*t) (ht : 6*t ≤ 7*u) :
    (t+u)*(7/13) ≤ t*x+u*y := by
  linarith only [mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr h₁),
    mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr h₂)]

theorem side_lower {θ x y t u : ℝ}
    (h : 6*x+7*y ≥ 7) (hy : θ ≤ y) (ht : 0 ≤ t) (hu : 7*t ≤ 6*u) :
    t*(7-7*θ)/6+u*θ ≤ t*x+u*y := by
  linarith only [mul_nonneg ht (sub_nonneg.mpr h),
    mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hy)]

end
end DivisorWeights
end
