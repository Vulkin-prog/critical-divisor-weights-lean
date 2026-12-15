module

public import DivisorWeights.Slice

/-! # Optimal real nodes for every number of smoothings -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace DivisorWeights
@[expose] public section

open Polynomial Lagrange
variable {d : ℕ} {v x a : Fin d → ℝ} {i j : Fin d} {P : ℝ[X]}

/-- The stationary equations admit a configuration of distinct positive points. -/
theorem exists_stationary (d : ℕ) :
    ∃ x : Fin d → ℝ, (∀ i, 0 < x i) ∧ Function.Injective (fun j => x j ^ 2) ∧ stationary x := by
  obtain ⟨v, hp, hs, hv, hm⟩ := interior_maximum d
  let h := 1 - ∑ j, v j
  have hh : 0 < h := sub_pos.mpr hs
  let x := fun i => v i / h
  have hx (i) : v i = h*x i := by unfold x; field_simp
  have hxp (i) : 0 < x i := div_pos (hp i) hh
  have hi : Function.Injective (fun i => x i ^ 2) := by
    apply square_injective hxp
    intro i j he
    apply hv
    dsimp
    rw [hx, he, ← hx]
  refine ⟨x, hxp, hi, fun i => critical_slice (hxp i)
    (eval_basis_self hi.injOn (mem_univ i)) ?_⟩
  exact slice_maximum hp hh hx rfl hi hv hm i

/-- The optimal cancellation index 2d is achieved by positive nodes and weights.
The first remaining jet has strictly negative sign. -/
theorem optimal_jets (hd : 0 < d) :
    ∃ x a : Fin d → ℝ, (∀ i, 0 < x i) ∧ Function.Injective x ∧
      (∀ i, 0 < a i) ∧ jet x a 0 = 1 ∧
      (∀ k, 0 < k → k < 2*d → jet x a k = 0) ∧ jet x a (2*d) < 0 := by
  obtain ⟨x, hp, hv, hs⟩ := exists_stationary d
  obtain ⟨h₀, hz, hl⟩ := stationary_jets hd hv hs
  refine ⟨x, weights x, hp, fun _ _ h => hv (congrArg (· ^ 2) h),
    weights_pos hv hp, h₀, hz, ?_⟩
  rw [hl]
  exact neg_neg_of_pos (sq_pos_of_ne_zero (prod_ne_zero_iff.mpr
    (fun i _ => neg_ne_zero.mpr (sq_pos_of_pos (hp i)).ne')))

/-- The maximum is sharp even for arbitrary signed coefficients and repeated nonzero nodes. -/
theorem jet_limit (hd : 0 < d) (hx : ∀ i, x i ≠ 0) (h₀ : jet x a 0 ≠ 0) :
    ∃ k, 0 < k ∧ k ≤ 2*d ∧ jet x a k ≠ 0 := by
  by_contra! hn
  have H := hn (2*d) (by omega) le_rfl
  rw [forced_jet hd (fun k hk hl => hn k hk hl.le)] at H
  exact mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ (prod_ne_zero_iff.mpr
    (fun i _ => neg_ne_zero.mpr (pow_ne_zero _ (hx i)))))) h₀ H

end
end DivisorWeights
end
