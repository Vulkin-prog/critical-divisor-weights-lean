module

public import DivisorWeights.Factorials

/-! # Integer roots of the transformed polynomial -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace DivisorWeights
@[expose] public section

open Polynomial Lagrange
variable {d : ℕ} {v x a : Fin d → ℝ} {i j : Fin d} {P : ℝ[X]}

theorem gap_zero (h : gaussian x a) {k : ℕ} (hk : 2 ≤ k) (hk' : k ≤ 2*d+1) :
    gap x a k = 0 := sub_eq_zero.mpr (h _ hk hk').symm

theorem rise_root (h : gaussian x a) (i : Fin d) :
    eval ((i.val : ℝ) + 3) (rise x) = 0 := by
  have H := transform x a (i.val+2)
  rw [sum_eq_zero (fun j hj => mul_eq_zero_of_right _ (gap_zero h (by omega)
    (by have := mem_range.mp hj; omega)))] at H
  have he := (mul_eq_zero.mp H).resolve_left (by positivity)
  push_cast at he
  rwa [show (i.val : ℝ) + 3 = (i.val+2:ℝ) + 1 by ring]

/-- Factorial exactness alone determines the transformed polynomial. -/
theorem rise_roots (hd : 0 < d) (h : gaussian x a) :
    rise x = nodal univ (fun i : Fin d => (i.val : ℝ) + 3) := by
  let f := fun i : Fin d => (i.val : ℝ) + 3
  have hi : Function.Injective f := by
    intro i j h'
    exact Fin.ext (by exact_mod_cast add_right_cancel h')
  have hdvd := divide_nodes (P := rise x - nodal univ f) hi univ (by
    intro i _
    rw [eval_sub, eval_nodal_at_node (mem_univ i), sub_zero]
    exact rise_root h i)
  by_contra! hn
  have hle := natDegree_le_of_dvd hdvd (sub_ne_zero.mpr hn)
  rw [degree_nodes] at hle
  exact not_le.mpr (IsMonicOfDegree.natDegree_sub_lt hd.ne' (rise_monic x)
    ⟨degree_nodes f, nodal_monic⟩) hle

theorem shift_grid (d : ℕ) (t : ℝ) :
    (t-2-d) * (∏ i : Fin d, ((t+1) - (i.val+3:ℝ))) =
      (t-2) * (∏ i : Fin d, (t - (i.val+3:ℝ))) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc (fun i : Fin (d+1) => t - (i.val+3:ℝ))]
    simp only [Fin.val_castSucc, Fin.val_last, Nat.cast_add, Nat.cast_one]
    linear_combination (t-2-(d+1:ℝ)) * ih

/-- A first-order difference equation valid even at the roots. -/
theorem shift_rise (hd : 0 < d) (h : gaussian x a) (t : ℝ) :
    (t-2-d) * (rise x).eval (t+1) = (t-2) * (rise x).eval t := by
  rw [rise_roots hd h, eval_nodal, eval_nodal]
  exact shift_grid d t

end
end DivisorWeights
end
