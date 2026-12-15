module

public import DivisorWeights.BasisData
public import DivisorWeights.DoubleRoots

/-! # First-order Hermite interpolation at arbitrary distinct real nodes -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace DivisorWeights
public section

open Polynomial Lagrange
variable {d : ℕ} {v x a : Fin d → ℝ} {i j : Fin d} {P : ℝ[X]}

theorem piece_degree (hv : Function.Injective v) (P : ℝ[X]) (i : Fin d) :
    (piece v P i).natDegree ≤ 2*d-1 := by
  unfold piece
  apply natDegree_mul_le.trans
  rw [natDegree_pow, natDegree_basis hv.injOn (mem_univ _), card_univ, Fintype.card_fin]
  refine (Nat.add_le_add_left (natDegree_add_le ..) _).trans ?_
  have h := i.isLt
  refine (Nat.add_le_add_left (max_le_max le_rfl (natDegree_mul_le)) _).trans ?_
  simp only [natDegree_C, natDegree_X_sub_C]
  omega

theorem piece_value (hv : Function.Injective v) (P : ℝ[X]) (j : Fin d) :
    eval (v j) (∑ i, piece v P i) = P.eval (v j) := by
  rw [eval_finsetSum, sum_eq_single_of_mem j (mem_univ j)]
  · simp [piece, eval_basis_self hv.injOn (mem_univ j)]
  · intro i _ h
    simp [piece, eval_basis_of_ne h (mem_univ j)]

theorem piece_slope (hv : Function.Injective v) (P : ℝ[X]) (j : Fin d) :
    eval (v j) (derivative (∑ i, piece v P i)) = eval (v j) (derivative P) := by
  rw [map_sum, eval_finsetSum, sum_eq_single_of_mem j (mem_univ j)]
  · simp [piece, derivative_mul, derivative_pow, eval_basis_self hv.injOn (mem_univ j)]
  · intro i _ h
    simp [piece, derivative_mul, derivative_pow, eval_basis_of_ne h (mem_univ j)]

/-- Hermite interpolation with degree strictly below twice the number of nodes. -/
theorem hermite (hv : Function.Injective v) (hp : P.natDegree < 2*d) :
    P = ∑ i, piece v P i := by
  exact hermite_unique hv hp (lt_of_le_of_lt
    (natDegree_sum_le_of_forall_le _ _ (fun i _ => piece_degree hv P i)) (by omega))
    (fun j => (piece_value hv P j).symm) (fun j => (piece_slope hv P j).symm)

/-- Removing the squared nodal polynomial cancels the top coefficient. -/
theorem remove_top (hd : 0 < d) (v : Fin d → ℝ) :
    ((X : ℝ[X]) ^ (2*d) - nodal univ v ^ 2).natDegree < 2*d := by
  exact IsMonicOfDegree.natDegree_sub_lt (by omega)
    ⟨natDegree_X_pow _, monic_X_pow _⟩
    ⟨by simp [natDegree_pow, natDegree_nodal], nodal_monic.pow _⟩

end
end DivisorWeights
end
