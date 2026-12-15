module

public import DivisorWeights.BasisData

/-! # Uniqueness for first-order Hermite data -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace DivisorWeights
public section

open Polynomial Lagrange
variable {d : ℕ} {v x a : Fin d → ℝ} {i j : Fin d} {P : ℝ[X]}

/-- A polynomial vanishing at distinct nodes contains their nodal factor. -/
theorem divide_nodes (hv : Function.Injective v) (s : Finset (Fin d))
    (h : ∀ j ∈ s, P.eval (v j) = 0) : nodal s v ∣ P := by
  induction s using Finset.induction_on generalizing P with
  | empty => simp
  | @insert i s hi ih =>
    rw [nodal_insert_eq_nodal hi]
    obtain ⟨Q, rfl⟩ := dvd_iff_isRoot.mpr (show IsRoot P (v i) from h i (mem_insert_self ..))
    apply mul_dvd_mul_left
    apply ih
    intro j hj
    have H := h j (mem_insert_of_mem hj)
    rw [eval_mul, eval_sub, eval_X, eval_C] at H
    exact (mul_eq_zero.mp H).resolve_left (sub_ne_zero.mpr (hv.ne (ne_of_mem_of_not_mem hj hi)))

/-- With both value and first derivative zero, the square divides. -/
theorem divide_twice (hv : Function.Injective v)
    (h : ∀ i, P.eval (v i) = 0) (h' : ∀ i, eval (v i) (derivative P) = 0) :
    nodal univ v ^ 2 ∣ P := by
  obtain ⟨Q, rfl⟩ := divide_nodes hv univ (fun i _ => h i)
  rw [sq]
  apply mul_dvd_mul_left
  apply divide_nodes hv
  intro i hi
  have H := h' i
  rw [derivative_mul, eval_add, eval_mul, eval_mul, eval_nodal_at_node hi,
    zero_mul, add_zero, eval_nodal_derivative_eval_node_eq hi] at H
  exact (mul_eq_zero.mp H).resolve_left (eval_nodal_not_at_node
    (fun _ hj => hv.ne (mem_erase.mp hj).1.symm))

/-- First-order data at d distinct points determine a polynomial of degree below 2d. -/
theorem hermite_unique (hv : Function.Injective v) {Q : ℝ[X]}
    (hp : P.natDegree < 2*d) (hq : Q.natDegree < 2*d)
    (h : ∀ i, P.eval (v i) = Q.eval (v i))
    (h' : ∀ i, eval (v i) (derivative P) = eval (v i) (derivative Q)) : P = Q := by
  by_contra! hn
  have D := divide_twice (P := P - Q) hv (by simp [h]) (by simp [h'])
  have H := natDegree_le_of_dvd D (sub_ne_zero.mpr hn)
  simp only [natDegree_pow, natDegree_nodal, card_univ, Fintype.card_fin] at H
  exact not_le.mpr (lt_of_le_of_lt (natDegree_sub_le ..) (max_lt hp hq)) H

end
end DivisorWeights
end
