module

public import DivisorWeights.Interaction
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Comp

/-! # Existence of distinct positive interior nodes -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace DivisorWeights
@[expose] public section

open Polynomial Lagrange
variable {d : ℕ} {v x a : Fin d → ℝ} {i j : Fin d} {P : ℝ[X]}

theorem objective_pos (hp : ∀ i, 0 < v i) (hs : (∑ i, v i) < 1)
    (hv : Function.Injective (fun i => v i ^ 2)) : 0 < objective v := by
  refine mul_pos (mul_pos (sub_pos.mpr hs) (pow_pos (prod_pos fun i _ => hp i) _))
    (prod_pos fun i _ => prod_pos fun j hj => abs_pos.mpr (sub_ne_zero.mpr ?_))
  exact hv.ne (mem_erase.mp hj).1.symm

theorem square_injective (hp : ∀ i, 0 < v i) (hi : Function.Injective v) :
    Function.Injective (fun i => v i ^ 2) := by
  intro i j h
  apply hi
  exact (sq_eq_sq₀ (hp i).le (hp j).le).mp h

theorem seed (d : ℕ) : ∃ v ∈ Set.Icc (0 : Fin d → ℝ) 1, 0 < objective v := by
  let v : Fin d → ℝ := fun i => ((i.val : ℝ) + 1) / (d + 1)^2
  have hp (i : Fin d) : 0 < v i := by unfold v; positivity
  have hm (i : Fin d) : v i ≤ 1 / (d + 1 : ℝ) := by
    have h : (i.val : ℝ) < d := by exact_mod_cast i.isLt
    unfold v
    field_simp
    linarith
  have hs : (∑ i, v i) < 1 := by
    calc
      _ ≤ ∑ _ : Fin d, 1 / (d + 1 : ℝ) := sum_le_sum fun i _ => hm i
      _ < 1 := by simp; field_simp; linarith
  have hin : Function.Injective v := by
    intro i j h
    unfold v at h
    have : (0 : ℝ) < d + 1 := by positivity
    field_simp at h
    exact Fin.ext (by exact_mod_cast add_right_cancel h)
  exact ⟨v, ⟨fun i => (hp i).le, fun i => le_trans
    (single_le_sum (f := v) (fun j _ => (hp j).le) (mem_univ i)) hs.le⟩,
    objective_pos hp hs (square_injective hp hin)⟩

theorem interior_maximum (d : ℕ) :
    ∃ v : Fin d → ℝ, (∀ i, 0 < v i) ∧ (∑ i, v i) < 1 ∧
      Function.Injective (fun i => v i ^ 2) ∧
      IsMaxOn objective (Set.Icc 0 1) v := by
  obtain ⟨p, hp, hp'⟩ := seed d
  have hc : Continuous (objective (d := d)) := by
    unfold objective row
    fun_prop
  obtain ⟨v, hv, hm⟩ := isCompact_Icc.exists_isMaxOn ⟨_, hp⟩ hc.continuousOn
  have h := hp'.trans_le (hm hp)
  have nv (i : Fin d) : 0 ≤ v i := hv.1 i
  have ns : 0 ≤ ∏ i, row v i :=
    prod_nonneg fun i _ => prod_nonneg fun j _ => abs_nonneg _
  have hs : (∑ i, v i) < 1 := by
    by_contra! hh
    exact h.not_ge (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr hh) (pow_nonneg (prod_nonneg fun i _ => nv i) _)) ns)
  have H := mul_ne_zero_iff.mp h.ne'
  refine ⟨v, fun i => lt_of_le_of_ne (nv i) ?_, hs, ?_, hm⟩
  · intro hi
    apply (mul_ne_zero_iff.mp H.1).2
    rw [prod_eq_zero (mem_univ i) hi.symm, zero_pow (by decide : (3 : ℕ) ≠ 0)]
  · intro i j he
    by_contra hn
    have H' := prod_ne_zero_iff.mp H.2 i (mem_univ _)
    exact prod_ne_zero_iff.mp H' j (mem_erase.mpr ⟨Ne.symm hn, mem_univ _⟩)
      (abs_eq_zero.mpr (sub_eq_zero.mpr he))

end
end DivisorWeights
end
