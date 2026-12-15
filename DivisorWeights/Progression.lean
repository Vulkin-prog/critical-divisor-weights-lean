module

public import DivisorWeights.BasisData
public import DivisorWeights.EulerSeries

/-! # Coprimality of the four forms and their relation to the grouped sites -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace DivisorWeights
public section

open ArithmeticFunction
variable {a b c d m n : ℕ}

theorem coprime_gap {k l : ℕ} (h : m.Coprime 6) (he : k*m-l*n = 1 ∨ k*m-l*n = 2) : m.Coprime n := by
  have hd : k*m-l*n ∣ 6 := by rcases he with H | H <;> rw [H] <;> decide
  have hg := Nat.gcd_dvd_left m n
  have hh := Nat.gcd_dvd_right m n
  exact (h.of_dvd_left hg).eq_one_of_dvd ((Nat.dvd_sub (hg.trans (Nat.dvd_mul_left _ k))
    (hh.trans (Nat.dvd_mul_left _ l))).trans hd)

/-- Five pairwise determinants reduce to a unit gap and one to a gap of two. -/
theorem progression (m : ℕ) (hm : 0 < m) :
    reduced (24*m+1) (12*m+1) (18*m+1) (72*m+5) := by
  have H (k r : ℕ) (hr : r.Coprime 6) : (6*k*m+r).Coprime 6 := by
    rw [show 6*k*m+r = r+k*m*6 by ring, Nat.coprime_add_mul_right_left]
    exact hr
  have ha := H 4 1 (by decide)
  have hb := H 2 1 (by decide)
  have hc := H 3 1 (by decide)
  have hd := H 12 5 (by decide)
  refine ⟨by omega, by omega, by omega, by omega, ha,hb,hc,hd,?_,?_,?_,?_,?_,?_⟩
  · exact (coprime_gap (k := 2) (l := 1) hb (by omega)).symm
  · exact (coprime_gap (k := 4) (l := 3) hc (by omega)).symm
  · exact (coprime_gap (k := 1) (l := 3) hd (by omega)).symm
  · exact coprime_gap (k := 3) (l := 2) hb (by omega)
  · exact coprime_gap (k := 6) (l := 1) hb (by omega)
  · exact (coprime_gap (k := 1) (l := 4) hd (by omega)).symm

theorem grouped_identities (m : ℕ) :
    let n := 24*m+1
    let M := 9*n*(n+1)
    M = 18*(24*m+1)*(12*m+1) ∧ M+2 = 4*(18*m+1)*(72*m+5) ∧
    M+2 = (3*n+1)*(3*n+2) := by
  dsimp
  constructor
  · ring
  constructor <;> ring

theorem sign_progression (m : ℕ) :
    signFour (24*m+1) = -liouville ((24*m+1)*(12*m+1)*(18*m+1)*(72*m+5)) := by
  have h₂ : liouville 2 = -1 := by
    rw [liouville_apply (by decide), cardFactors_apply_prime Nat.prime_two, pow_one]
  rw [signFour, show 24*m+1+1 = 2*(12*m+1) by ring,
    show 3*(24*m+1)+1 = 2*2*(18*m+1) by ring, show 3*(24*m+1)+2 = 72*m+5 by ring]
  simp only [liouville_apply_mul, h₂]
  ring

end
end DivisorWeights
end
