module

public import Mathlib.Algebra.Group.ForwardDiff
public import Mathlib.Algebra.Polynomial.Degree.IsMonicOfDegree
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.NumberTheory.ArithmeticFunction.Liouville
public import Mathlib.RingTheory.Polynomial.Pochhammer
public import Mathlib.RingTheory.PowerSeries.Exp
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Topology.Algebra.Polynomial
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Critical divisor weights, sharp moving probes and optimal real smoothings

The definitions are repeated in the independent statement file. This module
keeps the import order and compiler-generated proof names consistent.
-/

open Finset Real Filter Polynomial Lagrange ArithmeticFunction
open Function (update)
open PowerSeries (rescale constantCoeff)
open Matrix (diagonal vandermonde)
open scoped Classical Topology Matrix
noncomputable section
namespace DivisorWeights
@[expose] public section
variable {d : ℕ}

/-- The clipped support of Theorem 1.1. -/
def polygon (θ x y : ℝ) : Prop :=
  θ ≤ x ∧ x ≤ 1 ∧ θ ≤ y ∧ y ≤ 1 ∧ 7*x + 6*y ≥ 7 ∧ 6*x + 7*y ≥ 7

/-- Closed formula covering every level between one half and one. -/
def rate (θ t u : ℝ) : ℝ :=
  if 7/13 ≤ θ then (t+u)*θ else
    min ((t+u)*(7/13)) (min t u * (7-7*θ)/6 + max t u * θ)

/-- Complex primitive on the actual primes dividing m. -/
def H (m : ℕ) (s : ℂ) :=
  ∏ p ∈ m.primeFactors, (1 - Complex.exp (-s * log p))

/-- The imaginary trace suffices. Even tests on a discrete unbounded sequence work. -/
def slow (f : ℂ → ℂ) : Prop :=
  Tendsto (fun n : ℕ => f (Complex.I*n) / (Complex.I*n)^2) atTop (𝓝 0)

/-- The two primitive channels after applying the Liouville involution. -/
def channel (i : Bool) (z : ℂ) := if i then -z * Complex.exp (-z) else z

/-- Their derivatives. -/
def profile (i : Bool) (z : ℂ) := if i then (z-1) * Complex.exp (-z) else 1

/-- The corner primitive obtained from a single scalar. -/
def primitive (κ z w : ℂ) := z*w + Complex.exp (-z-w) * (κ*z*w)

/-- The simultaneous two-coordinate sign rule. -/
def signedPrimitive (J : ℂ → ℂ → ℂ) (i j : Bool) (z w : ℂ) :=
  (if i then Complex.exp (-z) else 1) * (if j then Complex.exp (-w) else 1) *
    J (if i then -z else z) (if j then -w else w)

/-- Exact loss in the weighted forward-difference lower bound. -/
def probeCost (n r : ℕ) : ℝ :=
  ∑ i ∈ range (n+1), (n.choose i : ℝ) / ((i:ℝ)+1)^r

/-- The exponential with argument zT. -/
def seriesExp (z : ℝ) : PowerSeries ℝ := PowerSeries.mk fun k => z^k / k.factorial

/-- The normalized tail (exp(zT)−1)/(zT), including its removable value. -/
def seriesTail (z : ℝ) : PowerSeries ℝ := PowerSeries.mk fun k => z^k / (k+1).factorial

/-- W_{T/L} on a finite prime set. The exponent and the logarithm are the
ones appearing in the derivative of the Euler product. -/
def smooth (L : ℝ) (s : Finset ℕ) : PowerSeries ℝ :=
  ∑ p ∈ s, PowerSeries.C (log p) * seriesExp (-(log p / L)) *
    ∏ q ∈ s.erase p, (1 - seriesExp (-(log q / L)))

/-- The normalized series after taking out the order, sign and scale. -/
def body (L : ℝ) (s : Finset ℕ) : PowerSeries ℝ :=
  PowerSeries.C (∏ q ∈ s, log q) *
    ∑ p ∈ s, seriesExp (log p / L) * ∏ q ∈ s.erase p, seriesTail (log q / L)

/-- Strict positivity of every Taylor coefficient. -/
def positiveSeries (f : PowerSeries ℝ) : Prop := ∀ k, 0 < PowerSeries.coeff k f

/-- The finite arithmetic hypotheses needed on the four reduced arguments. -/
def reduced (a b c d : ℕ) : Prop :=
  1 < a ∧ 1 < b ∧ 1 < c ∧ 1 < d ∧
  a.Coprime 6 ∧ b.Coprime 6 ∧ c.Coprime 6 ∧ d.Coprime 6 ∧
  a.Coprime b ∧ a.Coprime c ∧ a.Coprime d ∧ b.Coprime c ∧ b.Coprime d ∧ c.Coprime d

/-- Actual four-form Liouville product. -/
def signFour (n : ℕ) : ℤ :=
  liouville n * liouville (n+1) * liouville (3*n+1) * liouville (3*n+2)

/-- Number of distinct prime factors. -/
def omegaCount (n : ℕ) := n.primeFactors.card

/-- The product of logarithms in the leading coefficient. -/
def contentLog (n : ℕ) := ∏ p ∈ n.primeFactors, log p

/-- A factored series with the scale of the logarithmic smoothing removed. -/
def factored (L : ℝ) (n : ℕ) (f g : PowerSeries ℝ) : Prop :=
  rescale (-1) f = PowerSeries.C ((-1/L)^n) * g * PowerSeries.X^n

/-- The W series at the scaled positive parameter. -/
def W (L : ℝ) (m : ℕ) := smooth L m.primeFactors

/-- Its normalized positive core. -/
def core (L : ℝ) (m : ℕ) := body L m.primeFactors

/-- Total number of distinct primes in the four reduced arguments, counted by site. -/
def total (a b c d : ℕ) := omegaCount a + omegaCount b + omegaCount c + omegaCount d

/-- The grouped two-site product without the exterior sign or L⁵. -/
def paired (L : ℝ) (a b c d : ℕ) := W L (18*a*b) * W L (4*c*d)

/-- The direct four-site product without the exterior sign. -/
def direct (L : ℝ) (a b c d : ℕ) := W L a * W L b * W L c * W L d

/-- Progression indices for the dyad X<n≤2X, allowing real X. -/
def window (X : ℝ) : Finset ℕ :=
  (range (⌊2*X⌋₊+1)).filter (fun m => X < 24*(m:ℝ)+1 ∧ 24*(m:ℝ)+1 ≤ 2*X)

/-- Formal Taylor series of the grouped observable. -/
def groupedDyad (X : ℝ) : PowerSeries ℝ :=
  PowerSeries.C ((log X)^5 / X) * ∑ m ∈ window X, PowerSeries.C (signFour (24*m+1) : ℝ) *
    (W (log X) (9*(24*m+1)*(24*m+1+1)) * W (log X) (9*(24*m+1)*(24*m+1+1)+2))

/-- Formal Taylor series of the four-weight observable. -/
def directDyad (X : ℝ) : PowerSeries ℝ :=
  PowerSeries.C (1 / X) * ∑ m ∈ window X, PowerSeries.C (signFour (24*m+1) : ℝ) *
    direct (log X) (24*m+1) (12*m+1) (18*m+1) (72*m+5)

/-- Product of the four forms in the progression variable. -/
def forms (m : ℕ) := (24*m+1)*(12*m+1)*(18*m+1)*(72*m+5)

/-- Use true for the grouped product and false for the direct product. -/
def score (group : Bool) (L : ℝ) (k m : ℕ) : ℝ :=
  if group then
    L^5 * ((-1:ℝ)^k * (-(liouville (forms m) : ℝ) *
      PowerSeries.coeff k (paired L (24*m+1) (12*m+1) (18*m+1) (72*m+5))))
  else
    (-1:ℝ)^(k+1) * (-(liouville (forms m) : ℝ) *
      PowerSeries.coeff k (direct L (24*m+1) (12*m+1) (18*m+1) (72*m+5)))

/-- The signed Taylor coefficient in Theorem 7.1. -/
def signedCoeff (group : Bool) (X : ℝ) (k : ℕ) : ℝ :=
  if group then (-1:ℝ)^k * PowerSeries.coeff k (groupedDyad X)
  else (-1:ℝ)^(k+1) * PowerSeries.coeff k (directDyad X)

/-- The explicit mark margin. -/
def margin (group : Bool) (η : ℝ) (k : ℕ) : ℝ :=
  if group then η^(k-1)/k.factorial * (log 2^2 * log 3) else η^(k+4)/k.factorial

/-- The count required from the almost-prime sieve. -/
def roughTuples (X η : ℝ) (n : ℕ) :=
  (window X).filter fun m => Squarefree (forms m) ∧ omegaCount (forms m) ≤ n ∧
    ∀ p ∈ (forms m).primeFactors, η * log X ≤ log p

/-- The signed bad contribution before dividing by X.
Only its negative part needs to be controlled. -/
def badSum (group : Bool) (X : ℝ) (k : ℕ) :=
  ∑ m ∈ (window X).filter (fun m => ¬Squarefree (forms m)), score group (log X) k m

/-- The contribution of the value and the derivative at one node. -/
def piece (v : Fin d → ℝ) (P : ℝ[X]) (i : Fin d) : ℝ[X] :=
  let L := Lagrange.basis univ v i
  L ^ 2 * (C (P.eval (v i)) + (X - C (v i)) *
    C (eval (v i) (derivative P) - 2 * eval (v i) (derivative L) * P.eval (v i)))

/-- A derivative rule at arbitrary nodes v with parameters x and damped weights a. -/
def rule (v x a : Fin d → ℝ) (P : ℝ[X]) : ℝ :=
  ∑ i, a i * ((x i - 1) * P.eval (v i) - 2 * v i * eval (v i) (derivative P))

/-- Odd derivative of index 2k+1, with the common factor 4^k removed. -/
def jet (x a : Fin d → ℝ) (k : ℕ) : ℝ :=
  ∑ i, a i * (x i ^ 2) ^ k * (x i - 1 - 2 * k)

/-- Equations for the smoothing parameters. The actual sample positions are 2x. -/
def stationary (x : Fin d → ℝ) : Prop :=
  ∀ i, x i - 3 = 4 * x i^2 *
    eval (x i ^ 2) (derivative (Lagrange.basis univ (fun j => x j ^ 2) i))

/-- Damped weights normalised to give first jet one. -/
def weights (x : Fin d → ℝ) (i : Fin d) : ℝ :=
  eval 0 (Lagrange.basis univ (fun j => x j ^ 2) i) ^ 2 / 2

/-- One row of the ordered product of distances between squared points. -/
def row (v : Fin d → ℝ) (i : Fin d) : ℝ :=
  ∏ j ∈ univ.erase i, |v i ^ 2 - v j ^ 2|

/-- Slack times the cubic factors and the squared Vandermonde. -/
def objective (v : Fin d → ℝ) : ℝ :=
  (1 - ∑ i, v i) * (∏ i, v i)^3 * ∏ i, row v i

/-- The corrected test in Appendix A, with actual positions 2x and undamped weights a. -/
def test (x a : Fin d → ℝ) (y : ℝ) : ℝ :=
  ∑ i, a i * (-y * exp (-2 * x i * y) + (1 - x i) * exp (-x i) * y)

/-- This is the derivative of order n+1 of a single summand before weighting. -/
def slope (x : ℝ) (n : ℕ) (y : ℝ) : ℝ :=
  (-2*x)^n * (2*x*y - n - 1) * exp (-2*x*y) +
    if n = 0 then (1-x) * exp (-x) else 0

/-- Coefficient of the scalar to be recovered, in the paper's normalization. -/
def beta (x a : Fin d → ℝ) : ℝ := ∑ i, a i * ((1-x i) * exp (-x i))

/-- Absolute contribution to the recovered scalar. The denominator is the coefficient
of that scalar, which applications require to be nonzero. -/
def loss (a : Fin d → ℝ) (b : ℝ) (e : Fin d → ℝ) : ℝ :=
  |(∑ i, a i * e i) / b|

/-- Power moments of the damped coefficients, which here are vᵢ / xᵢ². -/
def moment (x a : Fin d → ℝ) (k : ℕ) : ℝ := ∑ i, a i * x i ^ k

/-- Exactness on degrees 0 to 2d−1 for x² exp(−x) dx, expressed entirely
by finite equations after the two powers have been divided out. -/
def gaussian (x a : Fin d → ℝ) : Prop :=
  ∀ k, 2 ≤ k → k ≤ 2*d+1 → moment x a k = k.factorial

/-- The gap in a moment, with the integral first. -/
def gap (x a : Fin d → ℝ) (k : ℕ) : ℝ := k.factorial - moment x a k

/-- Send the kth monomial to the kth rising factorial. -/
def rise (x : Fin d → ℝ) : ℝ[X] :=
  ∑ j ∈ range (d+1), C ((nodal univ x).coeff j) * ascPochhammer ℝ j

/-- Exponential lifting converts the damped coefficients to physical weights. -/
def liftWeights (x a : Fin d → ℝ) (i : Fin d) : ℝ := a i * exp (x i)

/-- Odd jets of the target coordinate (row none) and of each unrestricted test,
with column factors, factorials and exponential damping removed. -/
def response (x : Fin d → ℝ) : Matrix (Option (Fin d)) (Fin (2*d+1)) ℝ :=
  Matrix.of fun u k => match u with
    | none => if k.val = 0 then 1 else 0
    | some i => (x i ^ 2)^k.val * (x i - 1 - 2*k.val)

/-- Relative growth of each odd jet after multiplying by n^(4d+1). -/
def growth (c : Fin (2*d+1) → ℝ) (n : ℕ) : Matrix (Fin (2*d+1)) (Fin (2*d+1)) ℝ :=
  diagonal fun k => c k * (n : ℝ) ^ (4*d - 2*k.val)

/-- The stationary equations in fixed point form. -/
def rhsNode (x : Fin d → ℝ) (i : Fin d) :=
  3 + 4 * ∑ j ∈ univ.erase i, x i ^ 2 / (x i ^ 2 - x j ^ 2)

end
end DivisorWeights
end
