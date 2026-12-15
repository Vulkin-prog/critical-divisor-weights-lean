module

public import DivisorWeights

/-! # Proofs of the advertised statements -/

open Finset Real Filter Polynomial Lagrange ArithmeticFunction
open Function (update)
open PowerSeries (rescale constantCoeff)
open Matrix (diagonal vandermonde)
open scoped Classical Topology Matrix
noncomputable section
namespace DivisorWeights
@[expose] public section
variable {d : ℕ}

/-- Equivalence of the ordered and unordered descriptions of the polygon. -/
theorem Results.polygon_iff  (θ x y : ℝ) :
    polygon θ x y ↔ θ ≤ x ∧ x ≤ 1 ∧ θ ≤ y ∧ y ≤ 1 ∧ 7*min x y + 6*max x y ≥ 7 :=
  DivisorWeights.polygon_iff θ x y

/-- Two distinct supporting half-planes even after simultaneous reflection. -/
theorem Results.separated  {θ x y : ℝ} (h : polygon θ x y) :
    14/13 ≤ x+y ∧ (1-x)+(1-y) ≤ 12/13 ∧ ¬polygon θ (1-x) (1-y) :=
  DivisorWeights.separated h

/-- The directional objective dominates the stated value. -/
theorem Results.rate_bound  {θ x y t u : ℝ} (h : polygon θ x y) (ht : 0 ≤ t) (hu : 0 ≤ u) :
    rate θ t u ≤ t*x + u*y :=
  DivisorWeights.rate_bound h ht hu

/-- An explicit vertex attains the piecewise rate. -/
theorem Results.rate_attained  {θ : ℝ} (t u : ℝ) (hθ : 1/2 ≤ θ) (hh : θ ≤ 1) :
    ∃ x y, polygon θ x y ∧ t*x+u*y = rate θ t u :=
  DivisorWeights.rate_attained t u hθ hh

/-- The exact directional minimum, including the full conditional interval of levels. -/
theorem Results.directional  {θ t u : ℝ} (hθ : 1/2 ≤ θ) (hh : θ ≤ 1) (ht : 0 ≤ t) (hu : 0 ≤ u) :
    IsLeast {r : ℝ | ∃ x y, polygon θ x y ∧ t*x+u*y = r} (rate θ t u) :=
  DivisorWeights.directional hθ hh ht hu

/-- This specializes to the published formula without a distribution conjecture. -/
theorem Results.unconditional_rate  (t u : ℝ) :
    rate (1/2) t u = min (7*(min t u + max t u)/13) (max t u/2 + 7*min t u/12) :=
  DivisorWeights.unconditional_rate t u

/-- Exact radical form for all m. The sign is the parity of distinct factors. -/
theorem Results.radical_reflection  (m : ℕ) (s : ℂ) :
    (-1:ℂ)^omegaCount m * H m s =
      Complex.exp (-s * (∑ p ∈ m.primeFactors, (log p : ℂ))) * H m (-s) :=
  DivisorWeights.radical_reflection m s

/-- The Euler identity of Lemma 4.1 on each squarefree argument. -/
theorem Results.sign_reflection  {m : ℕ} (hm : Squarefree m) (s : ℂ) :
    (liouville m : ℂ) * H m s = Complex.exp (-s * log m) * H m (-s) :=
  DivisorWeights.sign_reflection hm s

/-- On a discrete imaginary trace, subquadratic polynomial growth and a zero at the origin force linearity. -/
theorem Results.trace_affine  (P : ℂ[X]) (h₀ : P.eval 0 = 0) (h : slow (fun z => P.eval z)) (z : ℂ) :
    P.eval z = z * P.eval 1 :=
  DivisorWeights.trace_affine P h₀ h z

/-- Polynomial slices, a zero on each axis and strictly subquadratic growth
at the imaginary lattice points force a single coefficient. -/
theorem Results.collapse  (F : ℂ → ℂ → ℂ)
    (hp : ∀ w, ∃ P : ℂ[X], ∀ z, F z w = P.eval z)
    (hq : ∀ z, ∃ Q : ℂ[X], ∀ w, F z w = Q.eval w)
    (h₀ : ∀ z, F z 0 = 0) (h₁ : ∀ w, F 0 w = 0)
    (hx : ∀ n : ℕ, slow (fun z => F z (Complex.I*n)))
    (hy : ∀ n : ℕ, slow (F (Complex.I*n))) :
    ∀ z w, F z w = F 1 1 * z * w :=
  DivisorWeights.collapse F hp hq h₀ h₁ hx hy

/-- Derivative of the one-coordinate reflected channel. -/
theorem Results.channel_derivative  (i : Bool) (z : ℂ) : HasDerivAt (channel i) (profile i z) z :=
  DivisorWeights.channel_derivative i z

/-- The reflected primitive has two separated terms. -/
theorem Results.split_primitive  (κ : ℂ) (i j : Bool) (z w : ℂ) :
    signedPrimitive (primitive κ) i j z w =
      channel i z * channel j w + κ * channel (!i) z * channel (!j) w :=
  DivisorWeights.split_primitive κ i j z w

/-- Actual mixed derivatives, simultaneously for all four sign pairs. -/
theorem Results.four_profiles  (κ : ℂ) (i j : Bool) (z w : ℂ) :
    deriv (fun v => deriv (fun u => signedPrimitive (primitive κ) i j u v) z) w =
      profile i z * profile j w + κ * profile (!i) z * profile (!j) w :=
  DivisorWeights.four_profiles κ i j z w

/-- A direct version taking precisely the extracted polynomial hypotheses. -/
theorem Results.corner_formula  (F : ℂ → ℂ → ℂ)
    (hp : ∀ w, ∃ P : Polynomial ℂ, ∀ z, F z w = P.eval z)
    (hq : ∀ z, ∃ Q : Polynomial ℂ, ∀ w, F z w = Q.eval w)
    (h₀ : ∀ z, F z 0 = 0) (h₁ : ∀ w, F 0 w = 0)
    (hx : ∀ n : ℕ, slow (fun z => F z (Complex.I*n)))
    (hy : ∀ n : ℕ, slow (F (Complex.I*n))) (i j : Bool) (z w : ℂ) :
    let J := fun u v => u*v + Complex.exp (-u-v) * F u v
    deriv (fun v => deriv (fun u => signedPrimitive J i j u v) z) w =
      profile i z * profile j w + F 1 1 * profile (!i) z * profile (!j) w :=
  DivisorWeights.corner_formula F hp hq h₀ h₁ hx hy i j z w

/-- Five pairwise determinants reduce to a unit gap and one to a gap of two. -/
theorem Results.progression  (m : ℕ) (hm : 0 < m) :
    reduced (24*m+1) (12*m+1) (18*m+1) (72*m+5) :=
  DivisorWeights.progression m hm

/-- Both grouped sites have the required integer factorizations. -/
theorem Results.grouped_identities  (m : ℕ) :
    let n := 24*m+1
    let M := 9*n*(n+1)
    M = 18*(24*m+1)*(12*m+1) ∧ M+2 = 4*(18*m+1)*(72*m+5) ∧
    M+2 = (3*n+1)*(3*n+2) :=
  DivisorWeights.grouped_identities m

/-- Exact sign of the four forms with all prime multiplicities. -/
theorem Results.sign_progression  (m : ℕ) :
    signFour (24*m+1) = -liouville ((24*m+1)*(12*m+1)*(18*m+1)*(72*m+5)) :=
  DivisorWeights.sign_progression m

/-- Distinct-prime counts and products of logarithms at both sites. -/
theorem Results.grouped_counts {a b c : ℕ} (h : reduced a b c d) :
    omegaCount (18*a*b) = 2+omegaCount a+omegaCount b ∧
    omegaCount (4*c*d) = 1+omegaCount c+omegaCount d ∧
    contentLog (18*a*b) = log 2*log 3*contentLog a*contentLog b ∧
    contentLog (4*c*d) = log 2*contentLog c*contentLog d :=
  DivisorWeights.grouped_counts h

/-- Agreement with the parity of the total count under squarefreeness. -/
theorem Results.four_sign {a b c : ℕ} (h : reduced a b c d) (hs : Squarefree (a*b*c*d)) :
    (liouville (a*b*c*d) : ℝ) = (-1 : ℝ) ^
      (omegaCount a + omegaCount b + omegaCount c + omegaCount d) :=
  DivisorWeights.four_sign h hs

/-- Removing the first power of the Taylor parameter from the exponential tail. -/
theorem Results.tail_identity  (z : ℝ) :
    seriesExp z - 1 = PowerSeries.C z * seriesTail z * PowerSeries.X :=
  DivisorWeights.tail_identity z

/-- Exact sign change to the negative parameter, before any truncation. -/
theorem Results.smooth_reflect  (L : ℝ) (s : Finset ℕ) :
    rescale (-1) (smooth L s) =
    ∑ p ∈ s, PowerSeries.C (log p) * seriesExp (log p / L) *
      ∏ q ∈ s.erase p, (1 - seriesExp (log q / L)) :=
  DivisorWeights.smooth_reflect L s

/-- Removing one factor for the logarithmic derivative lowers the exact order by one. -/
theorem Results.smooth_factorization  (L : ℝ) (s : Finset ℕ) :
    rescale (-1) (smooth L s) =
      PowerSeries.C ((-1/L)^(s.card-1)) * body L s * PowerSeries.X^(s.card-1) :=
  DivisorWeights.smooth_factorization L s

/-- Strict positivity in every degree after removing the order and orientation. -/
theorem Results.body_positive  {L : ℝ} {s : Finset ℕ} (hL : 0 < L) (hs : ∀ p ∈ s, 1 < p) (hne : s.Nonempty) :
    positiveSeries (body L s) :=
  DivisorWeights.body_positive hL hs hne

/-- Leading coefficient of the normalized series. -/
theorem Results.body_first  (s : Finset ℕ) (L : ℝ) :
    constantCoeff (body L s) = s.card * ∏ q ∈ s, log q :=
  DivisorWeights.body_first s L

/-- Factoring out the exact power in the original W series. -/
theorem Results.W_form  (L : ℝ) (m : ℕ) :
    factored L (omegaCount m - 1) (W L m) (core L m) :=
  DivisorWeights.W_form L m

/-- Coefficient extraction for factored series. -/
theorem Results.factored_coeff {m : ℕ} {L : ℝ} {f g : PowerSeries ℝ} (h : factored L m f g) (k : ℕ) :
    (-1:ℝ)^k * PowerSeries.coeff k f = if m ≤ k then (-1/L)^m * PowerSeries.coeff (k-m) g else 0 :=
  DivisorWeights.factored_coeff h k

/-- Exact leading coefficient including the scale. -/
theorem Results.leading {m : ℕ} {L : ℝ} {f g : PowerSeries ℝ} (h : factored L m f g) :
    PowerSeries.coeff m f = constantCoeff g / L^m :=
  DivisorWeights.leading h

/-- Grouped order for every reduced tuple. -/
theorem Results.grouped_form {a b c : ℕ} (h : reduced a b c d) (L : ℝ) :
    factored L (total a b c d + 1) (paired L a b c d)
      (core L (18*a*b)*core L (4*c*d)) :=
  DivisorWeights.grouped_form h L

/-- Four-site order for every reduced tuple. -/
theorem Results.direct_form {a b c : ℕ} (h : reduced a b c d) (L : ℝ) :
    factored L (total a b c d - 4) (direct L a b c d)
      (core L a * core L b * core L c * core L d) :=
  DivisorWeights.direct_form h L

/-- The grouped product has no term below degree five. -/
theorem Results.initial_zeros {a b c k : ℕ} (h : reduced a b c d) (L : ℝ) (hk : k < 5) :
    PowerSeries.coeff k (paired L a b c d) = 0 :=
  DivisorWeights.initial_zeros h L hk

/-- The fifth coefficient is forced by the direct constant term, even for
non-squarefree inputs. The proof includes the first power of L that can survive. -/
theorem Results.fifth {a b c : ℕ} {L : ℝ} (h : reduced a b c d) (hL : 0 < L) :
    L^5 * PowerSeries.coeff 5 (paired L a b c d) =
      12 * (log 2)^2 * log 3 * PowerSeries.coeff 0 (direct L a b c d) :=
  DivisorWeights.fifth h hL

/-- The index set represents precisely the desired real dyad. -/
theorem Results.window_iff {m : ℕ} {X : ℝ} : m ∈ window X ↔ X < 24*(m:ℝ)+1 ∧ 24*(m:ℝ)+1 ≤ 2*X :=
  DivisorWeights.window_iff

/-- Every dyad with X>1 has the five vanishing coefficients. -/
theorem Results.dyadic_initial {k : ℕ} {X : ℝ} (hX : 1 < X) (hk : k < 5) :
    PowerSeries.coeff k (groupedDyad X) = 0 :=
  DivisorWeights.dyadic_initial hX hk

/-- The exact coefficient identity for the full signed sums, valid for real X>1. -/
theorem Results.dyadic_fifth  {X : ℝ} (hX : 1 < X) :
    PowerSeries.coeff 5 (groupedDyad X) = 12 * (log 2)^2 * log 3 * PowerSeries.coeff 0 (directDyad X) :=
  DivisorWeights.dyadic_fifth hX

/-- Strict orientation of each squarefree grouped contribution in every eligible degree. -/
theorem Results.grouped_orientation {a b c k : ℕ} {L : ℝ} (h : reduced a b c d) (hL : 0 < L)
    (hs : Squarefree (a*b*c*d)) (hk : total a b c d + 1 ≤ k) :
    0 < (-1:ℝ)^k * (-(liouville (a*b*c*d) : ℝ) * PowerSeries.coeff k (paired L a b c d)) :=
  DivisorWeights.grouped_orientation h hL hs hk

/-- Strict orientation of the four-site term, with the additional sign. -/
theorem Results.direct_orientation {a b c k : ℕ} {L : ℝ} (h : reduced a b c d) (hL : 0 < L)
    (hs : Squarefree (a*b*c*d)) (hk : total a b c d - 4 ≤ k) :
    0 < (-1:ℝ)^(k+1) * (-(liouville (a*b*c*d) : ℝ) * PowerSeries.coeff k (direct L a b c d)) :=
  DivisorWeights.direct_orientation h hL hs hk

/-- The pointwise content of both sign statements from the eleven-factor input. -/
theorem Results.eleven {a b c : ℕ} {L : ℝ} (h : reduced a b c d) (hL : 0 < L)
    (hs : Squarefree (a*b*c*d)) (hr : omegaCount (a*b*c*d) ≤ 11) :
    (∀ j ≥ 12, 0 < (-1:ℝ)^j * (-(liouville (a*b*c*d) : ℝ) * PowerSeries.coeff j (paired L a b c d))) ∧
    (∀ j ≥ 7, 0 < (-1:ℝ)^(j+1) * (-(liouville (a*b*c*d) : ℝ) * PowerSeries.coeff j (direct L a b c d))) :=
  DivisorWeights.eleven h hL hs hr

/-- All excess degree may be assigned to one designated large prime. -/
theorem Results.marked_prime {m p : ℕ} {L : ℝ} {η : ℝ} (hL : 0 < L) (hp : p ∈ m.primeFactors) (he : 0 < η)
    (hr : η * L ≤ log p) (k : ℕ) :
    η^k / (k.factorial : ℝ) * contentLog m ≤ PowerSeries.coeff k (core L m) :=
  DivisorWeights.marked_prime hL hp he hr k

/-- A concrete positive bound for each direct contribution in every eligible degree. -/
theorem Results.direct_margin {a b c k : ℕ} {L : ℝ} {η : ℝ} (h : reduced a b c d) (hL : 0 < L) (he : 0 < η)
    (hs : Squarefree (a*b*c*d))
    (hr : ∀ p ∈ (a*b*c*d).primeFactors, η*L ≤ log p) (hk : total a b c d - 4 ≤ k) :
    η^(k+4)/(k.factorial:ℝ) * L^4 ≤
    (-1:ℝ)^(k+1) * (-(liouville (a*b*c*d) : ℝ) * PowerSeries.coeff k (direct L a b c d)) :=
  DivisorWeights.direct_margin h hL he hs hr hk

/-- Grouping has the same L⁴ scale with three fixed logarithmic factors. -/
theorem Results.grouped_margin {a b c k : ℕ} {L : ℝ} {η : ℝ} (h : reduced a b c d) (hL : 0 < L) (he : 0 < η)
    (hs : Squarefree (a*b*c*d))
    (hr : ∀ p ∈ (a*b*c*d).primeFactors, η*L ≤ log p) (hk : total a b c d + 1 ≤ k) :
    η^(k-1)/(k.factorial:ℝ) * L^4 * (log 2^2 * log 3) ≤
    L^5 * ((-1:ℝ)^k * (-(liouville (a*b*c*d) : ℝ) * PowerSeries.coeff k (paired L a b c d))) :=
  DivisorWeights.grouped_margin h hL he hs hr hk

/-- The score average is the actual signed Taylor coefficient. -/
theorem Results.exact_average  (group : Bool) (X : ℝ) (k : ℕ) :
    signedCoeff group X k = (∑ m ∈ window X, score group (log X) k m) / X :=
  DivisorWeights.exact_average group X k

/-- Every squarefree tuple has the right weak orientation in every degree. -/
theorem Results.all_degrees {m : ℕ} {L : ℝ} (group : Bool) (hm : 0 < m) (hs : Squarefree (forms m))
    (hL : 0 < L) (k : ℕ) : 0 ≤ score group L k m :=
  DivisorWeights.all_degrees group hm hs hL k

/-- The pointwise bound for any upper bound on the total count. -/
theorem Results.constellation {m n k : ℕ} {L : ℝ} (group : Bool) (hm : 0 < m) (hs : Squarefree (forms m))
    (hL : 0 < L) {η : ℝ} (he : 0 < η)
    (hr : ∀ p ∈ (forms m).primeFactors, η*L ≤ log p) (hn : omegaCount (forms m) ≤ n)
    (hk : (if group then n+1 else n-4) ≤ k) :
    margin group η k * L^4 ≤ score group L k m :=
  DivisorWeights.constellation group hm hs hL he hr hn hk

/-- The full arithmetic lower bound in terms of just a rough count and the
signed squareful remainder. -/
theorem Results.sieve_bound {n k : ℕ} {X η : ℝ} (group : Bool) (hX : 1 < X) (he : 0 < η)
    (hk : (if group then n+1 else n-4) ≤ k) :
    (margin group η k * ((roughTuples X η n).card * (log X)^4) +
       badSum group X k) / X ≤ signedCoeff group X k :=
  DivisorWeights.sieve_bound group hX he hk

/-- With n=11 the input reaches all fixed orders from 12 and 7 respectively.
Any future improvement to the almost-prime threshold transfers immediately. -/
theorem Results.sieve_transfer {n k : ℕ} {η δ : ℝ} (group : Bool) (he : 0 < η) (hδ : 0 < δ)
    (hk : (if group then n+1 else n-4) ≤ k)
    (hcount : ∀ᶠ X : ℝ in atTop, δ * X ≤ (roughTuples X η n).card * (log X)^4)
    (hbad : ∀ᶠ X : ℝ in atTop, -(δ * margin group η k / 2) * X ≤ badSum group X k) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ X : ℝ in atTop, c ≤ signedCoeff group X k :=
  DivisorWeights.sieve_transfer group he hδ hk hcount hbad

/-- For a lower bound on the nth derivative on the sampled interval, no
control of the (n+1)st derivative and no integral representation are needed. -/
theorem Results.shift_lower {n : ℕ} {h c z : ℝ} {f : ℝ → ℝ} (hh : 0 < h)
    (hf : ∀ k < n, Differentiable ℝ (iteratedDeriv k f))
    (hc : ∀ t ∈ Set.Icc z (z+n*h), c ≤ iteratedDeriv n f t) :
    c * h^n ≤ (fwdDiff h)^[n] f z :=
  DivisorWeights.shift_lower hh hf hc

/-- For U(t)=t^r f(t) and f^(n)≥c on the sampled interval, one of n+1
moving samples has magnitude at least c h^(n+r) / probeCost n r. -/
theorem Results.moving_probes {n : ℕ} {h c : ℝ} {f : ℝ → ℝ} (r : ℕ) (hh : 0 < h)
    (hf : ∀ k < n, Differentiable ℝ (iteratedDeriv k f))
    (hc : ∀ t ∈ Set.Icc h (h+n*h), c ≤ iteratedDeriv n f t) :
    ∃ i ∈ range (n+1), c*h^(n+r) / probeCost n r ≤
      |(((i:ℝ)+1)*h)^r * f (((i:ℝ)+1)*h)| :=
  DivisorWeights.moving_probes r hh hf hc

/-- In degree twelve the weighted cost is 1797245334827/1327656960000. The cost would be 128 if the
vanishing fifth power is bounded separately by the smallest grid value. -/
theorem Results.quartic_cost  : probeCost 7 5 = 1797245334827/1327656960000 :=
  DivisorWeights.quartic_cost

/-- A polynomial saturates the grid inequality for every finite difference order
and vanishing weight. Thus the loss cannot be improved from the derivative alone. -/
theorem Results.probe_sharp  (n r : ℕ) : ∃ P : ℝ[X], P.natDegree ≤ n ∧
    (∀ t, iteratedDeriv n (fun y => P.eval y) t = probeCost n r) ∧
    ∀ i ∈ range (n+1), |((i:ℝ)+1)^r * P.eval ((i:ℝ)+1)| = 1 :=
  DivisorWeights.probe_sharp n r

/-- A polynomial vanishing at distinct nodes contains their nodal factor. -/
theorem Results.divide_nodes {v : Fin d → ℝ}  {P : ℝ[X]} (hv : Function.Injective v) (s : Finset (Fin d))
    (h : ∀ j ∈ s, P.eval (v j) = 0) : nodal s v ∣ P :=
  DivisorWeights.divide_nodes hv s h

/-- With both value and first derivative zero, the square divides. -/
theorem Results.divide_twice {v : Fin d → ℝ}  {P : ℝ[X]} (hv : Function.Injective v)
    (h : ∀ i, P.eval (v i) = 0) (h' : ∀ i, eval (v i) (derivative P) = 0) :
    nodal univ v ^ 2 ∣ P :=
  DivisorWeights.divide_twice hv h h'

/-- First-order data at d distinct points determine a polynomial of degree below 2d. -/
theorem Results.hermite_unique {v : Fin d → ℝ}  {P : ℝ[X]} (hv : Function.Injective v) {Q : ℝ[X]}
    (hp : P.natDegree < 2*d) (hq : Q.natDegree < 2*d)
    (h : ∀ i, P.eval (v i) = Q.eval (v i))
    (h' : ∀ i, eval (v i) (derivative P) = eval (v i) (derivative Q)) : P = Q :=
  DivisorWeights.hermite_unique hv hp hq h h'

/-- Hermite interpolation with degree strictly below twice the number of nodes. -/
theorem Results.hermite {v : Fin d → ℝ}  {P : ℝ[X]} (hv : Function.Injective v) (hp : P.natDegree < 2*d) :
    P = ∑ i, piece v P i :=
  DivisorWeights.hermite hv hp

/-- Removing the squared nodal polynomial cancels the top coefficient. -/
theorem Results.remove_top  (hd : 0 < d) (v : Fin d → ℝ) :
    ((X : ℝ[X]) ^ (2*d) - nodal univ v ^ 2).natDegree < 2*d :=
  DivisorWeights.remove_top hd v

/-- Evaluation of the derivative rule on a monomial. -/
theorem Results.monomial_rule  (v x a : Fin d → ℝ) (k : ℕ) :
    rule v x a (X ^ k) = ∑ i, a i * v i ^ k * (x i - 1 - 2 * k) :=
  DivisorWeights.monomial_rule v x a k

/-- Both value and derivative vanish for the squared nodal polynomial. -/
theorem Results.rule_square  (v x a : Fin d → ℝ) :
    rule v x a (nodal univ v ^ 2) = 0 :=
  DivisorWeights.rule_square v x a

/-- Jet cancellation gives a polynomial identity through degree 2d minus one. -/
theorem Results.rule_exact {x a : Fin d → ℝ}  {P : ℝ[X]} (hz : ∀ k, 0 < k → k < 2*d → jet x a k = 0)
    (hp : P.natDegree < 2*d) :
    rule (fun i => x i ^ 2) x a P = P.eval 0 * jet x a 0 :=
  DivisorWeights.rule_exact hz hp

/-- Universal obstruction for all real weights, even with repeated nodes.
After cancelling indices 1 to 2d−1, the jet of index 2d is forced. -/
theorem Results.forced_jet {x a : Fin d → ℝ}  (hd : 0 < d) (hz : ∀ k, 0 < k → k < 2*d → jet x a k = 0) :
    jet x a (2*d) = -(∏ i, -(x i ^ 2)) ^ 2 * jet x a 0 :=
  DivisorWeights.forced_jet hd hz

/-- Strict positivity of the damped weights. -/
theorem Results.weights_pos {x : Fin d → ℝ}  (hv : Function.Injective (fun j => x j ^ 2))
    (hp : ∀ i, 0 < x i) (i : Fin d) : 0 < weights x i :=
  DivisorWeights.weights_pos hv hp i

/-- The Hermite identity collapses to the required derivative rule. -/
theorem Results.stationary_rule {x : Fin d → ℝ}  {P : ℝ[X]} (hv : Function.Injective (fun j => x j ^ 2))
    (hs : stationary x) (hp : P.natDegree < 2*d) :
    rule (fun i => x i ^ 2) x (weights x) P = P.eval 0 :=
  DivisorWeights.stationary_rule hv hs hp

/-- All cancellations and the first nonzero jet, in one formula. -/
theorem Results.stationary_jets {x : Fin d → ℝ}  (hd : 0 < d) (hv : Function.Injective (fun j => x j ^ 2))
    (hs : stationary x) :
    jet x (weights x) 0 = 1 ∧ (∀ k, 0 < k → k < 2*d → jet x (weights x) k = 0) ∧
    jet x (weights x) (2*d) = -(∏ i, -(x i ^ 2)) ^ 2 :=
  DivisorWeights.stationary_jets hd hv hs

/-- Exact variation of the distance product under a single replacement. -/
theorem Results.row_change  (v : Fin d → ℝ) (i : Fin d) (y : ℝ) (r : Fin d → ℝ)
    (hr : ∀ j, j ≠ i → |y^2 - v j^2| = |v i^2 - v j^2| * r j) :
    ∏ j, row (update v i y) j = (∏ j, row v j) * (∏ j ∈ univ.erase i, r j)^2 :=
  DivisorWeights.row_change v i y r hr

/-- The change factor is the square of a cardinal polynomial. -/
theorem Results.volume_change {v x : Fin d → ℝ}  {h : ℝ} (hx : ∀ j, v j = h*x j)
    (hv : Function.Injective (fun j => x j ^ 2)) (i : Fin d) (y : ℝ) :
    ∏ j, row (update v i (h*y)) j = (∏ j, row v j) *
      (eval (y^2) (Lagrange.basis univ (fun j => x j ^ 2) i))^2 :=
  DivisorWeights.volume_change hx hv i y

/-- The compact optimization admits a positive collision-free maximum with strict slack. -/
theorem Results.interior_maximum   (d : ℕ) :
    ∃ v : Fin d → ℝ, (∀ i, 0 < v i) ∧ (∑ i, v i) < 1 ∧
      Function.Injective (fun i => v i ^ 2) ∧
      IsMaxOn objective (Set.Icc 0 1) v :=
  DivisorWeights.interior_maximum d

/-- The scalar derivative at an interior maximum supplies one stationary equation. -/
theorem Results.critical_slice {P : ℝ[X]} {t : ℝ} (ht : 0 < t) (hP : P.eval (t^2) = 1)
    (hm : IsLocalMax (fun y : ℝ => (1+t-y)*y^3 * (eval (y^2) P)^2) t) :
    t - 3 = 4 * t^2 * eval (t^2) (derivative P) :=
  DivisorWeights.critical_slice ht hP hm

/-- The stationary equations admit a configuration of distinct positive points. -/
theorem Results.exists_stationary   (d : ℕ) :
    ∃ x : Fin d → ℝ, (∀ i, 0 < x i) ∧ Function.Injective (fun j => x j ^ 2) ∧ stationary x :=
  DivisorWeights.exists_stationary d

/-- The optimal cancellation index 2d is achieved by positive nodes and weights.
The first remaining jet has strictly negative sign. -/
theorem Results.optimal_jets   (hd : 0 < d) :
    ∃ x a : Fin d → ℝ, (∀ i, 0 < x i) ∧ Function.Injective x ∧
      (∀ i, 0 < a i) ∧ jet x a 0 = 1 ∧
      (∀ k, 0 < k → k < 2*d → jet x a k = 0) ∧ jet x a (2*d) < 0 :=
  DivisorWeights.optimal_jets hd

/-- The maximum is sharp even for arbitrary signed coefficients and repeated nonzero nodes. -/
theorem Results.jet_limit {x a : Fin d → ℝ}  (hd : 0 < d) (hx : ∀ i, x i ≠ 0) (h₀ : jet x a 0 ≠ 0) :
    ∃ k, 0 < k ∧ k ≤ 2*d ∧ jet x a k ≠ 0 :=
  DivisorWeights.jet_limit hd hx h₀

/-- A single first-order Hermite contribution isolates both coefficients at its node. -/
theorem Results.isolate {v : Fin d → ℝ} (hv : Function.Injective v) (x a : Fin d → ℝ) (P : ℝ[X]) (i : Fin d) :
    rule v x a (piece v P i) = a i * ((x i - 1) * P.eval (v i) -
      2 * v i * eval (v i) (derivative P)) :=
  DivisorWeights.isolate hv x a P i

/-- A normalized rule attaining all cancellations has no freedom left in the weights
or in the stationarity equations. -/
theorem Results.forced_design {x a : Fin d → ℝ}  (hp : ∀ i, 0 < x i) (hv : Function.Injective x) (h₀ : jet x a 0 = 1)
    (hz : ∀ k, 0 < k → k < 2*d → jet x a k = 0) :
    a = weights x ∧ stationary x :=
  DivisorWeights.forced_design hp hv h₀ hz

/-- The diagonal derivative of the cardinal polynomial is the reciprocal-gap sum. -/
theorem Results.slope_formula {v : Fin d → ℝ}  (hv : Function.Injective v) (i : Fin d) :
    eval (v i) (derivative (Lagrange.basis univ v i)) =
      ∑ j ∈ univ.erase i, (v i - v j)⁻¹ :=
  DivisorWeights.slope_formula hv i

/-- The reciprocal-gap system characterizing the optimal nodes. -/
theorem Results.gap_equation {x : Fin d → ℝ}  (hp : ∀ i, 0 < x i) (hv : Function.Injective x)
    (hs : stationary x) (i : Fin d) :
    x i - 3 = 4 * ∑ j ∈ univ.erase i, x i ^ 2 / (x i ^ 2 - x j ^ 2) :=
  DivisorWeights.gap_equation hp hv hs i

/-- Positive stationary nodes are unique once sorted. -/
theorem Results.unique_ordered {x : Fin d → ℝ}  {y : Fin d → ℝ} (hp : ∀ i, 0 < x i) (hq : ∀ i, 0 < y i)
    (hx : StrictMono x) (hy : StrictMono y)
    (hs : stationary x) (ht : stationary y) : x = y :=
  DivisorWeights.unique_ordered hp hq hx hy hs ht

/-- A normalized extremizer is unique in both nodes and weights, in increasing order. -/
theorem Results.unique_rule {x a : Fin d → ℝ}  {y b : Fin d → ℝ} (hp : ∀ i, 0 < x i) (hq : ∀ i, 0 < y i)
    (hx : StrictMono x) (hy : StrictMono y)
    (h₀ : jet x a 0 = 1) (h₁ : jet y b 0 = 1)
    (hz : ∀ k, 0 < k → k < 2*d → jet x a k = 0)
    (hw : ∀ k, 0 < k → k < 2*d → jet y b k = 0) : x = y ∧ a = b :=
  DivisorWeights.unique_rule hp hq hx hy h₀ h₁ hz hw

/-- Relative residuals certify simultaneous relative enclosures of every ordered node.
No bound on the inverse Jacobian is required. -/
theorem Results.certified_nodes {x : Fin d → ℝ} {y : Fin d → ℝ} {ε : ℝ} (he : ε ≤ 1)
    (hp : ∀ i, 0 < x i) (hq : ∀ i, 0 < y i) (hx : StrictMono x) (hy : StrictMono y)
    (hs : stationary x) (ht : ∀ i, |rhsNode y i - y i| ≤ ε*y i) (i : Fin d) :
    |x i - y i| ≤ ε*y i :=
  DivisorWeights.certified_nodes he hp hq hx hy hs ht i

/-- The optimal parameter sum is fixed before solving the system. -/
theorem Results.sum_nodes {x : Fin d → ℝ}  (hp : ∀ i, 0 < x i) (hi : Function.Injective x) (hs : stationary x) :
    ∑ i, x i = (d:ℝ)*(2*d+1) :=
  DivisorWeights.sum_nodes hp hi hs

/-- All positive-order derivatives of the finite corrected sum. -/
theorem Results.test_derivatives  (x a : Fin d → ℝ) (n : ℕ) :
    iteratedDeriv (n+1) (test x a) = fun y => ∑ i, a i * slope (x i) n y :=
  DivisorWeights.test_derivatives x a n

/-- The linear correction annihilates the first derivative for any choice of probes. -/
theorem Results.test_first  (x a : Fin d → ℝ) :
    iteratedDeriv 1 (test x a) (1/2) = 0 :=
  DivisorWeights.test_first x a

/-- The raw jets convert to actual odd derivatives by an explicit power of four. -/
theorem Results.test_odd  (x a : Fin d → ℝ) {k : ℕ} (hk : 0 < k) :
    iteratedDeriv (2*k+1) (test x a) (1/2) = 4^k * jet x (fun i => a i * exp (-x i)) k :=
  DivisorWeights.test_odd x a hk

/-- The damping in the odd jets changes the sign of the linear coefficient. -/
theorem Results.beta_jet  (x a : Fin d → ℝ) :
    beta x a = -jet x (fun i => a i * exp (-x i)) 0 :=
  DivisorWeights.beta_jet x a

/-- Positive smoothing weights give a corrected test with first nonzero odd derivative
exactly of order 4d+1. In the paper's variables the unrestricted probes are B(2xᵢ). -/
theorem Results.optimal_test   (hd : 0 < d) :
    ∃ x a : Fin d → ℝ, (∀ i, 0 < x i) ∧ Function.Injective x ∧
      (∀ i, 0 < a i) ∧ beta x a = -1 ∧
      (∀ k, k < 2*d → iteratedDeriv (2*k+1) (test x a) (1/2) = 0) ∧
      iteratedDeriv (4*d+1) (test x a) (1/2) < 0 :=
  DivisorWeights.optimal_test hd

/-- Universal bound with signed coefficients and even repeated probes. -/
theorem Results.optimality {x a : Fin d → ℝ}  (hd : 0 < d) (hx : ∀ i, x i ≠ 0) (hb : beta x a ≠ 0) :
    ∃ k, 0 < k ∧ k ≤ 2*d ∧ iteratedDeriv (2*k+1) (test x a) (1/2) ≠ 0 :=
  DivisorWeights.optimality hd hx hb

/-- Explicit two-point improvement. Actual parameters are 5 and 15. -/
theorem Results.pair_design  :
    let x : Fin 2 → ℝ := ![5/2, 15/2]
    let a : Fin 2 → ℝ := ![81/128, 1/128]
    jet x a 0 = 1 ∧ jet x a 1 = 0 ∧ jet x a 2 = 0 ∧ jet x a 3 = 0 ∧
      jet x a 4 = -(5/2 * (15/2 : ℝ))^4 :=
  DivisorWeights.pair_design

/-- Exact sharp box-noise gain under independent deterministic tolerances.
This includes mixed-sign estimators. -/
theorem Results.worst_case  (a ε : Fin d → ℝ) (b : ℝ) (hε : ∀ i, 0 ≤ ε i) :
    IsGreatest {u : ℝ | ∃ e, (∀ i, |e i| ≤ ε i) ∧ loss a b e = u}
      ((∑ i, |a i| * ε i) / |b|) :=
  DivisorWeights.worst_case a ε b hε

/-- Both sources of error enter only once. The first one can be the output of
any even-sector reconstruction routine. -/
theorem Results.total_error  (a x B e ε : Fin d → ℝ) (κ estimate δ : ℝ)
    (hb : beta x a ≠ 0)
    (he : ∀ i, |e i| ≤ ε i)
    (hc : |(∑ i, a i * (B i - 1 - ((1-x i) * exp (-x i)) * κ)) - estimate| ≤ δ) :
    |((∑ i, a i * (B i + e i - 1)) - estimate) / beta x a - κ| ≤
      (δ + ∑ i, |a i| * ε i) / |beta x a| :=
  DivisorWeights.total_error a x B e ε κ estimate δ hb he hc

/-- Moments supported on a finite set satisfy its monic recurrence. -/
theorem Results.moment_recurrence  (x a : Fin d → ℝ) (k : ℕ) :
    ∑ j ∈ range (d+1), (nodal univ x).coeff j * moment x a (k+j) = 0 :=
  DivisorWeights.moment_recurrence x a k

/-- The transformed nodal polynomial is the exact recurrence error. -/
theorem Results.transform  (x a : Fin d → ℝ) (k : ℕ) :
    k.factorial * (rise x).eval (k+1 : ℝ) =
      ∑ j ∈ range (d+1), (nodal univ x).coeff j * gap x a (k+j) :=
  DivisorWeights.transform x a k

/-- Factorial exactness alone determines the transformed polynomial. -/
theorem Results.rise_roots {x a : Fin d → ℝ}  (hd : 0 < d) (h : gaussian x a) :
    rise x = nodal univ (fun i : Fin d => (i.val : ℝ) + 3) :=
  DivisorWeights.rise_roots hd h

/-- A first-order difference equation valid even at the roots. -/
theorem Results.shift_rise {x a : Fin d → ℝ} (hd : 0 < d) (h : gaussian x a) (t : ℝ) :
    (t-2-d) * (rise x).eval (t+1) = (t-2) * (rise x).eval t :=
  DivisorWeights.shift_rise hd h t

/-- Two evaluations of the rising factorial transform recover both missing low moments. -/
theorem Results.low_moments {x a : Fin d → ℝ} (hd : 0 < d) (h : gaussian x a) :
    (rise x).eval 1 = (nodal univ x).coeff 0 * gap x a 0 +
      (nodal univ x).coeff 1 * gap x a 1 ∧
    (rise x).eval 2 = (nodal univ x).coeff 0 * gap x a 1 :=
  DivisorWeights.low_moments hd h

/-- The normalization in Appendix A from the finite moment equations alone. -/
theorem Results.gaussian_normalization {x a : Fin d → ℝ}  (hd : 0 < d) (h : gaussian x a) (hp : ∀ i, 0 < x i) :
    jet x a 0 = 8*d / (3*((d:ℝ)+1)*(d+2)) :=
  DivisorWeights.gaussian_normalization hd h hp

/-- First missed moment in terms of the transformed nodal polynomial. -/
theorem Results.first_gap {x a : Fin d → ℝ} (h : gaussian x a) :
    gap x a (2*d+2) = (d+2).factorial * (rise x).eval (d+3 : ℝ) :=
  DivisorWeights.first_gap h

/-- The first quadrature gap is strictly positive. -/
theorem Results.first_gap_pos {x a : Fin d → ℝ} (hd : 0 < d) (h : gaussian x a) :
    0 < gap x a (2*d+2) :=
  DivisorWeights.first_gap_pos hd h

/-- Exact ratio of the second missed moment to the first. -/
theorem Results.gap_ratio {x a : Fin d → ℝ}  (hd : 0 < d) (h : gaussian x a) :
    gap x a (2*d+3) = (((d:ℝ)+3)*(d+1) + ∑ i, x i) * gap x a (2*d+2) :=
  DivisorWeights.gap_ratio hd h

/-- The original Gaussian probes annihilate the first d higher odd derivatives. -/
theorem Results.gaussian_jets {x a : Fin d → ℝ} (h : gaussian x a) {k : ℕ} (hk : 0 < k) (hl : k ≤ d) :
    jet x a k = 0 :=
  DivisorWeights.gaussian_jets h hk hl

/-- Strict sign of the next Gaussian jet. -/
theorem Results.gaussian_miss {x a : Fin d → ℝ}  (hd : 0 < d) (h : gaussian x a) (hp : ∀ i, 0 < x i) :
    jet x a (d+1) < 0 :=
  DivisorWeights.gaussian_miss hd h hp

/-- The first nonzero odd derivative is exactly the one in Proposition A.2. -/
theorem Results.gaussian_order {x a : Fin d → ℝ}  (hd : 0 < d) (h : gaussian x a) (hp : ∀ i, 0 < x i) :
    beta x (liftWeights x a) = -(8*d / (3*((d:ℝ)+1)*(d+2))) ∧
    (∀ k, k ≤ d → iteratedDeriv (2*k+1) (test x (liftWeights x a)) (1/2) = 0) ∧
    iteratedDeriv (2*d+3) (test x (liftWeights x a)) (1/2) < 0 :=
  DivisorWeights.gaussian_order hd h hp

/-- The Gaussian physical weights have total mass exceeding twice the number of nodes. -/
theorem Results.lift_mass {x a : Fin d → ℝ}  (hd : 0 < d) (h : gaussian x a) (hp : ∀ i, 0 < x i) (ha : ∀ i, 0 < a i) :
    (2:ℝ)*d < ∑ i, liftWeights x a i :=
  DivisorWeights.lift_mass hd h hp ha

/-- Quadratic lower bound for the cost of independent Gaussian readings. -/
theorem Results.gaussian_gain {x a : Fin d → ℝ}  (hd : 0 < d) (h : gaussian x a) (hp : ∀ i, 0 < x i) (ha : ∀ i, 0 < a i) :
    3*((d:ℝ)+1)*(d+2)/4 < (∑ i, liftWeights x a i) / |beta x (liftWeights x a)| :=
  DivisorWeights.gaussian_gain hd h hp ha

/-- No nonzero vector of weights can kill *all* higher jets through order 4d+1. -/
theorem Results.jet_independence {x a : Fin d → ℝ} (hp : ∀ i, 0 < x i) (hi : Function.Injective x)
    (hz : ∀ k, 0 < k → k ≤ 2*d → jet x a k = 0) (i : Fin d) : a i = 0 :=
  DivisorWeights.jet_independence hp hi hz i

/-- These d+1 rows have full row rank, regardless of any early jet degeneracy. -/
theorem Results.response_independent {x : Fin d → ℝ}  (hp : ∀ i, 0 < x i) (hi : Function.Injective x) :
    LinearIndependent ℝ (response x).row :=
  DivisorWeights.response_independent hp hi

/-- There is an exact right inverse for the truncated odd jets. -/
theorem Results.response_inverse {x : Fin d → ℝ}  (hp : ∀ i, 0 < x i) (hi : Function.Injective x) :
    ∃ B : Matrix (Fin (2*d+1)) (Option (Fin d)) ℝ, response x * B = 1 :=
  DivisorWeights.response_inverse hp hi

/-- The reciprocal growth matrix converges even when the forward matrix diverges. -/
theorem Results.growth_inverse  (c : Fin (2*d+1) → ℝ) (hc : ∀ k, c k ≠ 0) :
    ∃ (W : ℕ → Matrix (Fin (2*d+1)) (Fin (2*d+1)) ℝ)
      (L : Matrix (Fin (2*d+1)) (Fin (2*d+1)) ℝ), Tendsto W atTop (𝓝 L) ∧
        ∀ᶠ n in atTop, growth c n * W n = 1 :=
  DivisorWeights.growth_inverse c hc

/-- Suppose that, after the fixed row and column normalizations, the pairing
matrix has the Taylor form through order 4d+1 with an o(1) scaled remainder.
A converging family of mixtures then realizes *exactly* one unit of the scaled
target while giving exactly zero on every separate reading. -/
theorem Results.exact_mixture {x : Fin d → ℝ}  (hp : ∀ i, 0 < x i) (hi : Function.Injective x)
    (c r : Fin (2*d+1) → ℝ) (hc : ∀ k, c k ≠ 0) (hr : Function.Injective r)
    (Y E : ℕ → Matrix (Option (Fin d)) (Fin (2*d+1)) ℝ)
    (he : Tendsto E atTop (𝓝 0))
    (hy : ∀ᶠ n in atTop, Y n = response x * growth c n * (vandermonde r)ᵀ + E n) :
    ∃ (w : ℕ → Fin (2*d+1) → ℝ) (l : Fin (2*d+1) → ℝ),
      Tendsto w atTop (𝓝 l) ∧
      ∀ᶠ n in atTop, (∑ j, Y n none j * w n j) = 1 ∧
        ∀ i, (∑ j, Y n (some i) j * w n j) = 0 :=
  DivisorWeights.exact_mixture hp hi c r hc hr Y E he hy

end
end DivisorWeights
end
