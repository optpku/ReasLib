/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.LineSearch.DescentPair
public import ReasLib.Optimization.LineSearch.NegativeCurvatureArc

/-!
# Negative-curvature arc search runs

A negative-curvature arc run records its iterates and descent pairs on a
specified domain. At each iterate admitting a descent pair, geometric
backtracking selects the first acceptable point on the quadratic arc
determined by that pair. The selected point is the next iterate.

A terminating run also records an index at which no descent pair exists.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming* (2006), Chapter 3.
-/

public section

noncomputable section

namespace NegativeCurvatureArc

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- The trajectory stops at index `k` when no descent pair exists at `x k`. -/
@[expose]
def StopsAt (f : E → ℝ) (x : ℕ → E) (k : ℕ) : Prop :=
  ¬ ∃ s d : E, IsDescentPairAt f (x k) s d

/-- A continuation step uses the recorded descent pair and first accepted exponent,
and sets the successor iterate to the corresponding quadratic trial point. -/
@[expose]
def ContinuesAt (f : E → ℝ) (x s d : ℕ → E) (acceptedIndex : ℕ → ℕ) (γ ρ : ℝ)
    (k : ℕ) : Prop :=
  IsDescentPairAt f (x k) (s k) (d k) ∧
    IsFirstAcceptedIndex f (x k) (s k) (d k) γ ρ (acceptedIndex k) ∧
    x (k + 1) = trialPoint (x k) (s k) (d k) (γ ^ acceptedIndex k)

/-- A negative-curvature arc sequence on `D` has parameters in `(0, 1)`, starts at
`x0`, and has every iterate in `D`. At every index admitting a descent pair, the
recorded directions form a descent pair, the recorded exponent is the first
acceptable one, and the successor is the corresponding trial point. -/
structure IsSequenceOn (D : Set E) (f : E → ℝ) (γ ρ : ℝ) (x0 : E) (x s d : ℕ → E)
    (acceptedIndex : ℕ → ℕ) : Prop where
  gamma_mem : γ ∈ Set.Ioo (0 : ℝ) 1
  rho_mem : ρ ∈ Set.Ioo (0 : ℝ) 1
  x_zero : x 0 = x0
  iterates_mem : ∀ k : ℕ, x k ∈ D
  continue_of_exists :
    ∀ k : ℕ,
      (∃ s' d' : E, IsDescentPairAt f (x k) s' d') →
      ContinuesAt f x s d acceptedIndex γ ρ k

/-- A negative-curvature arc sequence on `D` is certified by `γ, ρ ∈ (0, 1)`,
the initial condition `x 0 = x0`, membership of every iterate in `D`, and a
stopping or continuation certificate at each index. -/
def IsSequenceOn.ofSteps
    {D : Set E} {f : E → ℝ} {γ ρ : ℝ} {x0 : E} {x s d : ℕ → E}
    {acceptedIndex : ℕ → ℕ}
    (hGamma : γ ∈ Set.Ioo (0 : ℝ) 1) (hRho : ρ ∈ Set.Ioo (0 : ℝ) 1)
    (hInitial : x 0 = x0) (hDomain : ∀ k : ℕ, x k ∈ D)
    (hSteps : ∀ k : ℕ, StopsAt f x k ∨ ContinuesAt f x s d acceptedIndex γ ρ k) :
    IsSequenceOn D f γ ρ x0 x s d acceptedIndex where
  gamma_mem := hGamma
  rho_mem := hRho
  x_zero := hInitial
  iterates_mem := hDomain
  continue_of_exists := fun k hk => (hSteps k).resolve_left (fun hStop => hStop hk)

/-- A terminating negative-curvature arc run on `D` records a certified sequence
and an index at whose iterate no descent pair exists. The sequence's continuation
condition applies at every index admitting a descent pair. -/
structure RunOn (D : Set E) (f : E → ℝ) where
  γ : ℝ
  ρ : ℝ
  x0 : E
  x : ℕ → E
  s : ℕ → E
  d : ℕ → E
  acceptedIndex : ℕ → ℕ
  terminalIndex : ℕ
  toSequence : IsSequenceOn D f γ ρ x0 x s d acceptedIndex
  terminal : StopsAt f x terminalIndex

/-- The iterate function of a run is its recorded trajectory. -/
@[expose]
def RunOn.iterates {D : Set E} {f : E → ℝ} (A : RunOn D f) : ℕ → E :=
  A.x

/-- The iterate function of a run evaluated at `k` returns its recorded iterate at `k`. -/
theorem RunOn.iterates_apply {D : Set E} {f : E → ℝ} (A : RunOn D f) (k : ℕ) :
    A.iterates k = A.x k :=
  rfl

/-- If a descent pair exists at step `k`, the sequence continues with the recorded
search directions and accepted exponent. -/
theorem IsSequenceOn.continuesAt
    {D : Set E} {f : E → ℝ} {γ ρ : ℝ} {x0 : E} {x s d : ℕ → E}
    {acceptedIndex : ℕ → ℕ}
    (A : IsSequenceOn D f γ ρ x0 x s d acceptedIndex)
    (k : ℕ)
    (hk : ∃ s' d' : E, IsDescentPairAt f (x k) s' d') :
    ContinuesAt f x s d acceptedIndex γ ρ k :=
  A.continue_of_exists k hk

/-- If a descent pair exists at step `k`, the recorded exponent at `k` is the
smallest index satisfying the sufficient-decrease test. -/
theorem IsSequenceOn.acceptedIndex_isFirst
    {D : Set E} {f : E → ℝ} {γ ρ : ℝ} {x0 : E} {x s d : ℕ → E}
    {acceptedIndex : ℕ → ℕ}
    (A : IsSequenceOn D f γ ρ x0 x s d acceptedIndex)
    (k : ℕ)
    (hk : ∃ s' d' : E, IsDescentPairAt f (x k) s' d') :
    IsFirstAcceptedIndex f (x k) (s k) (d k) γ ρ (acceptedIndex k) :=
  (A.continuesAt k hk).2.1

/-- If a descent pair exists at step `k`, the trial at the recorded exponent
satisfies the sufficient-decrease test. -/
theorem IsSequenceOn.accepts_acceptedIndex
    {D : Set E} {f : E → ℝ} {γ ρ : ℝ} {x0 : E} {x s d : ℕ → E}
    {acceptedIndex : ℕ → ℕ}
    (A : IsSequenceOn D f γ ρ x0 x s d acceptedIndex)
    (k : ℕ)
    (hk : ∃ s' d' : E, IsDescentPairAt f (x k) s' d') :
    Accepts f (x k) (s k) (d k) γ ρ (acceptedIndex k) :=
  (A.acceptedIndex_isFirst k hk).1

/-- If a descent pair exists at step `k`, the successor iterate is the trial point
at the recorded accepted exponent. -/
theorem IsSequenceOn.next_eq
    {D : Set E} {f : E → ℝ} {γ ρ : ℝ} {x0 : E} {x s d : ℕ → E}
    {acceptedIndex : ℕ → ℕ}
    (A : IsSequenceOn D f γ ρ x0 x s d acceptedIndex)
    (k : ℕ)
    (hk : ∃ s' d' : E, IsDescentPairAt f (x k) s' d') :
    x (k + 1) = trialPoint (x k) (s k) (d k) (γ ^ acceptedIndex k) :=
  (A.continuesAt k hk).2.2

end NegativeCurvatureArc
