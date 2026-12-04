module

public import Mathlib.Algebra.BigOperators.Fin
public import ReasLib.Analysis.Convex.EffectiveDomain

@[expose] public section

namespace ERealConvex

/-- The effective domain of a concave extended-real-valued function consists of
the points where the value is strictly above negative infinity. -/
def concaveDomain {X : Type*} (g : X → EReal) : Set X :=
  {x | ⊥ < g x}

/-- The infimum formula for the concave coordinate conjugate, with the
extremum restricted to the effective domain. -/
noncomputable def concaveConjugateOnDomain {n : Nat} (g : (Fin n → ℝ) → EReal)
    (x : Fin n → ℝ) : EReal :=
  ⨅ y : concaveDomain g, ((Finset.univ.sum fun i => x i * y.1 i) : EReal) - g y.1

/-- The supremum formula for the convex coordinate conjugate, with the
extremum restricted to the effective domain. -/
noncomputable def convexConjugateOnDomain {n : Nat} (f : (Fin n → ℝ) → EReal)
    (y : Fin n → ℝ) : EReal :=
  ⨆ x : effective_domain f, ((Finset.univ.sum fun i => x.1 i * y i) : EReal) - f x.1

/-- The finite-dimensional Fenchel pairing is defined when the primal
supremum and dual infimum agree, and has their common value in that case. -/
noncomputable def fenchelPairing {n : Nat} (f g : (Fin n → ℝ) → EReal) : Option EReal :=
  let α := ⨆ x : effective_domain f, concaveConjugateOnDomain g x.1 - f x.1
  let β := ⨅ y : concaveDomain g, convexConjugateOnDomain f y.1 - g y.1
  -- Local instance justification (noncanonical choice): the optional result needs a classical decision only for equality of the two extrema.
  letI : DecidableEq EReal := Classical.decEq _
  if α = β then some α else none

end ERealConvex
