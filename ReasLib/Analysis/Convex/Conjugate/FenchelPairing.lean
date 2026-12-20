/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: the contributors to this file
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.BigOperators.Fin
public import ReasLib.Analysis.Convex.EffectiveDomain

/-!
# Fenchel pairing on effective domains

For extended-real functions on finite-dimensional real coordinate spaces, this
module defines convex and concave conjugates with the extrema restricted to
their effective domains. Both conjugates use the coordinate dot product.
The convex conjugate takes a supremum over points with value below `⊤`,
and the concave conjugate takes an infimum over points with value above `⊥`.

`ERealConvex.fenchelPairing` compares the supremum of the concave conjugate
minus the primal function with the infimum of the convex conjugate minus the
dual function, each over the corresponding effective domain. It returns their
common extended-real value when they agree and `none` otherwise.
-/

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
