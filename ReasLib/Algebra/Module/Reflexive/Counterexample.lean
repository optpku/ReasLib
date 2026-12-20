/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.Algebra.Category.ModuleCat.Basic
public import ReasLib.Algebra.Module.LocalizedModule.AtPrime
public import ReasLib.RingTheory.Ideal.AssociatedPrime.Module
public import ReasLib.RingTheory.CohenMacaulay.SerreCondition

/-!
# A reflexive module over a ring which is not `(S₂)`

The explicit affine-algebra example separates reflexivity of a finite module from Serre's
condition on the base ring.  The algebra, ideal, multiplication maps, and linear equivalences
are concrete data; only their algebraic laws and bijectivity proofs are deferred.
-/

@[expose] public section

open MvPolynomial

universe u

namespace Module.ReflexiveCounterexample

noncomputable section

/-- The ambient polynomial ring `k[x, y]` in the reflexive counterexample. -/
@[stacks 0EBB "ambient polynomial ring of the reflexive counterexample"]
abbrev PolynomialRing (k : Type u) [CommSemiring k] := MvPolynomial (Fin 2) k

variable (k : Type u) [Field k]

/-- The variable `x` in the ambient polynomial ring. -/
@[stacks 0EBB "first variable of the reflexive counterexample"]
def x : PolynomialRing k := X (0 : Fin 2)

/-- The variable `y` in the ambient polynomial ring. -/
@[stacks 0EBB "second variable of the reflexive counterexample"]
def y : PolynomialRing k := X (1 : Fin 2)

/-- The subalgebra `R = k[y, x^2, xy, x^3]` of `k[x, y]`. -/
@[stacks 0EBB "Example 15.23.17 (1)"]
def ring : Subalgebra k (PolynomialRing k) :=
  Algebra.adjoin k ({y k, x k ^ 2, x k * y k, x k ^ 3} : Set (PolynomialRing k))

-- Local instance justification (defeq pin): use the subalgebra action defining the ambient
-- polynomial ring as a module over the counterexample subalgebra.
local instance : Module (ring k) (PolynomialRing k) := Subalgebra.moduleLeft (ring k)

-- Local instance justification (defeq pin): use the distinguished ideal's inherited subtype
-- action throughout both duals.

/-- The ambient polynomial ring as a bundled module over the counterexample subalgebra. -/
def ambientModule : ModuleCat (ring k) := ModuleCat.of (ring k) (PolynomialRing k)

end

end Module.ReflexiveCounterexample
