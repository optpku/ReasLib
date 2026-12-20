/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Field.Basic
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.RingTheory.Ideal.Prime
public import Mathlib.RingTheory.Multiplicity
public import Mathlib.RingTheory.Valuation.Basic

/-!
# Integer-valued valuations on polynomials

`Polynomial.IsIntegerValuation` describes additive valuations on a polynomial
ring over a field that are trivial on nonzero constants. Its axioms concern
nonzero polynomials, and `Polynomial.IsIntegerValuation.extend` gives zero
value `⊤` in `WithTop ℤ`.

The module also defines the zero map, scaled negative degree, and scaled
multiplicity. The quantity `Polynomial.gaussMin` takes the minimum of
`i * ν X` over the exponents in the support of a nonzero polynomial.
-/

@[expose] public section

noncomputable section

open Polynomial

universe u

namespace Polynomial

variable {k : Type u} [Field k]

/-- An integer-valued additive valuation on `k[X]`: multiplicative on nonzero
products, nonarchimedean on nonzero sums, and trivial on nonzero constants. -/
class IsIntegerValuation (ν : k[X] → ℤ) : Prop where
  /-- Multiplicativity on nonzero polynomials. -/
  map_mul : ∀ ⦃f g : k[X]⦄, f ≠ 0 → g ≠ 0 → ν (f * g) = ν f + ν g
  /-- The nonarchimedean inequality on nonzero sums. -/
  map_add : ∀ ⦃f g : k[X]⦄, f ≠ 0 → g ≠ 0 → f + g ≠ 0 → min (ν f) (ν g) ≤ ν (f + g)
  /-- Nonzero constants have value `0`. -/
  map_C : ∀ ⦃c : k⦄, c ≠ 0 → ν (C c) = 0

namespace IsIntegerValuation

variable (ν : k[X] → ℤ) [IsIntegerValuation ν]

/-- The extension of an integer-valued function sends zero to `⊤` and a nonzero
polynomial `f` to `(ν f : WithTop ℤ)`, independently of `ν 0`. -/
def extend : k[X] → WithTop ℤ :=
  fun f ↦
    match Classical.propDecidable (f = 0) with
    | .isTrue _ => ⊤
    | .isFalse _ => (ν f : WithTop ℤ)

end IsIntegerValuation

/-- The zero map on `k[X]`, i.e. the trivial integer valuation. -/
def trivialValuation : k[X] → ℤ := fun _ ↦ 0

/-- The scaled negative-degree map `f ↦ -n * natDegree f`, including the zero
map at `n = 0`. -/
def scaledNegDegree (n : ℕ) : k[X] → ℤ :=
  fun f ↦ -(n : ℤ) * f.natDegree

/-- The scaled prime-multiplicity map `f ↦ n * multiplicity p f`. -/
def scaledMultiplicity (p : k[X]) (n : ℕ) : k[X] → ℤ :=
  fun f ↦ n * (multiplicity p f : ℤ)

/-- The Gauss lower bound for `ν` at a nonzero polynomial: the infimum of
`i * ν X` over the support of `f`. -/
def gaussMin (ν : k[X] → ℤ) {f : k[X]} (hf : f ≠ 0) : ℤ :=
  f.support.inf' (support_nonempty.mpr hf) fun i ↦ (i : ℤ) * ν X

namespace IsIntegerValuation

variable (ν : k[X] → ℤ) [IsIntegerValuation ν]

end IsIntegerValuation

namespace strictPosIdeal

end strictPosIdeal

end Polynomial
