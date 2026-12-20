/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Basic.ENNReal.Holder
public import Mathlib.Basic.Real.ConjExponents

/-!
# Lower bounds for Hölder-conjugate exponents

Each exponent of a Hölder-conjugate pair in `ℝ≥0∞` is at least one. This module
packages both bounds as `Fact` instances that can be supplied to constructions on
`Lᵖ` spaces. It also supplies the bound for the canonical conjugate exponent by
typeclass inference.

## References

* Amir Beck, *First-Order Methods in Optimization*, Chapter 1.
* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 7.
-/

@[expose] public section

variable {p q : ENNReal}

namespace ENNReal.HolderConjugate

/-- A Hölder-conjugate pair canonically supplies the lower bound `1 ≤ p`. -/
theorem oneLeLeft (hpq : ENNReal.HolderConjugate p q) : 1 ≤ p :=
  @ENNReal.HolderConjugate.one_le p q hpq

/-- A Hölder-conjugate pair canonically supplies `Fact (1 ≤ p)`. -/
abbrev factOneLeLeft (hpq : ENNReal.HolderConjugate p q) : Fact (1 ≤ p) :=
  ⟨oneLeLeft hpq⟩

/-- A Hölder-conjugate pair canonically supplies the lower bound `1 ≤ q`. -/
theorem oneLeRight (hpq : ENNReal.HolderConjugate p q) : 1 ≤ q :=
  @ENNReal.HolderConjugate.one_le q p (@ENNReal.HolderConjugate.symm p q hpq)

/-- A Hölder-conjugate pair canonically supplies `Fact (1 ≤ q)`. -/
abbrev factOneLeRight (hpq : ENNReal.HolderConjugate p q) : Fact (1 ≤ q) :=
  ⟨oneLeRight hpq⟩

end ENNReal.HolderConjugate

namespace ENNReal

/-- The Hölder conjugate of an exponent at least one is also at least one. -/
instance factOneLeConjExponent (p : ENNReal) [Fact (1 ≤ p)] : Fact (1 ≤ conjExponent p) :=
  HolderConjugate.factOneLeRight (HolderConjugate.conjExponent Fact.out)

end ENNReal
