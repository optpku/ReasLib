/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Algebra.Module.Torsion.PrimaryComponent

/-!
# Torsion killed by powers of a principal ideal

The canonical owner is `Ideal.primaryComponent`.  This file only gives the
small principal-ideal bridge used by ring constructions; it deliberately does
not introduce a second `powerTorsion` owner in the `Ideal` namespace.
-/

@[expose] public section

namespace Ideal

variable {A : Type*} [CommRing A]

/-- The ideal of elements annihilated by some power of `a`, expressed through
the canonical primary-component construction. -/
@[stacks 0BIP "principal power torsion"]
abbrev principalPowerTorsion (a : A) : Ideal A :=
  (Ideal.span ({a} : Set A)).primaryComponent A

end Ideal
