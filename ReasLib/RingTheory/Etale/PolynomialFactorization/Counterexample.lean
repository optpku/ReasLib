/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.RingTheory.Etale.Basic
import Mathlib.Tactic.CrossRefAttribute

/-!
# A counterexample to etale polynomial-factorization lifting

The factor `2 * X^2 + 2 * X + 1` over `ℤ / 4ℤ` is coprime to itself and squares to one, but its
leading coefficient is not a unit.  It therefore supplies the counterexample showing that the
unit-leading-coefficient hypothesis in the etale factorization theorem is necessary.

@stack 07M2
-/

@[expose] public section

open Polynomial

universe u

namespace Algebra.EtaleFactorization.ModFour

/-- The ideal `4ℤ` used in the factorization counterexample. -/
@[stacks 07M2 "counterexample ideal"]
def ideal : Ideal ℤ :=
  Ideal.span ({(4 : ℤ)} : Set ℤ)

/-- The polynomial `2 * X^2 + 2 * X + 1` over `ℤ / 4ℤ`. -/
@[stacks 07M2 "counterexample reduced factor"]
noncomputable def factor : (ℤ ⧸ ideal)[X] :=
  2 * X ^ 2 + 2 * X + 1

end Algebra.EtaleFactorization.ModFour
