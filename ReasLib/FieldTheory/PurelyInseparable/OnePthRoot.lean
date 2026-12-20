/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.FieldTheory.PurelyInseparable.PerfectClosure
public import Mathlib.Tactic.CrossRefAttribute

/-!
# The first Frobenius-root extension

@stack 030V
@stack 030W

This leaf provides a concrete model of the field obtained by adjoining first
Frobenius roots at a field's exponential characteristic.  It is realized as an
intermediate field of a fixed algebraic closure, so it has canonical maps to
the algebraic and relative perfect closures used by tensor-product arguments;
in characteristic zero the exponential characteristic is `1`.
-/

@[expose] public section

open IntermediateField

universe u

namespace IntermediateField

variable (k : Type u) [Field k] (p : ℕ) [ExpChar k p]

/-- The subfield of `AlgebraicClosure k` whose `p`th powers come from `k`. -/
@[stacks 030W "first Frobenius-root subfield"]
noncomputable def onePthRootSubfield : Subfield (AlgebraicClosure k) :=
  let _ : ExpChar (AlgebraicClosure k) p :=
    expChar_of_injective_algebraMap (algebraMap k (AlgebraicClosure k)).injective p
  Subfield.comap (frobenius (AlgebraicClosure k) p) ((algebraMap k (AlgebraicClosure k)).fieldRange)

variable {k p}

end IntermediateField
