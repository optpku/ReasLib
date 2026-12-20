/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.RingTheory.Bezout
public import ReasLib.LinearAlgebra.Matrix.GeneralLinearGroup
import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Unimodular rows

@stack 0ASW

A finite row is unimodular when its entries generate the unit ideal.  This
predicate is the stable interface between ideal-generation statements,
surjective linear combinations, and completion to an invertible matrix.
-/

universe u v

namespace Matrix

/-- A finite row is unimodular when its entries generate the unit ideal. -/
@[stacks 0ASW "unimodular row"]
def IsUnimodularRow {R : Type u} [CommRing R] {ι : Type v} (f : ι → R) : Prop :=
  Ideal.span (Set.range f) = ⊤

namespace IsUnimodularRow

-- Proof strategy: identify the range of `Fintype.linearCombination R f` with
-- `Ideal.span (Set.range f)`.  Surjectivity is equivalent to this range being
-- top, which is the definition of `IsUnimodularRow`.

-- Proof strategy: use the `i`th column of `A⁻¹` as coefficients.  The
-- corresponding linear combination of the `i`th row of `A` is the `(i, i)`
-- entry of `A * A⁻¹`, hence one; apply
-- `iff_surjective_linearCombination`.

-- Proof strategy: induct on `n`.  Use the Bezout property to replace the
-- initial segment of the row by a single generator, apply the induction
-- hypothesis to complete that segment, and combine the generator with the last
-- entry by a `2 × 2` Bezout matrix.  Pad and reindex this endpoint matrix, then
-- multiply the two general-linear matrices and verify the first row.

-- Proof strategy: obtain `IsUnimodularRow f` from
-- `iff_surjective_linearCombination` and apply `exists_generalLinearGroup`.

end IsUnimodularRow

end Matrix
