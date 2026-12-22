/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import ReasLib.AlgebraicGeometry.Scheme.Morphism.Fiber.ResidueField
import ReasLib.AlgebraicGeometry.Scheme.Morphism.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.RelativeDimension
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.DimensionFunction
public import ReasLib.AlgebraicGeometry.Scheme.OverField.Dimension.LocallyAlgebraic
public import ReasLib.AlgebraicGeometry.Scheme.Regular
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Variety

/-!
# Dimension of varieties and products over a field

For a variety over a field, `dimension` evaluates the relative dimension
function of its structure morphism at the variety's generic point and
converts the result to a natural number. The base spectrum carries the
constant zero dimension function. The module also re-exports interfaces
for relative dimension, base change, and products of varieties.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.SchemeOverField

variable {k : Type u} [Field k]

/-- The dimension of a variety over a field, measured at its generic point. -/
noncomputable def dimension (X : SchemeOverField k) [Variety X] : ℕ :=
  Int.toNat (X.hom.relativeDimensionFunction (fun _ ↦ 0) (genericPoint X.left))

end AlgebraicGeometry.SchemeOverField

end
