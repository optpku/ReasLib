/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.AlgebraicGeometry.Scheme.FieldExtension.Over.Algebraic
public import ReasLib.AlgebraicGeometry.Scheme.OverField.Normalization
public import ReasLib.AlgebraicGeometry.Scheme.OverField.Normalization.GeometricallyReduced

/-!
# Delta invariants after field extension

These results compare pointwise delta invariants under extension of the base
field, using geometric reducedness and normalization-fiber separability.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.SchemeOverField.Normalization.DeltaInvariant

variable {k K : Type u} [Field k] [Field K] [Algebra k K]

end AlgebraicGeometry.SchemeOverField.Normalization.DeltaInvariant
