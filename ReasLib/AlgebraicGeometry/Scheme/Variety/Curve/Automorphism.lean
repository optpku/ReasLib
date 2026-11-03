/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import ReasLib.AlgebraicGeometry.Scheme.OverField.Automorphism
public import ReasLib.AlgebraicGeometry.Scheme.Variety.Curve.Genus

/-!
# Dimensions of automorphism groups of genus-zero and genus-one curves
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory Opposite

noncomputable section

universe u

namespace AlgebraicGeometry.SchemeOverField

variable {k : Type u} [Field k] [IsAlgClosed k] (X : SchemeOverField k)
variable [Curve X]  [Smooth X.hom] [GeometricallyIrreducible X.hom]

end AlgebraicGeometry.SchemeOverField
