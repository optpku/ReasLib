/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Model.Regular.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Divisor.ExceptionalCurve.Contraction
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.MinimalModel

/-!
# Contractions on regular models

This module reexports the regular-model setup over discrete valuation rings
and the material on minimal models and exceptional-curve contractions.
These imports cover contractions described by blowups at regular
two-dimensional closed points and minimal models characterized by the
absence of exceptional curves of the first kind.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry

namespace AlgebraicGeometry.Scheme.Hom

universe u

namespace ContractionStep

end ContractionStep

end AlgebraicGeometry.Scheme.Hom
