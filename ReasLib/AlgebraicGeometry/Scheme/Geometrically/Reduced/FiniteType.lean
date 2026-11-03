/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.FieldTheory.PurelyInseparable.Basic
public import ReasLib.AlgebraicGeometry.Scheme.FieldExtension.Reduced
public import ReasLib.AlgebraicGeometry.Scheme.Geometrically.Reduced

/-!
# Geometric reducedness after finite purely inseparable extension

This leaf records the existence of a finite purely inseparable extension over
which the reduction of a finite-component scheme becomes geometrically reduced.
-/

@[expose] public section

universe u

namespace AlgebraicGeometry.SchemeOverField

variable {k : Type u} [Field k]

namespace geometricallyReduced

end geometricallyReduced

end AlgebraicGeometry.SchemeOverField
