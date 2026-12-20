/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.RingTheory.FormalFiber.FieldProperty.Laws
public import ReasLib.RingTheory.Normal.GeometricallyNormal
import Mathlib.Tactic.CrossRefAttribute

/-!
# Geometrically normal formal fibers

@stack 0BIX
-/

@[expose] public section

universe u v

namespace FieldAlgebraProperty

/-- Geometric normality, viewed as a reusable property of algebras over fields. -/
@[stacks 0BIX "geometrically normal field-algebra property"]
abbrev geometricallyNormal : FieldAlgebraProperty.{u, v} :=
  fun k A ↦ fun [Field k] [CommRing A] [Algebra k A] ↦
    Algebra.IsGeometricallyNormal k A

end FieldAlgebraProperty
