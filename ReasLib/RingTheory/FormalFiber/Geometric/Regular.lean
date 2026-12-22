/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.FieldTheory.GeometricRegularity
public import ReasLib.RingTheory.FormalFiber.FieldProperty.Basic
public import ReasLib.RingTheory.FormalFiber.FieldProperty.Laws

/-!
# Geometrically Regular Formal Fibers

@stack 07PN

This leaf packages geometric regularity as a field-algebra property together with its
formal-fiber permanence laws.
-/

@[expose] public section

universe u v

namespace FieldAlgebraProperty

/-- Geometric regularity, viewed as a reusable property of algebras over fields. -/
@[stacks 07PN "geometrically regular field-algebra property"]
abbrev geometricallyRegular : FieldAlgebraProperty.{u, v} :=
  fun k A ↦ fun [Field k] [CommRing A] [Algebra k A] ↦
    Algebra.IsGeometricallyRegular k A

end FieldAlgebraProperty
