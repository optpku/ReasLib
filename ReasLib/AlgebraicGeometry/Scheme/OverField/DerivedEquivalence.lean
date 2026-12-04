/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.OverField
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Projective.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Smooth.Basic
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Perfect.Triangulated
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Perfect.Linear
public import ReasLib.CategoryTheory.Pretriangulated.Functor.TriangulatedStructure

/-!
# Imports for derived equivalences over a field

This module reexports schemes over a field, projective and smooth morphisms, and
the infrastructure for perfect complexes and linear derived categories. It also
provides predicates expressing that a functor is triangulated for a given shift
comparison or that it admits such a comparison.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory

universe u

namespace AlgebraicGeometry.SchemeOverField

end AlgebraicGeometry.SchemeOverField
