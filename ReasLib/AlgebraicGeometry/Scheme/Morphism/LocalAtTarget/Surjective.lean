/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import Mathlib.CategoryTheory.MorphismProperty.Local

/-!
# Surjective morphisms and locality on the target

This module re-exports surjectivity of scheme morphisms, defined on the
underlying points. An open cover of the target suffices to check
surjectivity. It also brings together the fpqc topology on schemes and
categorical tools for local morphism properties.
-/

@[expose] public section

universe u

open CategoryTheory

namespace AlgebraicGeometry.Surjective

end AlgebraicGeometry.Surjective
