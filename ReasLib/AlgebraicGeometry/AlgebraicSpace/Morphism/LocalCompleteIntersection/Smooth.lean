/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.CategoryTheory.MorphismProperty.Composition
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Etale
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.EtaleLocal
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.LocalCompleteIntersection
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.RegularImmersion
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Smooth

/-!
# Smooth morphisms and local complete intersections of algebraic spaces

This module re-exports the theory of smooth morphisms, local complete intersection
morphisms, and regular immersions of algebraic spaces. It also brings together the
infrastructure for checking morphism properties on étale charts and for composing
morphism properties.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

namespace AlgebraicGeometry.AlgebraicSpace

namespace IsKoszulRegularImmersion

end IsKoszulRegularImmersion

end AlgebraicGeometry.AlgebraicSpace
