/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.QCohStack
public import Mathlib.CategoryTheory.FiberedCategory.Cartesian

/-!
# Strongly cartesian morphisms and quasi-coherent sheaves

This module re-exports schemes over a fixed base equipped with quasi-coherent sheaves,
along with the general categorical notion of a strongly cartesian morphism. Such a morphism
has a unique lifting property for maps whose images factor through its image in the base.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

namespace AlgebraicGeometry.QCohStack

end AlgebraicGeometry.QCohStack
