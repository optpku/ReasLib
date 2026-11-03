/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.MorphismProperty.OverAdjunction
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Projective.BaseChange
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Projective.Composition

/-!
# Projective schemes over a base

This file defines the category of projective schemes over a fixed base and its base-change
functor, and records projectivity of the structural morphism from a fibre product.
-/

@[expose] public section

open CategoryTheory Limits

universe u

namespace AlgebraicGeometry

namespace ProjectiveOver

end ProjectiveOver

end AlgebraicGeometry
