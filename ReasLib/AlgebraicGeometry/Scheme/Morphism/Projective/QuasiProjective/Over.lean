/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.MorphismProperty.OverAdjunction
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Projective.QuasiProjective.BaseChange
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Projective.QuasiProjective.Composition

/-!
# Quasi-projective schemes over a base

This file defines the category of quasi-projective schemes over a fixed base and its
base-change functor, and records quasi-projectivity of a fibre-product structural morphism.
-/

@[expose] public section

open CategoryTheory Limits

universe u

namespace AlgebraicGeometry

namespace QuasiProjectiveOver

end QuasiProjectiveOver

end AlgebraicGeometry
