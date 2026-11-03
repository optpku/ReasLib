/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Ring.Action.Submonoid
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Over
public import ReasLib.AlgebraicGeometry.Scheme.GlobalSections
public import ReasLib.AlgebraicGeometry.Scheme.Module.Descent.Galois
public import ReasLib.AlgebraicGeometry.Scheme.Module.Picard.Galois
public import ReasLib.AlgebraicGeometry.Scheme.OverField

/-!
# Galois descent for Picard groups

Picard pullback along a Galois field extension identifies line-bundle classes over the base
with the classes fixed by the canonical Galois action after base change.
-/

@[expose] public section

open CategoryTheory
open AlgebraicGeometry
open scoped MonoidalCategory

universe u

namespace AlgebraicGeometry.FieldExtension

end AlgebraicGeometry.FieldExtension
