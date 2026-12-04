/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import Mathlib.CategoryTheory.Abelian.RightDerived
public import ReasLib.AlgebraicGeometry.Scheme.Module.Cohomology.Affine
import Mathlib.Tactic.CrossRefAttribute

/-!
# Affine morphisms and sheaf cohomology

This module re-exports affine morphisms and right-derived functors, together with the
scheme module API for quasi-coherent sheaves and sheaf cohomology. These are the ingredients
for studying higher direct images along affine morphisms.
-/

@[expose] public section

open AlgebraicGeometry
open CategoryTheory
open CategoryTheory.Limits

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme

variable {X S : Scheme.{u}}

end AlgebraicGeometry.Scheme
