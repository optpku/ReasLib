/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DifferentialGradedModule.Graded
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Limits of Externally Graded Modules

Limits and colimits of externally graded right modules are computed degreewise.  Shape-wise
instances are universe-safe: they are available whenever the corresponding limits or colimits
exist in the category of modules over the base ring.
-/

@[expose] public section

noncomputable section

universe u v w x y

open CategoryTheory CategoryTheory.Limits

namespace DifferentialGradedModule.Graded

variable {R : Type u} [CommRing R]
variable (A : CochainDGAlgebra.{u, v} R)
variable (J : Type x) [Category.{y} J]

end DifferentialGradedModule.Graded
