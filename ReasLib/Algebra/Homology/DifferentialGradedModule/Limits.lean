/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.Algebra.Category.ModuleCat.Limits
public import Mathlib.Algebra.Homology.HomologicalComplexLimits
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Countable
public import ReasLib.Algebra.Homology.DifferentialGradedModule.Forget
public import ReasLib.Algebra.Homology.DifferentialGradedModule.Graded.Limits
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Limits of Differential Graded Modules

The category of right differential graded modules has the same universe-safe shapes of limits
and colimits as modules over the base ring.  Both standard forgetful functors preserve them.
-/

@[expose] public section

noncomputable section

universe u v w x y

open CategoryTheory CategoryTheory.Limits

namespace DifferentialGradedModule

variable {R : Type u} [CommRing R]
variable (A : CochainDGAlgebra.{u, v} R)
variable (J : Type x) [Category.{y} J]

end DifferentialGradedModule
