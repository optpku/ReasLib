/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
public import ReasLib.Algebra.Homology.DifferentialGradedModule.Homotopy
public import ReasLib.Algebra.Homology.DifferentialGradedModule.Limits.Coproduct
public import ReasLib.Algebra.Homology.DifferentialGradedModule.Limits.Product

/-!
# Limits in the homotopy category of differential graded modules

Products and coproducts in the intrinsic homotopy category of right differential graded modules
are represented by the corresponding constructions before passage to homotopy classes.  As in
mathlib's concrete module limits, the ambient carrier universe contains the diagram universe.
-/

@[expose] public section

noncomputable section

universe u v w x

open CategoryTheory CategoryTheory.Limits DifferentialGradedCategory
open scoped DifferentialGradedCategory

namespace DifferentialGradedModule.Homotopy

variable {R : Type u} [CommRing R]
variable (A : CochainDGAlgebra.{u, x} R)

end DifferentialGradedModule.Homotopy
