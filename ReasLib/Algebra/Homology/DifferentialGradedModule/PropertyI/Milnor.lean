/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DifferentialGradedModule.Abelian
public import ReasLib.Algebra.Homology.DifferentialGradedModule.PropertyI
public import ReasLib.CategoryTheory.Filtration.SequentialInverse.Milnor

/-!
# Milnor product sequences for property I filtrations
-/

@[expose] public section

noncomputable section

universe u v

open CategoryTheory CategoryTheory.Limits

namespace DifferentialGradedModule.PropertyI.Filtration

variable {R : Type u} [CommRing R]
variable {A : CochainDGAlgebra.{u, v} R}

end DifferentialGradedModule.PropertyI.Filtration
