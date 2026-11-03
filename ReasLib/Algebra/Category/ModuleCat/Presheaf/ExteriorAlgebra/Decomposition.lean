/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.ExteriorAlgebra.Decomposition.RestrictScalars
public import ReasLib.Algebra.Category.ModuleCat.Presheaf.Coproduct
public import ReasLib.Algebra.Category.ModuleCat.Presheaf.ExteriorAlgebra
public import ReasLib.Algebra.Category.ModuleCat.Presheaf.ExteriorPower.DegreeOne
public import ReasLib.Algebra.Category.ModuleCat.Presheaf.ExteriorPower.Total
import Mathlib.Tactic.CrossRefAttribute

/-!
# Decomposition of exterior-algebra presheaves

The sectionwise exterior-algebra presheaf is naturally the coproduct of its sectionwise exterior
powers. Its objectwise isomorphism is assembled from the explicit `ModuleCat` decomposition and
the evaluation isomorphism for coproducts of module presheaves.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe u v w

namespace PresheafOfModules.ExteriorAlgebra

variable {C : Type u} [Category.{v} C]
variable (O : Cᵒᵖ ⥤ CommRingCat.{w})

end PresheafOfModules.ExteriorAlgebra
