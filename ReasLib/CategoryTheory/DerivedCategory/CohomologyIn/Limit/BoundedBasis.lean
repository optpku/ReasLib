/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.CategoryTheory.DerivedCategory.CohomologyIn.Homology.Plus
public import ReasLib.CategoryTheory.DerivedCategory.CohomologyIn.Bounded
public import ReasLib.CategoryTheory.InverseSystem.Sequential.EventuallyConstant
public import ReasLib.CategoryTheory.Pretriangulated.HomotopyLimit.Definition
public import ReasLib.CategoryTheory.Sites.BoundedCohomologyBasis
import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Cohomology of homotopy limits from a bounded cohomology basis

The tower is kept in the coefficient full subcategory.  Only the homotopy-limit presentation
forgets it to the ambient derived category, so downstream statements retain the information that
each eventual value satisfies the coefficient property.
-/

open CategoryTheory CategoryTheory.GrothendieckTopology

noncomputable section

universe wι w z v u

namespace CategoryTheory.DerivedCategory.Plus.CohomologyIn

variable {C : Type u} [Category.{v} C]
variable {J : GrothendieckTopology C}
variable [HasSheafify J AddCommGrpCat.{max z v}]
variable [HasExt.{max z v} (Sheaf J AddCommGrpCat.{max z v})]
variable (𝒪 : Sheaf J RingCat.{w})
variable (P : ObjectProperty (SheafOfModules.{max z v} 𝒪))
variable [Abelian (SheafOfModules.{max z v} 𝒪)]
variable [ObjectProperty.IsWeakSerreClass P]
variable [HasDerivedCategory (SheafOfModules.{max z v} 𝒪)]

/-- The degree-`j` cohomology tower of a sequential system in `D⁺[P]`, valued in the
coefficient full subcategory `P`. -/
@[stacks 0D6T "cohomology tower in the coefficient subcategory"]
abbrev homologyTower
    (K : SequentialInverseSystem (DerivedCategory.Plus.CohomologyIn P)) (j : ℤ) :
    SequentialInverseSystem P.FullSubcategory :=
  K ⋙ Homology.functor P j

end CategoryTheory.DerivedCategory.Plus.CohomologyIn

end
