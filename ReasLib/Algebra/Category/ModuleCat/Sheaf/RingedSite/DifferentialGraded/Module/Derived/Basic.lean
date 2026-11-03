/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.DifferentialGraded.Module.Homotopy.QuasiIso
public import ReasLib.CategoryTheory.ObjectProperty.Localization.Triangulated.VerdierQuotient
import Mathlib.Tactic.CrossRefAttribute

/-!
# Derived category of differential graded module sheaves

The DG derived category is the Verdier quotient of the intrinsic DG homotopy category by its
acyclic objects. It is not the ordinary derived category of the abelian category of DG modules,
which would model an additional complex direction.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open DifferentialGradedCategory
open scoped CategoryTheory.ObjectProperty
open scoped DifferentialGradedCategory
open scoped SheafOfModules.RingedSite.DifferentialGradedAlgebra
open scoped SheafOfModules.RingedSite.DifferentialGradedModule

noncomputable section

-- Mathlib keeps this canonical finite-biproduct construction non-global.  The Verdier quotient
-- must use the same pinned choice as the intrinsic homotopy-category triangulation.
attribute [local instance] Abelian.hasFiniteBiproducts

universe u v

namespace SheafOfModules.RingedSite.DifferentialGradedModule

section

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget₂ CommRingCat RingCat)]
variable [HasWeakSheafify J AddCommGrpCat.{max u v}]
variable [HasSheafify J AddCommGrpCat.{max u v}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{max u v}]
variable {𝒪 : Sheaf J CommRingCat.{max u v}}

namespace DerivedCategory

end DerivedCategory

end

end SheafOfModules.RingedSite.DifferentialGradedModule
