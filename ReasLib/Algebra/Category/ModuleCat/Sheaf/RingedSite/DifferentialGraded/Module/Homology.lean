/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Homology.ShortComplex.Abelian
public import Mathlib.CategoryTheory.MorphismProperty.Retract
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.DifferentialGraded.Module.Homotopy.Triangulated
public import ReasLib.Algebra.Homology.HomotopyCategory.Acyclic.Retract
import Mathlib.Tactic.CrossRefAttribute

/-!
# Homology of differential graded module sheaves

This leaf defines all cohomology functors on the DG homotopy category by forgetting to the
ordinary cochain homotopy category.  It also owns the corresponding acyclic-object and
quasi-isomorphism predicates.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open ComplexShape
open DifferentialGradedCategory
open scoped DifferentialGradedCategory
open scoped SheafOfModules.RingedSite.DifferentialGradedAlgebra
open scoped SheafOfModules.RingedSite.DifferentialGradedModule

noncomputable section

-- Mathlib deliberately keeps this canonical construction non-global.  The homotopy-category
-- triangulation needs the resulting finite biproducts, so this owner pins it lexically.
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

namespace Homotopy

namespace Homology

end Homology

namespace Acyclic

end Acyclic

namespace QuasiIso

end QuasiIso

end Homotopy

end

end SheafOfModules.RingedSite.DifferentialGradedModule
