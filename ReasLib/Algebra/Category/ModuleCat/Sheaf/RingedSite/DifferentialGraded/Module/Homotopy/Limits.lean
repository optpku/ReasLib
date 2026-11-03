/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.DifferentialGraded.Limits
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.DifferentialGraded.Module.Homotopy.KInjective
public import ReasLib.CategoryTheory.ObjectProperty.Orthogonal.Limits

/-!
# Products and coproducts in the DG homotopy category

Products and coproducts in the intrinsic DG homotopy category are computed by the corresponding
constructions on DG modules.  The closure APIs for acyclic, quasi-isomorphic, and K-injective
objects record the parts used by derived-category applications.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open DifferentialGradedCategory
open scoped DifferentialGradedCategory
open scoped SheafOfModules.RingedSite.DifferentialGradedAlgebra
open scoped SheafOfModules.RingedSite.DifferentialGradedModule

noncomputable section

-- Local instance justification (search instability): Mathlib deliberately keeps this theorem
-- non-global because registering it breaks instance search in module-sheaf constructions; the
-- homotopy-category limit construction needs the finite-biproduct witness in this owner only.
attribute [local instance] Abelian.hasFiniteBiproducts

universe u v w

namespace SheafOfModules.RingedSite.DifferentialGradedModule.Homotopy

section

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget₂ CommRingCat RingCat)]
variable [HasWeakSheafify J AddCommGrpCat.{max u v}]
variable [HasSheafify J AddCommGrpCat.{max u v}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{max u v}]
variable {𝒪 : Sheaf J CommRingCat.{max u v}}

namespace Acyclic

end Acyclic

namespace QuasiIso

end QuasiIso

end

end SheafOfModules.RingedSite.DifferentialGradedModule.Homotopy
