/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSite.TopologyComparison
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.Underlying
public import ReasLib.AlgebraicGeometry.RingedSite.Module.GlobalSections.Derived.UnderlyingPushforwardComparison
public import ReasLib.CategoryTheory.Sites.TopologyComparison.MayerVietoris
import Mathlib.Tactic.CrossRefAttribute

/-!
# Mayer--Vietoris descent for derived module sheaves

The category-theoretic Mayer--Vietoris owner is additive-sheaf valued.  This leaf supplies the
module-valued condition by applying the exact derived forgetful functor, and specializes the
topology-comparison criteria to the canonical morphism of ringed sites.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open CategoryTheory.GrothendieckTopology.Derived.Sections.MayerVietoris

noncomputable section

-- Generic bounded-below notation uses the standard model already chosen by `ModuleDerived`.

universe u v w uι

namespace RingedSite.Hom.ModuleDerived.MayerVietoris

namespace Condition

end Condition

end RingedSite.Hom.ModuleDerived.MayerVietoris

namespace RingedSite.TopologyComparison.ModuleDerived.MayerVietoris

variable {C : Type u} [Category.{v} C]
variable {τ τ' : GrothendieckTopology C}
variable [HasWeakSheafify τ RingCat.{w}]
variable [∀ F : Cᵒᵖ ⥤ RingCat.{w}, (𝟭 C).op.HasLeftKanExtension F]
variable [HasSheafify τ AddCommGrpCat.{max u v}]
variable [HasSheafify τ' AddCommGrpCat.{max u v}]
variable [τ.WEqualsLocallyBijective AddCommGrpCat.{max u v}]
variable [τ'.WEqualsLocallyBijective AddCommGrpCat.{max u v}]

open RingedSite.Hom.ModuleDerived.MayerVietoris

end RingedSite.TopologyComparison.ModuleDerived.MayerVietoris

end
