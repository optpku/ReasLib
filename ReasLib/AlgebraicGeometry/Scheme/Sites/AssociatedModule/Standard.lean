/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Standard.Small
public import ReasLib.AlgebraicGeometry.Scheme.Sites.AssociatedModule
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Sheafification

/-!
# Associated modules on the standard scheme sites

This module bundles the pullback-sections presheaf on the five standard big sites and
on the small Zariski and small étale sites of a scheme.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.AssociatedModule

/-- The global-functions presheaf on schemes over `S`. -/
abbrev structurePresheaf (S : Scheme.{u}) : (Over S)ᵒᵖ ⥤ RingCat.{u} :=
  Scheme.Over.structurePresheaf (𝟭 (Over S))

/-- The global-functions presheaf is obtained from the identity functor on `Over S`. -/
theorem structurePresheaf_spec (S : Scheme.{u}) :
    structurePresheaf S = Scheme.Over.structurePresheaf (𝟭 (Over S)) := rfl

/-- The global-functions presheaf on the selected canonical small site of `S`. -/
abbrev smallStructurePresheaf (σ : SmallStandardTopology) (S : Scheme.{u}) :
    (σ.site S)ᵒᵖ ⥤ RingCat.{u} :=
  Scheme.Over.structurePresheaf (σ.toOver S)

/-- The selected small structure presheaf is obtained from the canonical forgetful
functor to `Over S`. -/
theorem smallStructurePresheaf_spec (σ : SmallStandardTopology) (S : Scheme.{u}) :
    smallStructurePresheaf σ S = Scheme.Over.structurePresheaf (σ.toOver S) := rfl

end AlgebraicGeometry.Scheme.AssociatedModule
