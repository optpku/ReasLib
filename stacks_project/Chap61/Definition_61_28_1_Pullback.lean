/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.ProEtale.ModulePullback

/-!
# Pro-étale base change of module sheaves

Base change of weakly étale objects along an arbitrary scheme morphism, and the
induced inverse image of sheaves of modules on small pro-étale sites.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

universe u w

namespace AlgebraicGeometry.Scheme.ProEt

variable {Y X : Scheme.{u}}

#check (AlgebraicGeometry.Scheme.ProEt.baseChange :
    ∀ (f : Y ⟶ X),
      X.ProEt ⥤ Y.ProEt)

#check (AlgebraicGeometry.Scheme.ProEt.baseChange_comp :
    ∀ {Z : Scheme.{u}} (g : Z ⟶ Y) (f : Y ⟶ X),
      baseChange (g ≫ f) ≅ baseChange f ⋙ baseChange g)

#check (AlgebraicGeometry.Scheme.ProEt.baseChange_id :
    baseChange (𝟙 X) ≅ 𝟭 X.ProEt)

variable {Λ : Type w} [Ring Λ]

end AlgebraicGeometry.Scheme.ProEt
