/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Restriction.Composition
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.UpperShriek.Etale
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.UpperShriek.LocallyQuasiFinite.Composition

/-!
# Composition context for étale upper shriek

The public imports bring together the identification of upper shriek with
restriction along étale morphisms and the composition isomorphisms for upper
shriek along locally quasi-finite morphisms. They also provide the site
restriction and extension by zero context for comparing these functors.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits
open AlgebraicGeometry AlgebraicGeometry.Scheme AlgebraicGeometry.Scheme.Etale

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Etale

variable {U X V : Scheme.{u}} (j : U ⟶ X) (j' : V ⟶ U) [Etale j] [Etale j']
variable [∀ F : U.Etaleᵒᵖ ⥤ AddCommGrpCat.{u},
  (etaleRestriction j).op.HasLeftKanExtension F]
variable [∀ F : V.Etaleᵒᵖ ⥤ AddCommGrpCat.{u},
  (etaleRestriction j').op.HasLeftKanExtension F]
variable [∀ F : V.Etaleᵒᵖ ⥤ AddCommGrpCat.{u},
  (etaleRestriction (j' ≫ j)).op.HasLeftKanExtension F]
variable [HasSheafify X.smallEtaleTopology AddCommGrpCat.{u}]
variable [HasSheafify U.smallEtaleTopology AddCommGrpCat.{u}]
variable [HasCoproducts.{u} (Sheaf X.smallEtaleTopology AddCommGrpCat.{u})]

end AlgebraicGeometry.Scheme.Etale

end
