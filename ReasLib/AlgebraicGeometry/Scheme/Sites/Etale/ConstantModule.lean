/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Restriction
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Module.Sheafification
public import Mathlib.CategoryTheory.Adjunction.CompositionIso
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.GlobalSections
public import Mathlib.CategoryTheory.Linear.FunctorCategory
public import Mathlib.CategoryTheory.Linear.Yoneda
public import Mathlib.CategoryTheory.Sites.ConstantSheaf

/-!
# The constant rank-one étale module sheaf

`etaleConstantModule` is the sheafification of the constant presheaf with value the
coefficient ring viewed as a module over itself. The module also gives the canonical
isomorphism identifying the identity étale object of `U`, postcomposed with its
structural morphism to the base, with `U` as an object over that base.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Functor
open CategoryTheory.Linear CategoryTheory.Sheaf
open AlgebraicGeometry AlgebraicGeometry.Scheme Opposite

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Etale

variable (Λ : Type u) [CommRing Λ]
variable [∀ U : Scheme.{u}, HasWeakSheafify U.smallEtaleTopology (ModuleCat.{u} Λ)]
/-- The constant étale sheaf of `Λ`-modules on a scheme. -/
def etaleConstantModule (S : Scheme.{u}) :
    Sheaf S.smallEtaleTopology (ModuleCat.{u} Λ) :=
  (constantSheaf S.smallEtaleTopology (ModuleCat.{u} Λ)).obj (ModuleCat.of Λ Λ)

/-- The constant sheaf of `Λ`-modules is the sheafification of the constant
presheaf on `ModuleCat.of Λ Λ`. -/
theorem etaleConstantModule_def (S : Scheme.{u}) :
    etaleConstantModule Λ S =
      (constantSheaf S.smallEtaleTopology (ModuleCat.{u} Λ)).obj
        (ModuleCat.of Λ Λ) :=
  rfl

section ExtensionByZero

variable [∀ (U V : Scheme.{u}) (f : U ⟶ V) [Etale f]
    (F : U.Etaleᵒᵖ ⥤ ModuleCat.{u} Λ),
  (etaleRestriction f).op.HasLeftKanExtension F]

end ExtensionByZero

/-- Postcomposition with an étale structural morphism sends the identity
étale object to the original object, up to the canonical isomorphism. -/
def etaleRestriction_identity {S : Scheme.{u}} (U : S.Etale) :
    (@etaleRestriction U.left S U.hom U.prop).obj (globalEtale U.left) ≅ U :=
  MorphismProperty.Over.isoMk (Iso.refl _) (by
    change 𝟙 U.left ≫ U.hom = 𝟙 U.left ≫ U.hom
    rfl)

/-- The identity-restriction comparison has identity underlying morphism. -/
theorem etaleRestriction_identity_hom_left {S : Scheme.{u}} (U : S.Etale) :
    (etaleRestriction_identity U).hom.left = 𝟙 U.left :=
  rfl

end AlgebraicGeometry.Scheme.Etale

end
