/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.ProEtaleDerived
public import ReasLib.AlgebraicGeometry.Scheme.ProEtale.DerivedSections

/-!
# Comparison of étale and pro-étale derived global sections

Bounded-below derived global sections and abelian sheaf cohomology agree
after inverse image from the small étale site to the small pro-étale site.
-/

@[expose] public section

open AlgebraicGeometry AlgebraicGeometry.Scheme
open CategoryTheory CategoryTheory.Limits Opposite

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme

variable (X : Scheme.{u})
variable [∀ F : X.Etaleᵒᵖ ⥤ AddCommGrpCat.{u + 1},
    (etaleToProEt X).op.HasLeftKanExtension F]
variable [HasSheafify X.smallEtaleTopology AddCommGrpCat.{u + 1}]
variable [HasSheafify (ProEt.topology X) AddCommGrpCat.{u + 1}]
variable [Functor.HasRightDerivedFunctor
    ((siteAbelianSectionsFunctor X.smallEtaleTopology (Etale.globalEtale X)).mapHomotopyCategoryPlus ⋙
      DerivedCategory.Plus.Qh)
    (HomotopyCategory.Plus.quasiIso
      (Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}))]
variable [Functor.HasRightDerivedFunctor
    ((siteAbelianSectionsFunctor (ProEt.topology X) (ProEt.globalProEt X)).mapHomotopyCategoryPlus ⋙
      DerivedCategory.Plus.Qh)
    (HomotopyCategory.Plus.quasiIso
      (Sheaf (ProEt.topology X) AddCommGrpCat.{u + 1}))]

end AlgebraicGeometry.Scheme

end

end
