/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Abelian
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.ClosedImmersion.Complement
public import ReasLib.CategoryTheory.Sites.AbelianSheaf.Additive
public import ReasLib.CategoryTheory.Sites.AbelianSheaf.Derived
public import Mathlib.CategoryTheory.Abelian.FunctorCategory
public import Mathlib.CategoryTheory.Abelian.RightDerived

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Functor

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Etale.Support

variable {X Z : Scheme.{u}} (i : Z ⟶ X) [IsClosedImmersion i]

/-- Sections supported on a closed subscheme, regarded as ambient étale sheaves, form
the kernel of the unit of restriction to the open complement. -/
def onAmbient : Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1} ⥤
    Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1} :=
  kernel (Abelian.adjunction (closedImmersionComplement i).ι).unit

/-- Sections supported on a closed subscheme are realized on its small étale site
by inverse image of their ambient realization. -/
def onClosed : Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1} ⥤
    Sheaf Z.smallEtaleTopology AddCommGrpCat.{u + 1} :=
  onAmbient i ⋙ Abelian.inverseImage i

end AlgebraicGeometry.Scheme.Etale.Support
