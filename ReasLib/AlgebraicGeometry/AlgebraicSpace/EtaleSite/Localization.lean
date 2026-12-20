/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.CategoryTheory.Comma.Over.Basic
public import Mathlib.CategoryTheory.Sites.Over
public import ReasLib.CategoryTheory.Sites.MorphismOfSites
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.PresentationRestriction

/-!
# Étale localization of spaces-étale sites

An étale morphism `f : X ⟶ Y` of algebraic spaces identifies the spaces-étale site of `X`
with the localization of the spaces-étale site of `Y` at the object `spacesEtaleSite.mk f`.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

variable {S : Scheme.{u}} {X Y : AlgebraicSpace S}

/-- The object of `Y_spaces,étale` associated to an étale morphism `f : X ⟶ Y`. -/
def spacesEtaleSite.mk (f : X ⟶ Y) [Etale f] : spacesEtaleSite Y :=
  MorphismProperty.Over.mk ⊤ f inferInstance

/-- The underlying algebraic space of `spacesEtaleSite.mk f` is the domain of `f`. -/
@[simp]
theorem spacesEtaleSite.mk_left (f : X ⟶ Y) [Etale f] :
    (spacesEtaleSite.mk f).left = X :=
  rfl

/-- The structural morphism of `spacesEtaleSite.mk f` is `f`. -/
@[simp]
theorem spacesEtaleSite.mk_hom (f : X ⟶ Y) [Etale f] :
    (spacesEtaleSite.mk f).hom = f :=
  rfl

end AlgebraicGeometry.AlgebraicSpace
