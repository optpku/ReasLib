/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.ExtensionByZero
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Cohomology.Acyclicity
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.OpenImmersion
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs

/-!
# Étale extension by zero and finite pushforward

This module collects the setting for comparing extension by zero with finite
direct image. It fixes four scheme morphisms with two étale maps, assumes
left Kan extensions of abelian presheaves along the opposite restriction
functors of those two maps, and assumes weak abelian sheafification on their
target sites. The imports supply the finite morphism and pullback APIs and
étale cohomological acyclicity.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme

variable {U X V Y : Scheme.{u}}
variable (j' : U ⟶ X) (g : U ⟶ V) (f : X ⟶ Y) (j : V ⟶ Y)
variable [Etale j] [Etale j']

variable [∀ F : U.Etaleᵒᵖ ⥤ AddCommGrpCat.{u},
  (etaleRestriction j').op.HasLeftKanExtension F]
variable [∀ F : V.Etaleᵒᵖ ⥤ AddCommGrpCat.{u},
  (etaleRestriction j).op.HasLeftKanExtension F]
variable [HasWeakSheafify X.smallEtaleTopology AddCommGrpCat.{u}]
variable [HasWeakSheafify Y.smallEtaleTopology AddCommGrpCat.{u}]

end AlgebraicGeometry.Scheme
