/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat.UpperShriek
public import ReasLib.Algebra.Homology.DerivedCategory.Dualizing.Duality
public import ReasLib.Algebra.Homology.DerivedCategory.Dualizing.Polynomial
public import ReasLib.Algebra.Homology.DerivedCategory.Dualizing.FiniteCoextension

/-!
# Upper shriek and dualizing complexes

This module re-exports polynomial presentations for upper shriek together with dualizing
complexes over Noetherian rings, the associated derived Hom and biduality maps, and the
inclusions of bounded derived categories with cohomology conditions. It also gathers the
ingredients for studying dualizing complexes under polynomial extension and finite
coextension of scalars.
-/

@[expose] public section

open CategoryTheory
open scoped DerivedCategory.CohomologyIn

noncomputable section

universe u

namespace CategoryTheory.ModuleCat.UpperShriek.Presentation

variable {R A : Type u} [CommRing R] [CommRing A]
  [IsNoetherianRing R] [IsNoetherianRing A]
  [MonoidalCategory (DerivedCategory (ModuleCat.{u, u} R))]
  [MonoidalCategory (DerivedCategory (ModuleCat.{u, u} A))]

variable {B : Type u} [CommRing B] [IsNoetherianRing B]
  [BraidedCategory (DerivedCategory (ModuleCat.{u, u} A))]
  [MonoidalCategory (DerivedCategory (ModuleCat.{u, u} B))]
  [BraidedCategory (DerivedCategory (ModuleCat.{u, u} B))]

end CategoryTheory.ModuleCat.UpperShriek.Presentation
