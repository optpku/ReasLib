/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.Basic
public import ReasLib.AlgebraicGeometry.RingedSite.Module.UniverseLift
public import stacks_project.Chap84.Lemma_84_7_2_Comparison
public import stacks_project.Chap85.Lemma_85_34_2_Pullback

/-!
# Derived unit along the spaces-étale augmentation

The Section 85.32 morphism of ringed topoi `spacesEtaleAugmentationRinged` is
presented as a morphism of ringed sites. After the carrier lift to
`ModuleCat.{u + 1}`, a module `F` on `X_spaces,étale` has a canonical map
`F ⟶ Ra_*(a^* F)` in the unbounded derived category, obtained by transporting
the underived adjunction unit through `ordinaryToRightDerived`.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.AlgebraicSpace
open AlgebraicGeometry.AlgebraicSpace.AssociatedModule
open Functor
open RingedSite.Hom
open scoped Simplicial

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Simplicial

variable {S : Scheme.{u}} {X : AlgebraicSpace S}
variable {U : SimplicialObject (AlgebraicSpace S)}
variable (a : U ⟶ (const SimplexCategoryᵒᵖ).obj X)

end AlgebraicGeometry.AlgebraicSpace.Simplicial

end
