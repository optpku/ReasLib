/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Simplicial.SmallTopos
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Fppf.RingedComparison
public import ReasLib.AlgebraicGeometry.RingedSite.Topos.TwoMorphism.Square

/-! # The total fppf–étale square of ringed topoi -/

set_option backward.privateInPublic true

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open CategoryTheory.SimplicialObject
open RingedSite RingedSite.ToposHom CategoryTheory.Sheaf.InternalRing
open AlgebraicGeometry.AlgebraicSpace.Etale.SmallToBig
open AlgebraicGeometry.AlgebraicSpace.Fppf
open scoped Simplicial MorphismOfTopoiIn

noncomputable section

namespace AlgebraicGeometry.AlgebraicSpace.Simplicial

variable {S : Scheme.{u}} (U : SimplicialObject (AlgebraicSpace S))

variable {X : AlgebraicSpace S} (a : U ⟶ (Functor.const SimplexCategoryᵒᵖ).obj X)

/-- Projection of the degree-zero cartesian object to its object over the augmentation target. -/
private def augmentationPullbackFst (V : Over X) :
    pullback V.hom (a.app (op ⦋0⦌)) ⟶ V.left := pullback.fst _ _

end AlgebraicGeometry.AlgebraicSpace.Simplicial

end
