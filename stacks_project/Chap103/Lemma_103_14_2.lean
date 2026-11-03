/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicStack.Sites.RingedSquare
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Sites.RingedMorphism
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Sites.Precoverage
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Sites.Ringed
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Cohomology.Restriction
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Sites.ModuleLowerShriek
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Module.Parasitic
import StacksCheckRecall

/-! The lisse-étale and flat-fppf inclusions are fully faithful, continuous and
cocontinuous. Their induced (ringed) topoi morphisms have restriction inverse
image, left adjoints on sets and abelian groups, invertible adjunction maps,
and flat module pullback. The explicit sheafification, sheaf-composition and
Kan-extension hypotheses stand for the Stacks bounded-site size convention. -/

@[expose] public section
open AlgebraicGeometry AlgebraicGeometry.GroupoidsOver CategoryTheory
open CategoryTheory.Functor CategoryTheory.Limits
open RingedSite.Cocontinuous
open scoped MorphismOfTopoiIn
universe u
namespace AlgebraicGeometry.AlgebraicStack
variable {S : Scheme.{u}}

/- Lemma 103.14.2: the lisseEtale inclusion induces the morphism of topoi with restriction inverse image. -/

section
variable (X : GroupoidsOver S) 

end

/- Lemma 103.14.2: the flatFppf inclusion induces the morphism of topoi with restriction inverse image. -/

section
variable (X : GroupoidsOver S) 
variable  [HasSheafify (inheritedFppfTopology X) (Type u)]

variable  [HasSheafify (inheritedFppfTopology X) AddCommGrpCat.{u}]

end

end AlgebraicGeometry.AlgebraicStack
