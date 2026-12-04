/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.GroupoidsOver.RingedTopos
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Standard.RingedTopos
public import ReasLib.AlgebraicGeometry.RingedSite.Topos.HomOfCocontinuous
public import ReasLib.AlgebraicGeometry.RingedSite.Topos.TwoMorphism.Square
public import ReasLib.CategoryTheory.Fibered.Representable.Comparison

/-!
# Ringed topoi and representable fibred groupoids

This module collects the site-theoretic and categorical background for comparing
fibred groupoids presented by schemes with the big sites of those schemes. It
re-exports standard ringed sites on schemes, constructions for morphisms of
ringed topoi associated with cocontinuous functors, and the 2-morphism framework
for squares of ringed topoi. It also re-exports the framework for representable
presentations of fibred groupoids and the smallness condition on compatible
sections used in pushforward along their morphisms.
-/

@[expose] public section
open AlgebraicGeometry CategoryTheory Functor Opposite
open FiberedCategoryOver.Groupoids
open scoped Bicategory MorphismOfTopoiIn
open Bicategory
noncomputable section
universe u

namespace AlgebraicGeometry.GroupoidsOver

variable {S : Scheme.{u}}

section SliceAssociated

variable (X : Over S) (τ : StandardTopology)

end SliceAssociated

section Identification

variable {𝒳 : GroupoidsOver S} {X : Over S}  (τ : StandardTopology)

end Identification

section CompHomIso
variable {𝒳 𝒴 : GroupoidsOver S} {X Y : Over S}

end CompHomIso

variable {S : Scheme.{u}} {𝒳 𝒴 : GroupoidsOver S} {X Y : Over S}
variable   (f : 𝒳 ⟶ 𝒴) (τ : StandardTopology)

variable [HasSheafify (τ.overTopology X.left) (Type u)]
variable [∀ P : 𝒳.totalᵒᵖ ⥤ Type u, (toFunctor f).op.HasPointwiseRightKanExtension P]

end AlgebraicGeometry.GroupoidsOver
