/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.Groupoids.KernelPair.Equivalence
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Atlas.Input
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.PullbackCone
public import ReasLib.CategoryTheory.Bicategory.Limits.Cospan.Bundled.Equivalence.Mk
public import ReasLib.CategoryTheory.Fibered.TwoFibreProduct.FullSubbicategory.Pseudofunctor.Construction.Equivalence

/-! # Algebraic-space representations of kernel pairs -/

@[expose] public section

-- Public constructions retain their private coordinate data in their explicit bodies.
set_option backward.privateInPublic true
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace Limits
open FiberedCategoryOver.Groupoids Opposite
open scoped Bicategory
noncomputable section
universe u

namespace AlgebraicGeometry.AlgebraicStack

variable {S : Scheme.{u}} {X : GroupoidsOver S} (F : AlgebraicSpace S)

namespace KernelPairSpace

/-- The product of the actual atlas scheme of the input space with itself. -/
private def atlasProduct : Over S :=
  prod (AtlasInput.scheme F) (AtlasInput.scheme F)

/-- The first actual atlas point over the product chart. -/
private def atlasPoint0 : yoneda.obj (atlasProduct F) ⟶ F.functorOfPoints :=
  yoneda.map (prod.fst : atlasProduct F ⟶ AtlasInput.scheme F) ≫ AtlasInput.map F

/-- The second actual atlas point over the product chart. -/
private def atlasPoint1 : yoneda.obj (atlasProduct F) ⟶ F.functorOfPoints :=
  yoneda.map (prod.snd : atlasProduct F ⟶ AtlasInput.scheme F) ≫ AtlasInput.map F

end KernelPairSpace

end AlgebraicGeometry.AlgebraicStack

namespace AlgebraicGeometry.AlgebraicStack.KernelPairSpace

variable {S : Scheme.{u}} {X : GroupoidsOver S} (F : AlgebraicSpace S)

namespace DiagonalTest

variable {T V : Over S}  

end DiagonalTest

namespace SectionChart

variable {T : Over S} 

end SectionChart

namespace DiagonalTest

variable {T V : Over S}  

end DiagonalTest

end AlgebraicGeometry.AlgebraicStack.KernelPairSpace

namespace AlgebraicGeometry.AlgebraicStack

variable {S : Scheme.{u}} {X : GroupoidsOver S} (F : AlgebraicSpace S)

variable {U : GroupoidsOver S} (g : U ⟶ X)

end AlgebraicGeometry.AlgebraicStack
