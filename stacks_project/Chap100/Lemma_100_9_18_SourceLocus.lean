/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.MorphismProperty.Limits
public import Mathlib.CategoryTheory.MorphismProperty.Local
public import ReasLib.CategoryTheory.Bicategory.Limits.Cospan.Hom.Construction
public import ReasLib.CategoryTheory.Fibered.TwoFibreProduct.FullSubbicategory.Functoriality.Map.Projections
public import stacks_project.Chap65.Lemma_65_7_3_Pullback
public import stacks_project.Chap67.Lemma_67_37_4_Smooth
public import stacks_project.Chap73.Lemma_73_7_3_Precoverage
public import stacks_project.Chap74.Lemma_74_7_1_InverseImage
public import stacks_project.Chap94.Definition_94_12_1_Representable
public import stacks_project.Chap100.Lemma_100_3_2_MorphismProperty
public import stacks_project.Chap100.Lemma_100_9_14_Union

/-!
# Source locus of a representable morphism of algebraic stacks

The largest open substack of the source on which a 1-morphism has a morphism
property `P` is the union of all open substacks with that property. Base change
of an open substack along a 2-fibre product is the induced open immersion of
apices.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Bicategory Limits
open AlgebraicGeometry.AlgebraicSpace
open AlgebraicGeometry.Groupoids.Hom
open FiberedCategoryOver.Groupoids
open scoped Bicategory

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

end AlgebraicGeometry.AlgebraicSpace

namespace AlgebraicGeometry.Groupoids.Hom

end AlgebraicGeometry.Groupoids.Hom

namespace AlgebraicGeometry.AlgebraicStack.OpenSubstack

variable {S : Scheme.{u}} {X : GroupoidsOver S} 

end AlgebraicGeometry.AlgebraicStack.OpenSubstack
