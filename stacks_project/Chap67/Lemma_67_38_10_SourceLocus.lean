/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback
public import Mathlib.CategoryTheory.Subfunctor.Basic
public import stacks_project.Chap65.Lemma_65_7_3_Pullback
public import stacks_project.Chap66.Lemma_66_4_8_Opens
public import stacks_project.Chap66.Lemma_66_13_1_SchematicLocus
public import stacks_project.Chap67.Lemma_67_17_2_InverseImage
public import stacks_project.Chap67.Lemma_67_23_3_Pullback
public import stacks_project.Chap67.Lemma_67_23_6_Cancellation
public import stacks_project.Chap67.Lemma_67_38_5_Unramified

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.Unramified.SourceLocus

/-!
# Unramified source locus of a morphism of algebraic spaces

Typed checks of the canonical source locus and its base-change laws.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits TopologicalSpace

universe u

namespace AlgebraicGeometry.AlgebraicSpace

namespace Unramified

#check (AlgebraicGeometry.AlgebraicSpace.Unramified.overBaseChange :
  ∀ {S : Scheme.{u}} {X Y Z Z' : AlgebraicSpace S}
    (f : X ⟶ Y) (q : Y ⟶ Z) (g : Z' ⟶ Z),
    pullback (f ≫ q) g ⟶ pullback q g)

end Unramified

end AlgebraicGeometry.AlgebraicSpace
