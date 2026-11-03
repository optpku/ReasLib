/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Sites.Descent.Slice
public import stacks_project.Chap65.Lemma_65_7_3_Pullback
import StacksCheckRecall

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u v

variable {S : Scheme.{u}} {X Y : AlgebraicSpace S} (f : Y ⟶ X)

/- Definition 74.22.1: the category of descent data relative to a morphism
`f : Y ⟶ X` of algebraic spaces over a scheme `S`. -/

variable
  (sq : ∀ i j : PUnit.{v + 1}, ChosenPullback f f)
  (sq₃ : ∀ i j k : PUnit.{v + 1}, ChosenPullback₃ (sq i j) (sq j k) (sq i k))
  (V : ∀ i : PUnit.{v + 1}, Over Y)

