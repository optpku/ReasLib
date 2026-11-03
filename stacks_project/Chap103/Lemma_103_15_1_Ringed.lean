/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.Ring.Sheaf
public import ReasLib.AlgebraicGeometry.RingedSite.Topos.HomOfCocontinuous
public import stacks_project.Chap96.Lemma_96_12_3_Pullback
public import stacks_project.Chap103.Lemma_103_14_2_Ringed
public import stacks_project.Chap103.«103_15_1_1_Map»

public import ReasLib.AlgebraicGeometry.AlgebraicStack.Sites.RingedMorphism

/-! Compatibility checks for restricted and ambient ringed-site morphisms.
The explicit existence hypotheses express the bounded-site size convention. -/

@[expose] public section

open AlgebraicGeometry AlgebraicGeometry.GroupoidsOver CategoryTheory
open CategoryTheory.Functor Opposite
open FiberedCategoryOver.Groupoids
open RingedSite.Cocontinuous
open scoped Bicategory MorphismOfTopoiIn

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicStack

variable {S : Scheme.{u}} {X Y : GroupoidsOver S}

end AlgebraicGeometry.AlgebraicStack
