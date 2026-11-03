/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Homology.Functor
public import Mathlib.CategoryTheory.Functor.KanExtension.Adjunction
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Basic
public import ReasLib.CategoryTheory.Fibered.Groupoids.Cech.Comparison
public import ReasLib.CategoryTheory.Fibered.Groupoids.RelativeCech.Complex
public import ReasLib.CategoryTheory.Fibered.Groupoids.SliceBaseChange
public import ReasLib.CategoryTheory.Fibered.YonedaEvaluation.Groupoids

/-!
# Evaluation of the relative Čech complex on a fibre object

The canonical identification of `Γ(x, K^•(f, F))` with the ordinary Čech complex
of the Yoneda base change of `f`.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicTopology Functor Limits Opposite
open FiberedCategoryOver.Groupoids
open scoped Bicategory Simplicial

noncomputable section

universe u

namespace CategoryTheory.FiberedCategoryOver.Groupoids.RelativeCech

variable {S : Scheme.{u}} {U X : GroupoidsOver S}

variable (f : U ⟶ X) {W : Over S} (x : X.p.Fiber W)
variable (F : X.totalᵒᵖ ⥤ AddCommGrpCat.{u + 1})

end CategoryTheory.FiberedCategoryOver.Groupoids.RelativeCech
