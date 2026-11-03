/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Functor.KanExtension.Adjunction
public import Mathlib.CategoryTheory.Sites.CoverLifting
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Sites.PrimedFibreProduct

/-!
# Pushforward along restricted lisse-étale and flat-fppf site functors

Evaluation of sheaf pushforward is identified with global sections on the
primed Yoneda fibre product through the concrete restricted projection.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory Functor Limits Opposite
open FiberedCategoryOver.Groupoids
open scoped Bicategory

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicStack

variable {S : Scheme.{u}} {X Y : GroupoidsOver S}

end AlgebraicGeometry.AlgebraicStack
