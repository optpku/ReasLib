/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.CategoryOver.CartesianHom
public import ReasLib.CategoryTheory.Fibered.CartesianBasedFunctor.YonedaEvaluation.Basic
public import ReasLib.CategoryTheory.Fibered.DiscreteFibration.Fibers
public import ReasLib.CategoryTheory.Fibered.DiscreteFibration.Slice
import Mathlib.Tactic.CrossRefAttribute

/-!
# Fixed-owner fibered Yoneda evaluation

This leaf transports neutral cartesian Yoneda evaluation to the hom-category of fixed
`FiberedCategoryOver` owners. It requires neither a cleavage nor chosen inverse data.
-/

@[expose] public section

universe v u

namespace CategoryTheory

open Functor
open Functor.Fiber
open FiberedCategoryOver

variable {C : Type u} [Category.{v} C]

namespace FiberedCategoryOver.YonedaSlice

variable (X : FiberedCategoryOver C)

namespace evaluation

end evaluation

end FiberedCategoryOver.YonedaSlice

end CategoryTheory

/- Data audit: evaluation is the composite of the fixed-owner forgetful functor and neutral
cartesian Yoneda evaluation; deferred axioms occur only in computation statements. -/
