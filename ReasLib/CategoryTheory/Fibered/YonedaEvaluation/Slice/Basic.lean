/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.CategoryTheory.Fibered.CartesianBasedFunctor.YonedaEvaluation.Slice
public import ReasLib.CategoryTheory.Fibered.StronglyCartesian.Comparison
public import ReasLib.CategoryTheory.Fibered.YonedaEvaluation.Basic

/-!
# Basic arbitrary-slice computations for fibered Yoneda evaluation

This file is the fixed-universe adapter for the neutral arbitrary-slice evaluation arrow. The
canonical slice fiber object remains owned by `CartesianBasedFunctor.Yoneda.Slice`.
-/

@[expose] public section

universe v u

namespace CategoryTheory

open Functor
open Functor.Fiber
open FiberedCategoryOver
open CartesianBasedFunctor.Yoneda.Slice (fiberObj)

variable {C : Type u} [Category.{v} C]

namespace FiberedCategoryOver.YonedaSlice

variable (X : FiberedCategoryOver C)

namespace evaluationHom

end evaluationHom

end FiberedCategoryOver.YonedaSlice

end CategoryTheory

/- Data audit: `evaluationHom` delegates its non-Prop payload to the neutral cartesian based
functor owner. Deferred axioms occur only in cartesianness and equality statements. -/
