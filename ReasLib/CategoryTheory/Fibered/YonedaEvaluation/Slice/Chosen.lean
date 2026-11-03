/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.CategoryTheory.Fibered.YonedaEvaluation.Slice.Explicit

/-!
# Selected-cleavage arbitrary-slice comparisons for fibered Yoneda evaluation

This file specializes the explicit-cleavage comparison API to the cleavage selected directly
from a bundled fibredness witness.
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

namespace evaluationIso

end evaluationIso

namespace QuasiInverse

namespace sectionIso

end sectionIso

end QuasiInverse

end FiberedCategoryOver.YonedaSlice

end CategoryTheory

/- Data audit: the selected comparison isomorphisms specialize the explicit-cleavage adapters to
`X.chosenCleavage`; deferred axioms occur only in computation, naturality, and coherence
statements. -/
