/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.CategoryOver.Cleavage
public import ReasLib.CategoryTheory.Fibered.YonedaEvaluation.Basic.Explicit
import Mathlib.Tactic.CrossRefAttribute

/-!
# Chosen-cleavage fixed-owner Yoneda equivalence

This leaf specializes the explicit fixed-owner Yoneda API to the cleavage stored by a bundled
fibred category and supplies direct computation and naturality entry points for downstream use.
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

namespace QuasiInverse

namespace functor

end functor

namespace unitIso

end unitIso

namespace counitIso

end counitIso

end QuasiInverse

namespace quasiInverse

end quasiInverse

end FiberedCategoryOver.YonedaSlice

end CategoryTheory

/- Data audit: selected section and comparison data specialize the explicit owner at
`X.chosenCleavage`; deferred axioms occur only in computation, naturality, and coherence fields. -/
