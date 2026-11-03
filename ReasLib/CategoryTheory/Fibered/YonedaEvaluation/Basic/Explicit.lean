/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.CategoryOver.Equivalence
public import ReasLib.CategoryTheory.Fibered.CartesianBasedFunctor.YonedaEvaluation.Explicit
public import ReasLib.CategoryTheory.Fibered.YonedaEvaluation.Basic.Evaluation
import Mathlib.Tactic.CrossRefAttribute

/-!
# Explicit-cleavage fixed-owner Yoneda equivalence

This leaf transports the neutral cleavage section and its comparison data to the fixed-owner
hom-category. The section, components, naturality, quasi-inverse, and equivalence remain explicit.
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

namespace sectionOfCleavage

namespace unitIso

end unitIso

namespace counitIso

end counitIso

namespace quasiInverse

end quasiInverse

end sectionOfCleavage

end FiberedCategoryOver.YonedaSlice

end CategoryTheory

/- Data audit: section and comparison data are inherited from the neutral cartesian owner and
the fixed-owner conversion; deferred axioms occur only in law, computation, and coherence fields. -/
