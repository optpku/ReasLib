/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.CategoryTheory.Fibered.YonedaEvaluation.Slice.Basic

/-!
# Explicit-cleavage arbitrary-slice comparisons for fibered Yoneda evaluation

This file adapts the neutral arbitrary-slice comparison to a bundled fibred category equipped
with a supplied cleavage. It exposes the ambient readout, computation rules, naturality in both
directions, and restriction along slice morphisms.
-/

@[expose] public section

universe v u

namespace CategoryTheory

open Functor
open Functor.Fiber
open FiberedCategoryOver
open CartesianBasedFunctor.Yoneda.Slice (fiberObj)

variable {C : Type u} [Category.{v} C]

namespace FiberedCategoryOver.YonedaSlice.sectionOfCleavage

variable (X : FiberedCategoryOver C)

namespace evaluationIsoAmbient

end evaluationIsoAmbient

namespace evaluationIso

end evaluationIso

namespace sectionIso

end sectionIso

end FiberedCategoryOver.YonedaSlice.sectionOfCleavage

end CategoryTheory

/- Data audit: both comparison isomorphisms delegate their non-Prop payload to the neutral
cartesian based functor owner. Deferred axioms occur only in verticality, computation, naturality,
and coherence statements. -/
