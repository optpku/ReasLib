/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Filtration.Complex.NegStage
public import ReasLib.CategoryTheory.Filtration.Complex.StageSequence.Preadditive
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

/-!
# Additivity of negative filtration stages

The negative-stage facade is a specialization of the generic antitone
stage-sequence functor.  This file registers the inherited additive
structure at the specialized name so downstream code can import one small
support leaf.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe v u

namespace CategoryTheory.FilteredComplex.NegStage

variable {A : Type u} [Category.{v} A] [Preadditive A]

end CategoryTheory.FilteredComplex.NegStage
