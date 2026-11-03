/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.Stack.InSetsOver.TwoFibreProduct.Basic
import Mathlib.Tactic.CrossRefAttribute

/-!
# Ordinary computations for set-stack two-fibre-product projections

These readouts pass through the proof-bearing set-fibred endpoints and expose the projection
morphisms at the based and total functor layers, where downstream rewriting uses ordinary
equality.
-/

@[expose] public section

noncomputable section

universe u v w vB

namespace CategoryTheory

open Bicategory
open scoped Bicategory

variable {C : Type u} [Category.{v} C]
variable {J : GrothendieckTopology C}

namespace StackOver.Sets.TwoFibreProduct

end StackOver.Sets.TwoFibreProduct

end CategoryTheory
