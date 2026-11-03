/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Sites.Hypercovering.Category
import Mathlib.Tactic.CrossRefAttribute

/-!
# Degreewise refinements of hypercoverings

This leaf records the refinement-existence interface used to prescribe a
covering map in one simplicial degree of a fixed-target hypercovering.
-/

@[expose] public section

noncomputable section

universe w v u

namespace CategoryTheory

open Opposite
open Limits
open SemiRepresentableFamily.OverFamily
open scoped CategoryTheory.SemiRepresentableFamily

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable [HasPullbacks C]

namespace Hypercovering.Refinement

end Hypercovering.Refinement

end CategoryTheory
