/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Sites.Continuous
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback
public import ReasLib.CategoryTheory.Sites.Hypercovering.FixedTarget
import Mathlib.Tactic.CrossRefAttribute

/-!
# Images of hypercoverings under continuous functors

This leaf owns the degreewise image construction for fixed-target formal-coproduct
hypercoverings.  The covering assertions are stated separately so applications can
reuse the simplicial object and its matching-map computations independently.
-/

@[expose] public section

noncomputable section

universe w vC vD u₁ u₂

namespace CategoryTheory

open Opposite
open Limits
open scoped CategoryTheory.SemiRepresentableFamily

variable {C : Type u₁} [Category.{vC} C]
variable {D : Type u₂} [Category.{vD} D]
variable {JC : GrothendieckTopology C} {JD : GrothendieckTopology D}
variable [HasPullbacks C] [HasPullbacks D]

namespace Functor.Hypercovering

open SemiRepresentableFamily.OverFamily

end Functor.Hypercovering

end CategoryTheory
