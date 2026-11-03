/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback
public import ReasLib.CategoryTheory.Sites.Hypercovering.FixedTarget
import Mathlib.Tactic.CrossRefAttribute

/-!
# Pullbacks of hypercoverings

This leaf owns the topology-relative pullback construction for formal-coproduct
hypercoverings.  It separates the degreewise matching-object comparison map
from the covering hypotheses used to assemble the resulting hypercovering.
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

namespace Hypercovering

variable [HasPullbacks C]
variable {X : C}

end Hypercovering

end CategoryTheory
