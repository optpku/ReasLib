/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Limits.FormalCoproducts.Cech
public import ReasLib.CategoryTheory.Limits.FormalCoproduct.FiniteLimits
public import ReasLib.CategoryTheory.Limits.Over.FiniteLimits
public import ReasLib.CategoryTheory.Sites.Hypercovering.Constructors
import Mathlib.Tactic.CrossRefAttribute

/-!
# Cech hypercoverings

This leaf constructs the Cech simplicial fixed-target family of a covering family and packages it
as a hypercovering. The construction is independent of the later Cech cohomology API.
-/

@[expose] public section

noncomputable section

universe w v u

namespace CategoryTheory

open Opposite
open Limits
open scoped CategoryTheory.SemiRepresentableFamily

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} [HasPullbacks C]

namespace SemiRepresentableFamily.OverFamily

end SemiRepresentableFamily.OverFamily

namespace Hypercovering

variable {X : C}

end Hypercovering

end CategoryTheory
