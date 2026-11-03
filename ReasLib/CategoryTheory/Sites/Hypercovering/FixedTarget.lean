/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicTopology.SimplicialObject.Truncated.Matching.Map
public import ReasLib.AlgebraicTopology.SimplexCategory.Truncated.KanExtension.FiniteInstances
public import ReasLib.CategoryTheory.Limits.FormalCoproduct.FiniteLimits
public import ReasLib.CategoryTheory.Limits.Over.FiniteLimits
public import ReasLib.CategoryTheory.Sites.Family.FormalCoproduct.Covering
public import Mathlib.Logic.Small.Basic
import Mathlib.Tactic.CrossRefAttribute

/-!
# Fixed-target hypercoverings

This leaf owns the topology-relative hypercovering datum: a simplicial fixed-target
formal coproduct family with a covering degree-zero term and covering matching maps.
-/

@[expose] public section

noncomputable section

universe w v u

namespace CategoryTheory

open Opposite
open Limits
open scoped CategoryTheory.SemiRepresentableFamily

variable {C : Type u} [Category.{v} C] [HasPullbacks C]
variable {J : GrothendieckTopology C}

namespace Hypercovering

variable {X : C}

end Hypercovering

end CategoryTheory
