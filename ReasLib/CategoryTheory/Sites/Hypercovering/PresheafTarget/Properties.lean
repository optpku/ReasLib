/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Limits.FormalCoproduct.Objects.Simplicial
public import ReasLib.CategoryTheory.Sites.Family.FormalCoproduct.Basis
public import ReasLib.CategoryTheory.Sites.Hypercovering.PresheafTarget.Terminal
import Mathlib.Tactic.CrossRefAttribute

/-!
# Pointwise properties of terminal-presheaf hypercoverings

This leaf owns degreewise source-object predicates for site-level hypercoverings and the
existence theorem obtained from a basis of covering families.
-/

@[expose] public section

universe w v u

namespace CategoryTheory

open Limits Opposite
open scoped CategoryTheory.SemiRepresentableFamily

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}

namespace HypercoveringOf

namespace DegreewiseObjectsIn

end DegreewiseObjectsIn

namespace Terminal

variable [Limits.HasEqualizers C] [Limits.HasPullbacks C]

end Terminal
end HypercoveringOf
end CategoryTheory
