/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Sites.Hypercovering.Category
public import ReasLib.CategoryTheory.Sites.Hypercovering.PresheafTarget.Category
public import ReasLib.CategoryTheory.Limits.FormalCoproduct.Augmentation
import Mathlib.Tactic.CrossRefAttribute

/-!
# Augmented presheaves associated to hypercoverings

This leaf owns the assumption-free passage from a fixed-target formal-coproduct hypercovering
to its simplicial presheaf, its degree presheaves, and its canonical augmentation.
-/

@[expose] public section

noncomputable section

universe w u v

namespace CategoryTheory

open Opposite
open scoped CategoryTheory.SemiRepresentableFamily

variable {C : Type u} [Category.{v} C] [Limits.HasPullbacks C]
variable {J : GrothendieckTopology C} {X : C}

namespace Hypercovering

namespace Hom

end Hom

end Hypercovering

end CategoryTheory

/- Any deferred axiom in the following audits is confined to naturality or the Prop-valued
local-hypercover law; the functors, augmentation components, and structure data are explicit. -/
