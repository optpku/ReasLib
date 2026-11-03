/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Sites.Hypercovering.Presheaf.Augmentation
public import ReasLib.CategoryTheory.Sites.Simplicial.Augmented.Homology
import Mathlib.Tactic.CrossRefAttribute

/-!
# Homology of simplicial presheaves associated to hypercoverings

This leaf records the sheafified homology consequences of the simplicial presheaf and
augmentation owned by `Hypercovering.Presheaf.Augmentation`.
-/

@[expose] public section

noncomputable section

universe w u v

namespace CategoryTheory

open Limits
open scoped Simplicial

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {X : C}
variable [HasPullbacks C]

namespace Hypercovering.Homology

end Hypercovering.Homology

end CategoryTheory
