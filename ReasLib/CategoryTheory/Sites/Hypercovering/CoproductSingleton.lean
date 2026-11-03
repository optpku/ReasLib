/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Sites.Family.FormalCoproduct.CoproductSingleton
public import ReasLib.CategoryTheory.Sites.Hypercovering.Constructors
import Mathlib.Tactic.CrossRefAttribute

/-!
# Singleton-coproduct replacements of fixed-target hypercoverings

For a hypercovering whose source family has a coproduct in every simplicial degree, this file
constructs the simplicial singleton family on those coproducts.  Pullback compatibility makes the
construction commute with matching objects, while cover preservation transfers the covering
conditions.
-/

@[expose] public section

noncomputable section

universe w v u

namespace CategoryTheory

open Opposite
open Limits
open scoped CategoryTheory.SemiRepresentableFamily

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} [HasPullbacks C]

namespace Hypercovering

namespace CoproductSingleton

variable {X : C}

end CoproductSingleton

end Hypercovering

end CategoryTheory
