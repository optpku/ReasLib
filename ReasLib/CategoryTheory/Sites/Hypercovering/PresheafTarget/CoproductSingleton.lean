/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Limits.FormalCoproduct.Singleton.Presheaf
public import ReasLib.CategoryTheory.Limits.FormalCoproduct.Singleton.Simplicial
public import ReasLib.CategoryTheory.Sites.Hypercovering.PresheafTarget.Terminal
import Mathlib.Tactic.CrossRefAttribute

/-!
# Singleton-coproduct replacements of site-level hypercoverings

This leaf transfers the hypercovering conditions across a degreewise replacement of a
semi-representable family by the singleton family on its coproduct.
-/

@[expose] public section

noncomputable section

universe w v u

namespace CategoryTheory

open Limits
open scoped CategoryTheory.SemiRepresentableFamily

namespace HypercoveringOf.Terminal

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable [HasWeakSheafify J (Type (max w v))]

namespace CoproductSingleton

end CoproductSingleton

end HypercoveringOf.Terminal
end CategoryTheory
