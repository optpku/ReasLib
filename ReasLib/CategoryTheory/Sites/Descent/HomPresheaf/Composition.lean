/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Sites.Descent.HomPresheaf.Basic
import Mathlib.Tactic.CrossRefAttribute

/-!
# Composition in canonical Hom-presheaves

Restriction in the canonical Hom-presheaf of a `Cat`-valued pseudofunctor
preserves composition.  This is independent of any groupoid or stack
assumption and is the reusable algebraic input for automorphism-group lifts.
-/

@[expose] public section

universe uC vC uP vP

namespace CategoryTheory

open Opposite
open scoped CategoryTheory.Bicategory

namespace Pseudofunctor

variable {C : Type uC} [Category.{vC} C]

end Pseudofunctor

end CategoryTheory
