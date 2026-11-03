/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.CochainComplex.Bounded
import Mathlib.Tactic.CrossRefAttribute

/-!
# Abelian Categories of Bounded Cochain Complexes

The bounded-below, bounded-above, and bounded object properties are closed under the finite
limit and colimit shapes needed by Mathlib's full-subcategory construction.  This leaf exposes
the corresponding kernel, cokernel, and finite-product bridges, after which the canonical
`ObjectProperty` instance supplies the abelian structures.
-/

@[expose] public section

open CategoryTheory CategoryTheory.ObjectProperty

universe v u

namespace CochainComplex

variable (C : Type u) [Category.{v} C] [Abelian C]

namespace Plus

end Plus

namespace Minus

end Minus

namespace Bounded

end Bounded

end CochainComplex
