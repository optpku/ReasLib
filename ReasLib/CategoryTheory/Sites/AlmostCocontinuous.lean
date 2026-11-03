/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Sites.CoverLifting
public import ReasLib.CategoryTheory.Sites.SheafTheoreticEmpty.Basic

/-!
# Almost cocontinuous functors of sites

This file owns the cover-lifting condition in which an arrow is allowed to
land in a sheaf-theoretically empty object.  It is a weakening of
`Functor.IsCocontinuous` that is independent of the sheafification arguments
that use it.
-/

@[expose] public section

universe u₁ u₂ v₁ v₂

namespace CategoryTheory

variable {C : Type u₁} [Category.{v₁} C]
variable {D : Type u₂} [Category.{v₂} D]

namespace Sieve

end Sieve

namespace Functor

end Functor

end CategoryTheory
