/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Limits.FiniteConnected.Preserves
public import Mathlib.CategoryTheory.Limits.Constructions.Over.Connected

/-!
# Finite connected colimits in coslice categories

Connected colimits in a coslice are created by its forgetful functor. Consequently the semantic
finite-connected-colimit owner transfers from an ambient category to every coslice category.
-/

@[expose] public section

open CategoryTheory.Limits

universe u v

namespace CategoryTheory.Under

variable {C : Type u} [Category.{v} C]

end CategoryTheory.Under
