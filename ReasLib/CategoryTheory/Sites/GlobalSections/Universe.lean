/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Sites.GlobalSections
public import Mathlib.CategoryTheory.Limits.HasLimits

/-!
# Global sections and categorical limits

This module re-exports Mathlib's global sections functor for sheaves, its adjunction
with the constant sheaf functor, and its descriptions via evaluation at a terminal
object and limits of underlying presheaves. It also re-exports the categorical limit
and colimit API, including existence conditions indexed by diagram shape and universe size.
-/

@[expose] public section

universe u v uA vA z

namespace CategoryTheory

end CategoryTheory
