/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.CategoryTheory.Category.Basic
public import Mathlib.CategoryTheory.IsConnected

/-!
# Connected categories and zigzags

In a nonempty category, connectedness is equivalent to the existence of a zigzag
between every pair of objects. The arrows along a zigzag may point in either
direction. The theorem `CategoryTheory.isConnected_iff_zigzag` packages both
directions of this characterization.
-/

@[expose] public section

universe v u

namespace CategoryTheory

/-- A nonempty category is connected exactly when any two objects are linked by a zigzag of
    morphisms. -/
theorem isConnected_iff_zigzag (J : Type u) [Category.{v} J] [Nonempty J] :
    IsConnected J ↔ ∀ j₁ j₂ : J, Zigzag j₁ j₂ := by
  constructor
  · intro h j₁ j₂
    let _ : IsConnected J := h
    exact isPreconnected_zigzag j₁ j₂
  · exact zigzag_isConnected

end CategoryTheory
