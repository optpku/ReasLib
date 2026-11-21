module

public import Mathlib.CategoryTheory.Category.Basic
public import Mathlib.CategoryTheory.IsConnected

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
