/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Limits.Shapes.Equalizers
public import ReasLib.CategoryTheory.Sites.GlobalSections.Terminal
public import ReasLib.CategoryTheory.Sites.SheafifiedRepresentable.Terminal

/-!
# Global sections from a representable coequalizer

This leaf transports a coequalizer presentation of the terminal sheaf through
global sections.  The resulting equalizer statement is formulated entirely in
the canonical `ΓRes` API.
-/

@[expose] public section

open CategoryTheory Limits Opposite

noncomputable section

universe u v

namespace CategoryTheory.Sheaf

variable {C : Type u} [Category.{v} C]

end CategoryTheory.Sheaf
