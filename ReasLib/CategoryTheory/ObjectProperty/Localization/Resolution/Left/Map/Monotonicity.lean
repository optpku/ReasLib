/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.ObjectProperty.Localization.Resolution.Left.Map
public import ReasLib.CategoryTheory.ObjectProperty.Localization.Resolution.Left.Monotonicity
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Monotonicity of Maps of Property-Indexed Left Resolutions

Weakening the object and comparison properties of left resolutions also transports maps over
arbitrary target morphisms.  The transport leaves the ambient morphism unchanged and is compatible
with the identity, composition, and reindexing operations.
-/

@[expose] public section

universe v u

namespace CategoryTheory.ObjectProperty.LeftResolution.mapOfLE

variable {D : Type u} [Category.{v} D]
  {P Q : ObjectProperty D} {S T : MorphismProperty D}

end CategoryTheory.ObjectProperty.LeftResolution.mapOfLE
