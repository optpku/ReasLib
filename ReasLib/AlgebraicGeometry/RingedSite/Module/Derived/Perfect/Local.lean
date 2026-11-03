/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.Perfect
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.Localization
import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Local models for perfect derived module sheaves

Perfectness can be tested after covering every object by restrictions admitting strictly perfect
models.  The terminal-object criterion from Lemma 21.47.2 is a source-facing consequence of this
local API.
-/

open CategoryTheory CategoryTheory.Limits ComplexShape

noncomputable section

universe u v w

set_option checkBinderAnnotations false

namespace RingedSite.DerivedCategory

variable  [UnivLE.{max u v, w}]

end RingedSite.DerivedCategory
