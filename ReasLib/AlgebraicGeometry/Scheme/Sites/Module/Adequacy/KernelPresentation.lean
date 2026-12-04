/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Cover.Open
public import ReasLib.AlgebraicGeometry.Scheme.Sites.AssociatedModule.Ambient
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Module.Adequacy.Pullback

/-!
# Local kernel presentations of adequate module sheaves

This module collects open covers, associated-module functors into the ambient
category of module sheaves, and the pullback framework for adequacy. These are
the ingredients for studying kernel presentations by associated modules on
affine opens and their behavior under restriction.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry

universe u

namespace SheafOfModules

variable {S T : Scheme.{u}} {τ : StandardTopology}

namespace IsAdequate

end IsAdequate

end SheafOfModules
