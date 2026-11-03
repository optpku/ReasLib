/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Coherent
public import Mathlib.CategoryTheory.Limits.ExactFunctor
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Zero
import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Coherent.Closure

/-!
# Restriction of coherent modules

This file defines the canonical restriction functor on coherent module sheaves along an open
immersion and records its exactness.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory
open CategoryTheory.Limits

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Modules

namespace IsCoherent

end IsCoherent

end AlgebraicGeometry.Scheme.Modules
