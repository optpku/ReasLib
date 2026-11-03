/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Invertible.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Module.Limit.FiniteLocallyFree

/-!
# Invertible modules over inverse limits of schemes

Invertible modules descend along directed inverse limits of quasi-compact, quasi-separated
schemes with affine transition maps.
-/

@[expose] public section

open CategoryTheory Limits AlgebraicGeometry
open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Modules.Limit.Invertible

end AlgebraicGeometry.Scheme.Modules.Limit.Invertible
