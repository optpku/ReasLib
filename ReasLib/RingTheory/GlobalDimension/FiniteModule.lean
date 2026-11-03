/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Data.List.TFAE
public import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.RingTheory.GlobalDimension.IdealQuotient

/-!
# Testing global dimension on finite modules

For a commutative ring, a uniform projective-dimension bound may be tested on all finite modules
or, more economically, on all ideal quotients. The binary characterizations are the primary API;
the three-way statement records the source-facing presentation.
-/

@[expose] public section

open CategoryTheory

universe u

namespace HasGlobalDimensionLE

variable {R : Type u} [CommRing R]

end HasGlobalDimensionLE
