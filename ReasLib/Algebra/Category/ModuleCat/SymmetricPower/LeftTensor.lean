/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
public import ReasLib.Algebra.Category.ModuleCat.SymmetricPower
public import ReasLib.LinearAlgebra.TensorPower.Symmetric.Exact

/-!
# Left tensor maps for symmetric powers in `ModuleCat`

This file bundles the canonical map `M ⊗ Sym^n(N) ⟶ Sym^(n + 1)(N)` and its compatibility with
the functorial symmetric-power map.  It is the categorical bridge from the linear-algebra owner
to presheaves and sheaves of modules.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.MonoidalCategory

noncomputable section

universe u

namespace ModuleCat.symmetricPower

variable {R : Type u} [CommRing R]

end ModuleCat.symmetricPower
