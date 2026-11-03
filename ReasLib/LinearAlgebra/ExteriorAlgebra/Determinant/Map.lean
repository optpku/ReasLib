/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.LinearAlgebra.ExteriorAlgebra.Determinant.Basic
public import ReasLib.LinearAlgebra.ExteriorAlgebra.Equiv
import Mathlib.Tactic.CrossRefAttribute

/-!
# Functoriality of determinant submodules

@stack 0FJB

An equivalence of modules acts on determinant submodules through the induced exterior-algebra
map.  No finiteness, projectivity, or rank assumptions are needed.
-/

@[expose] public section

noncomputable section

universe u v w

open scoped Module.Determinant

namespace Module.Determinant

variable {R : Type u} [CommRing R]
variable {M : Type v} [AddCommGroup M] [Module R M]
variable {N : Type w} [AddCommGroup N] [Module R N]

end Module.Determinant
