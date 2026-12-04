/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.LocalAtTarget.UniversallyClosed

/-!
# Separated morphisms and locality on the target

This module re-exports the theory of separated morphisms, whose diagonals
are closed immersions. Separatedness can be checked after restricting to
an open cover of the target. The module also brings in target-local
material for universally closed morphisms.
-/

@[expose] public section

universe u

open CategoryTheory

namespace AlgebraicGeometry.IsSeparated

end AlgebraicGeometry.IsSeparated
