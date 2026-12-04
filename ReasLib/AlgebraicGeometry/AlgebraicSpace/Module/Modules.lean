/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.StructureSheaf
public import Mathlib.Algebra.Category.ModuleCat.Sheaf

/-!
# Modules on the small étale site of an algebraic space

This module re-exports the structure presheaf on the small étale site of an algebraic space
and Mathlib's theory of sheaves of modules over a presheaf of rings. The structure
presheaf assigns to each étale chart the ring of global sections of its underlying scheme.
-/

@[expose] public section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.SmallEtale

end AlgebraicGeometry.AlgebraicSpace.SmallEtale
