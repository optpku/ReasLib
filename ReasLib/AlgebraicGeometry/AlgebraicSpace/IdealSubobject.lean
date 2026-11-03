/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import Mathlib.CategoryTheory.Subobject.Lattice
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Quasicoherent

/-!
# Quasi-coherent ideal sheaves on algebraic spaces

An ideal sheaf on an algebraic space is a subobject of `𝒪_X` on the small étale
site. Quasi-coherence is recorded as an ambient property of that subobject, so
sums and intersections of quasi-coherent ideals remain quasi-coherent.
-/

@[expose]
public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

namespace IsQuasiCoherent

end IsQuasiCoherent

end AlgebraicGeometry.AlgebraicSpace
