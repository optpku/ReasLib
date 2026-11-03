/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.ExteriorAlgebra
public import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
public import Mathlib.CategoryTheory.Limits.Preserves.Filtered
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Filtered colimits of exterior algebras

Unlike tensor and symmetric algebras, the exterior algebra is not left
adjoint to the plain forgetful functor from associative algebras.  Filtered
colimit preservation is therefore exposed directly at its correct strength.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe u v

namespace AlgCat.exteriorAlgebra

variable (R : Type u) [CommRing R]

end AlgCat.exteriorAlgebra
