/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Functor.Derived.LeftDerived
public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat
public import ReasLib.Algebra.Homology.DifferentialGradedModule.Derived
public import ReasLib.Algebra.Homology.DifferentialGradedModule.Homotopy
public import ReasLib.Algebra.Homology.DifferentialGradedModule.Opposite
public import ReasLib.Algebra.Homology.DifferentialGradedModule.TensorProduct
public import ReasLib.CategoryTheory.Functor.Derived.DefinedAt.Basic
import Mathlib.Tactic.CrossRefAttribute

/-!
# Relative derived tensor product of differential graded modules

This file derives the universe-polymorphic relative tensor complex directly.  For a left
DG `A`-module represented as a right DG `A.opposite`-module, it first derives tensoring in the
right-module variable.  Naturality in the left variable then descends through its own
quasi-isomorphism localization.  The resulting public bifunctor has type
`D(A) ⥤ D(A.opposite) ⥤ D(R)` and does not require an auxiliary same-universe bimodule.
-/

@[expose] public section

noncomputable section

universe u x v w

open CategoryTheory DifferentialGradedCategory
open scoped DifferentialGradedCategory

namespace DifferentialGradedModule.TensorProduct.Derived

variable {R : Type u} [CommRing R]
variable {A : CochainDGAlgebra.{u, x} R}

namespace FixedLeft

end FixedLeft

namespace LeftFactor

end LeftFactor

end DifferentialGradedModule.TensorProduct.Derived
