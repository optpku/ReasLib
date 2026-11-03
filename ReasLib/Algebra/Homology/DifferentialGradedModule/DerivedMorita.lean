/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.CochainDGAlgebra.Concentrated
public import ReasLib.Algebra.Homology.CochainDGAlgebra.KFlat
public import ReasLib.Algebra.Homology.DifferentialGradedModule.DerivedMorita.Kernel
public import ReasLib.Algebra.Homology.DifferentialGradedModule.Derived.Generator
public import ReasLib.Algebra.Homology.DifferentialGradedModule.QuasiIso
public import ReasLib.CategoryTheory.Pretriangulated.Functor.Equivalence
public import ReasLib.CategoryTheory.Pretriangulated.Functor.RLinearEquivalence
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Differential Graded Morita Realizations

This leaf states the reusable output of the DG Morita realization argument.  The realization is
an actual differential graded bimodule representing the image of the regular module.  It does
not assert that the original equivalence is itself definitionally or naturally a derived tensor
functor.
-/

@[expose] public section

noncomputable section

open CategoryTheory
open CategoryTheory.Limits
open CategoryTheory.ObjectProperty
open CategoryTheory.Pretriangulated
open DifferentialGradedCategory
open scoped DifferentialGradedCategory DifferentialGradedModule

universe u v uDA uDB vDA vDB

namespace CochainDGAlgebra.DerivedMorita

variable {R : Type u} [CommRing R]

end CochainDGAlgebra.DerivedMorita
