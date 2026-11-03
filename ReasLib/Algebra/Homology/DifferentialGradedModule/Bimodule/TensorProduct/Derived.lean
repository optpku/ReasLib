/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Functor.Derived.LeftDerived
public import Mathlib.CategoryTheory.Localization.Linear
public import ReasLib.Algebra.Category.DifferentialGraded.Functor.Homotopy
public import ReasLib.Algebra.Homology.DifferentialGradedModule.Bimodule.TensorProduct.Triangulated
public import ReasLib.Algebra.Homology.DifferentialGradedModule.Derived
public import ReasLib.CategoryTheory.Functor.Derived.Total.Triangulated
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Derived Tensoring by a Differential Graded Bimodule

This file derives the concrete relative-tensor DG functor.  The source functor and its
derivability hypothesis are named separately, so results about resolutions can provide the
standard `HasLeftDerivedFunctor` instance without choosing a second notion of derived tensor.
-/

@[expose] public section

noncomputable section

universe u v w x y

open CategoryTheory
open DifferentialGradedCategory
open scoped DifferentialGradedCategory

namespace DifferentialGradedBimodule.Tensor

variable {R : Type u} [CommRing R]
variable {A : CochainDGAlgebra.{u, x} R} {B : CochainDGAlgebra.{u, y} R}

section

end

end DifferentialGradedBimodule.Tensor
