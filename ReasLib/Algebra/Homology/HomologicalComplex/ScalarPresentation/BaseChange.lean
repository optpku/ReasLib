/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.Algebra.Homology.Additive
public import ReasLib.Algebra.Category.ModuleCat.ChangeOfRings.Additive
public import ReasLib.Algebra.Category.ModuleCat.ChangeOfRings.Tensor
public import ReasLib.Algebra.Homology.HomologicalComplex.ScalarPresentation
public import ReasLib.RingTheory.FittingIdeal.BaseChange

/-!
# Base change of scalar presentations

The determinantal ideal attached to a scalar and a differential commutes with extension of
scalars.  The statement is independent of a chain/cochain convention and uses the canonical
prolongation of `ModuleCat.extendScalars` to homological complexes.
@stack 0GSU
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u s m w

namespace HomologicalComplex.ScalarPresentation

variable {R : Type u} [CommRing R]
variable {ι : Type w} {c : ComplexShape ι}

end HomologicalComplex.ScalarPresentation
