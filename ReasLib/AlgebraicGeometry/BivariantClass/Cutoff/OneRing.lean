/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.BivariantClass.Cutoff.SumProduct
public import Mathlib.Algebra.Ring.TransferInstance

/-!
# The separate cutoff-one convolution ring

Only cutoff one has the ambient degree-zero coefficient and entirely relative
positive coefficients. Its product is the already specified fixed-cutoff
convolution, rather than the product with addition of cutoff parameters.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u

namespace AlgebraicGeometry.BivariantClass.Cutoff

variable {S : Scheme.{u}} [UniversallyCatenary S]
  (δ : S → ℤ) [IsDimensionFunction δ]
  {Z X : Over S} [LocallyOfFiniteType Z.hom] [LocallyOfFiniteType X.hom]
  (f : Z ⟶ X) [IsClosedImmersion f.left]

end AlgebraicGeometry.BivariantClass.Cutoff
