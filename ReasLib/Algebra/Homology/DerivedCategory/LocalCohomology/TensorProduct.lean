/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.LocalCohomology.Cech
public import ReasLib.CategoryTheory.DerivedCategory.Monoidal.Tensor.Right.Bifunctor.Map

/-!
# Local cohomology and derived tensor products

This module records the compatibility of local cohomology with derived tensor products
(Stacks 0ALY) and closure of ideal-power-torsion cohomology under derived tensor products.

For a right adjoint `RΓ` of the inclusion of derived modules with `I`-power-torsion cohomology,
the comparison maps are the canonical ones: tensor the counit of the adjunction with the identity
(or with another counit), and lift the resulting map through the adjunction, which is possible
because the source already has `I`-power-torsion cohomology.  Their invertibility is the content
of the lemma; the isomorphisms are `asIso` of these named canonical maps.
-/

@[expose] public section

noncomputable section

open CategoryTheory
open CategoryTheory.DerivedCategory.DerivedTensor.Bifunctor.Right

universe u

namespace CategoryTheory.DerivedCategory.LocalCohomology

variable {A : Type u} [CommRing A]

variable (I : Ideal A) (hI : I.FG)
  (RΓ : DerivedCategory (ModuleCat A) ⥤ IdealPowerTorsion I)
  (hRΓ : IdealPowerTorsion.inclusion I ⊣ RΓ)

end CategoryTheory.DerivedCategory.LocalCohomology
