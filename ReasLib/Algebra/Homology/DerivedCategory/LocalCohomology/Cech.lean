/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.Completeness.Cech
public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat.IdealPower.Torsion
public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat.Tensor
public import ReasLib.RingTheory.Ideal.FiniteGeneration.Family

/-!
# Local cohomology from an extended alternating Cech complex

For a finite family generating an ideal `I`, derived tensor with its extended alternating Cech
complex lands in the full subcategory of derived modules with `I`-power-torsion cohomology. This
file records the lifted functor, its comparison with derived tensor, and its adjunction with the
subcategory inclusion.
-/

@[expose] public section

noncomputable section

open CategoryTheory
open DerivedCategory.CechCompletion

universe u

namespace CategoryTheory.DerivedCategory.LocalCohomology

variable {A : Type u} [CommRing A]

end CategoryTheory.DerivedCategory.LocalCohomology
