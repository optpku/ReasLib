/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.InternalHom.Model.RHom.Cohomology
public import ReasLib.Algebra.Homology.DerivedCategory.InternalHom.Model.RHom.Closed
import Mathlib.Tactic.CrossRefAttribute

/-!
# Cohomology of a selected derived internal Hom

This leaf transports the canonical module `RHom` cohomology comparison across an explicit
`RHom.ClosedComparison`.  The compatibility gate stays visible: a bare closed structure does not
identify its internal Hom with the canonical derived enriched Hom.

The pointwise comparison is natural in the target variable for each fixed source.  Source-variable
naturality requires an honest `RHom.BifunctorComparison` and is exposed by
`RHom.BifunctorComparison.Cohomology`, not by this leaf.

@stack 0E1U
-/

@[expose] public section

noncomputable section

universe u g

open CategoryTheory

namespace CategoryTheory.DerivedCategory.InternalHom.RHom.Cohomology.Closed

variable {A : Type u} [CommRing A]
variable [MonoidalCategory (DerivedCategory (ModuleCat.{u} A))]
variable [BraidedCategory (DerivedCategory (ModuleCat.{u} A))]

variable [IsGrothendieckAbelian.{g} (ModuleCat.{u} A)]

end CategoryTheory.DerivedCategory.InternalHom.RHom.Cohomology.Closed
