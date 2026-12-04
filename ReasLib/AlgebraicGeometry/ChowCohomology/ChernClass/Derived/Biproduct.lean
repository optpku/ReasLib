/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Perfect.Biproduct
public import ReasLib.AlgebraicGeometry.ChowCohomology.ChernClass.Derived.EnvelopeDescent
public import ReasLib.AlgebraicGeometry.BivariantClass.Additive
public import ReasLib.AlgebraicGeometry.ChowCohomology.Completion.Integral

/-!
# Imports for derived Chern classes and biproducts

This module re-exports the biproduct module for perfect complexes on
ringed spaces, the envelope descent module for derived Chern classes,
and the bivariant additivity module. It also re-exports integral
completed Chow cohomology, whose multiplication is given degreewise
by finite convolution.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe u

namespace AlgebraicGeometry.ChernClass.Derived.IsDefined

end AlgebraicGeometry.ChernClass.Derived.IsDefined

namespace AlgebraicGeometry.ChernClass.Derived

end AlgebraicGeometry.ChernClass.Derived
