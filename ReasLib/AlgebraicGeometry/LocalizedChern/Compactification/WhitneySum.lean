/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.LocalizedChern.Compactification
public import ReasLib.AlgebraicGeometry.LocalizedChern.Cutoff
public import ReasLib.AlgebraicGeometry.BivariantClass.Cutoff.SumProduct
public import ReasLib.AlgebraicGeometry.ChowCohomology.ChernClass.Derived.Biproduct
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.VectorBundle.Biproduct

/-!
# Whitney sum imports for localized Chern compactifications

This module re-exports the localized Chern compactification setup and the
derived Chern class and vector bundle interfaces for biproducts. It also
exports the cutoff product interface, where input cutoffs `p` and `q` give
output cutoff `p + q`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe u

namespace AlgebraicGeometry.LocalizedChern

end AlgebraicGeometry.LocalizedChern
