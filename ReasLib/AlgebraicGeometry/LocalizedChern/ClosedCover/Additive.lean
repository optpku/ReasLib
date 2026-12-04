/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.ChowCohomology.ChernClass.Derived.Biproduct
public import ReasLib.AlgebraicGeometry.BivariantClass.LocalizedExtension.Additive
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Pullback

/-!
# Imports for additivity of localized Chern classes over closed covers

This module brings together the imports for biproducts in the theory of Chern classes
of perfect complexes and for additivity of localized extensions of bivariant classes.
It also re-exports derived pullback of modules on ringed spaces, the operation used
to restrict complexes to the pieces of a closed cover.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe u

namespace AlgebraicGeometry.LocalizedChern

end AlgebraicGeometry.LocalizedChern
