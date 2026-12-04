/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.BivariantClass.LocalizedExtension.Commutation
public import ReasLib.AlgebraicGeometry.LocalizedChern.ClosedCover

/-!
# Imports for commutation of localized Chern classes over closed covers

This module gathers the imports for commutation of localized extensions of bivariant
classes and restriction in Chow cohomology. It also re-exports the closed-cover setup
for localized Chern classes, bringing together Chow groups of closed covers and
derived pullback of perfect complexes.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe u

namespace AlgebraicGeometry.LocalizedChern

end AlgebraicGeometry.LocalizedChern
