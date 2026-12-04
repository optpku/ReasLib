/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.LocalizedChern.Deformation
public import ReasLib.AlgebraicGeometry.BivariantClass.Nonnegative.Rational

/-!
# Imports for localized Chern classes

This module re-exports the deformation setup for localized Chern classes, including
the projection from the inverse image of the affine-line part of a compactified family
to the original scheme. It also brings in the rational-coefficient setup for
nonnegatively graded bivariant classes, with tensor products and bivariant additivity.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe u

namespace AlgebraicGeometry.LocalizedChern

end AlgebraicGeometry.LocalizedChern
