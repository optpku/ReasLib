/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
public import ReasLib.FieldTheory.RatFunc.Localization

/-!
# Imports for the generic point of the affine line

This module re-exports the canonical map from the localization of `k[X]` at
a nonzero polynomial to the rational function field `k(X)`. On spectra, this
map describes the generic point in the corresponding principal open. The
other public imports concern finite-type and quasi-compact scheme morphisms.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme

variable {k : Type u} [Field k]

end AlgebraicGeometry.Scheme
