/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Size
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation

/-!
# Scheme size and finiteness properties of morphisms

This module re-exports the cardinal size of a scheme, defined as the supremum
of the countable cardinal, the number of affine opens, and the cardinalities
of their rings of sections. It also re-exports quasi-compactness and local
finite presentation for scheme morphisms.
-/

@[expose] public section

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory
open scoped Cardinal AlgebraicGeometry

namespace AlgebraicGeometry.Scheme

end AlgebraicGeometry.Scheme
