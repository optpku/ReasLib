/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
public import Mathlib.RingTheory.AlgebraicIndependent.Adjoin
public import ReasLib.AlgebraicGeometry.Scheme.FieldExtension.GeometricallyIrreducible

/-!
# Geometric irreducibility and field adjunction

This module re-exports the setup for geometric irreducibility of spectra of
field extensions. It also provides access to the algebra of adjoining elements
to intermediate fields and to results relating algebraic independence to
adjoining elements to an algebra.
-/

@[expose] public section

open scoped BigOperators

universe u

namespace AlgebraicGeometry.FieldExtension.GeometricallyIrreducible

end AlgebraicGeometry.FieldExtension.GeometricallyIrreducible
