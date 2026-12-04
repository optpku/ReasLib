/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.NaiveCotangent.Determinant
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Perfect.Determinant.Pullback
public import ReasLib.AlgebraicGeometry.Scheme.Module.NaiveCotangent.BaseChange.Derived
public import ReasLib.AlgebraicGeometry.Scheme.Differentials.DeterminantComparison
public import Mathlib.AlgebraicGeometry.OpenImmersion

/-!
# Pullback imports for cotangent determinants

This module gathers the determinant theory of perfect complexes, base-change
interfaces for naive cotangent complexes, and open immersions. The
relative-differentials imports provide the canonical isomorphism between the
two iterated pullbacks of a module around a commutative square of schemes.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Hom.Tate

open NaiveCotangent.BaseChange

end AlgebraicGeometry.Scheme.Hom.Tate
