/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.AffineSpace
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated
public import Mathlib.AlgebraicGeometry.Restrict
public import ReasLib.AlgebraicGeometry.GroupScheme
public import ReasLib.AlgebraicGeometry.GroupScheme.Properties
public import ReasLib.AlgebraicGeometry.GroupScheme.RelativeIdentityComponent
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FiniteType

/-!
# Imports for group scheme counterexamples

This module re-exports group schemes and their structure morphism properties, the
fibrewise identity component locus, and finite-type morphisms. Its Mathlib imports also
expose affine space, restriction of schemes to open subsets, and quasi-separated morphisms.
-/

@[expose] public section

universe u

open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry

namespace AlgebraicGeometry.GroupScheme

end AlgebraicGeometry.GroupScheme
