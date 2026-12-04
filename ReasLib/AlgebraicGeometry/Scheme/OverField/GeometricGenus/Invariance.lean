/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Birational.Dimension
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Proper.Over
public import ReasLib.AlgebraicGeometry.Scheme.OverField.GeometricGenus
public import ReasLib.AlgebraicGeometry.Scheme.OverField.Normalization.Dimension
public import ReasLib.AlgebraicGeometry.Scheme.Reduction.Dimension

/-!
# Imports for invariance of geometric genus

This module re-exports geometric genus and one-dimensional irreducible
components over a field. It brings together the interfaces for proper and
birational morphisms and the dimension theory used with normalization and
reduction.
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.GeometricGenus

open Scheme.Hom.ProperBirational

end AlgebraicGeometry.GeometricGenus
