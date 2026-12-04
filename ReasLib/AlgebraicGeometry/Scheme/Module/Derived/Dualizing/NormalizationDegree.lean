/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.TorDimension.Stalk
public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat.Coextension
public import ReasLib.Algebra.Homology.DerivedCategory.Dualizing.Normalized
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Dualizing.Locality

/-!
# Normalization degrees of dualizing complexes

This module collects local normalization of dualizing complexes, derived
coextension of scalars, and stalkwise Tor dimension. Together with the
scheme-local dualizing interface, these imports give the setting for tracking
the cohomological shift needed to normalize a dualizing complex at a point.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.IsDualizingComplex

end AlgebraicGeometry.Scheme.IsDualizingComplex
